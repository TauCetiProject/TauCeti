/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
import TauCeti.LinearAlgebra.Matrix.Cartan.HeightInduction

/-!
# A criterion for projectivity in finite type

Let `D` be a Cartan datum of finite type with simple roots `αᵢ`, and let `M β` be a family of
modules indexed by the root lattice. This file deduces that every `M β` is projective from
decompositions of `M β` at each simple root which the simple reflections exchange. The proof is by
induction on the height. It uses one simple root at a time, and no reduced words.

The example is the positive part of the integral form of a quantized enveloping algebra, with its
decompositions by divided powers of `Eᵢ` on the right and on the left, and the braid operators.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.projective_of_reflection`: the criterion.
-/

public section

open DirectSum

namespace TauCeti.CartanDatum.IsFiniteType

/-- To prove `P β` for all `β ≤ 0`, it is enough to prove it for `β = 0`, and for
`β - Finsupp.single i 1` when it is known for `β`. -/
private theorem induction_of_nonpos {ι : Type*} [Finite ι] {P : (ι →₀ ℤ) → Prop}
    (hzero : P 0) (hsub : ∀ β i, P β → P (β - Finsupp.single i 1)) {β : ι →₀ ℤ} (hβ : β ≤ 0) :
    P β := by
  classical
  have := Fintype.ofFinite ι
  induction hn : ∑ j, (-β j).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  rcases eq_or_ne β 0 with rfl | h0
  · exact hzero
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 h0
  have hi' : β i < 0 := lt_of_le_of_ne (hβ i) hi
  have h1 : β + Finsupp.single i 1 ≤ 0 := fun j => by
    have hj : β j ≤ 0 := hβ j
    change β j + Finsupp.single i 1 j ≤ 0
    rcases eq_or_ne i j with rfl | hij
    · rw [Finsupp.single_eq_same]
      lia
    · rwa [Finsupp.single_eq_of_ne' hij, add_zero]
  rw [← add_sub_cancel_right β (Finsupp.single i 1)]
  refine hsub _ i (ih _ ?_ h1 rfl)
  rw [← hn]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [_root_.add_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Finsupp.single_eq_same]
      lia
    · rw [Finsupp.single_eq_of_ne' hij, add_zero]
  · rw [_root_.add_apply, Finsupp.single_eq_same]
    lia

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} {A : Type*} [Semiring A]
  {M : (ι →₀ ℤ) → Type*} [∀ β, AddCommMonoid (M β)] [∀ β, Module A (M β)]
  {S S' : ι → (ι →₀ ℤ) → Type*} [∀ i β, AddCommMonoid (S i β)] [∀ i β, Module A (S i β)]
  [∀ i β, AddCommMonoid (S' i β)] [∀ i β, Module A (S' i β)]

/-- **A criterion for projectivity in finite type.** Let `M β`, `S i β` and `S' i β` be modules, for
`β : ι →₀ ℤ` and `i : ι`. Suppose that `M 0` is projective, that every `M β` is isomorphic to the
direct sum over `n : ℕ` of the `S i (β - n • Finsupp.single i 1)`, and also to that of the
`S' i (β - n • Finsupp.single i 1)`, for every `i`, and that `S i β` is isomorphic to `S' i` at the
reflection of `β` in the simple root `i`. Then every `M β` is projective. -/
theorem projective_of_reflection (hD : D.IsFiniteType) (hzero : Module.Projective A (M 0))
    (hS : ∀ i β, Nonempty (M β ≃ₗ[A] ⨁ n : ℕ, S i (β - n • Finsupp.single i 1)))
    (hS' : ∀ i β, Nonempty (M β ≃ₗ[A] ⨁ n : ℕ, S' i (β - n • Finsupp.single i 1)))
    (hT : ∀ i β, Nonempty (S i β ≃ₗ[A] S' i (D.rootLatticeReflection i β))) (β : ι →₀ ℤ) :
    Module.Projective A (M β) := by
  have hSM {i β} (h : Module.Projective A (M β)) (n : ℕ) :
      Module.Projective A (S i (β - n • Finsupp.single i 1)) :=
    Module.Projective.directSum_iff.mp (Module.Projective.of_equiv (hS i β).some) n
  have hSM' {i β} (h : Module.Projective A (M β)) : Module.Projective A (S' i β) := by
    have := Module.Projective.directSum_iff.mp (Module.Projective.of_equiv (hS' i β).some) 0
    rwa [zero_smul, sub_zero] at this
  -- `M (β - αᵢ)` is a direct summand of `M β`
  have hsub {i β} (h : Module.Projective A (M β)) :
      Module.Projective A (M (β - Finsupp.single i 1)) := by
    suffices h1 : ∀ n : ℕ, Module.Projective A
        (S i (β - Finsupp.single i 1 - n • Finsupp.single i 1)) from
      Module.Projective.of_equiv (hS i _).some.symm
    intro n
    have h1 := hSM (i := i) h (n + 1)
    rwa [succ_nsmul', ← sub_sub] at h1
  induction β using (D.isFiniteType_iff.1 hD).height_induction with
  | hnonpos β hβ =>
    exact induction_of_nonpos (P := fun β => Module.Projective A (M β)) hzero (fun _ _ => hsub) hβ
  | hstep β i _ hi ih =>
    suffices h : ∀ n : ℕ, Module.Projective A (S i (β - n • Finsupp.single i 1)) from
      Module.Projective.of_equiv (hS i β).some.symm
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 := hSM' (i := i) (ih _ hi)
      rw [← D.rootLatticeReflection_apply] at h1
      have := Module.Projective.of_equiv (hT i β).some.symm
      rwa [zero_smul, sub_zero]
    · have := hSM (i := i) (ih n (by exact_mod_cast hn)) 0
      rwa [natCast_zsmul, zero_smul, sub_zero] at this

end TauCeti.CartanDatum.IsFiniteType
