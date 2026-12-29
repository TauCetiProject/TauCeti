/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.Data.Finsupp.NonposInduction
import TauCeti.LinearAlgebra.Matrix.Cartan.HeightInduction

/-!
# A criterion for projectivity in finite type

Let `C` be a Cartan matrix of finite type with rows and columns indexed by `ι`, and let `M β` be a
family of modules indexed by `β : ι →₀ ℤ`. This file deduces that every `M β` is projective from
decompositions of `M β` at each `i : ι` which the simple reflections exchange. The proof is by
induction on the height. It uses one `i` at a time, and no reduced words.

The simple reflection at `i` is `β ↦ β - (∑ j, β j * C i j) • Finsupp.single i 1`. For a Cartan
datum `D` and `C = D.cartan` this is `TauCeti.CartanDatum.rootLatticeReflection`.

The example is the positive part of the integral form of a quantized enveloping algebra, with its
decompositions by divided powers of `Eᵢ` on the right and on the left, and the braid operators.

## Main results

* `Matrix.IsFiniteCartan.projective_of_reflection`: the criterion.
-/

public section

open DirectSum

namespace Matrix.IsFiniteCartan

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {A : Type*} [Semiring A]
  {M : (ι →₀ ℤ) → Type*} [∀ β, AddCommMonoid (M β)] [∀ β, Module A (M β)]
  {S S' : ι → (ι →₀ ℤ) → Type*} [∀ i β, AddCommMonoid (S i β)] [∀ i β, Module A (S i β)]
  [∀ i β, AddCommMonoid (S' i β)] [∀ i β, Module A (S' i β)]

/-- **A criterion for projectivity in finite type.** Let `M β`, `S i β` and `S' i β` be modules, for
`β : ι →₀ ℤ` and `i : ι`. Suppose that `M 0` is projective, that every `M β` is isomorphic to the
direct sum over `n : ℕ` of the `S i (β - n • Finsupp.single i 1)`, and also to that of the
`S' i (β - n • Finsupp.single i 1)`, for every `i`, and that `S i β` is isomorphic to `S' i` at the
simple reflection of `β` at `i`. Then every `M β` is projective. -/
theorem projective_of_reflection (hC : C.IsFiniteCartan) (hzero : Module.Projective A (M 0))
    (hS : ∀ i β, Nonempty (M β ≃ₗ[A] ⨁ n : ℕ, S i (β - n • Finsupp.single i 1)))
    (hS' : ∀ i β, Nonempty (M β ≃ₗ[A] ⨁ n : ℕ, S' i (β - n • Finsupp.single i 1)))
    (hT : ∀ i β, Nonempty (S i β ≃ₗ[A]
      S' i (β - Finsupp.linearCombination ℤ (C i) β • Finsupp.single i 1))) (β : ι →₀ ℤ) :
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
  induction β using hC.height_induction with
  | hnonpos β hβ =>
    exact Finsupp.induction_sub_single_one hβ hzero fun _ _ _ => hsub
  | hstep β i _ hi ih =>
    suffices h : ∀ n : ℕ, Module.Projective A (S i (β - n • Finsupp.single i 1)) from
      Module.Projective.of_equiv (hS i β).some.symm
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 := hSM' (i := i) (ih _ hi)
      have := Module.Projective.of_equiv (hT i β).some.symm
      rwa [zero_smul, sub_zero]
    · have := hSM (i := i) (ih n (by exact_mod_cast hn)) 0
      rwa [natCast_zsmul, zero_smul, sub_zero] at this

end Matrix.IsFiniteCartan
