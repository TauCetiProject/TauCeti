/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Induction on the height in the root lattice of a Cartan datum of finite type

Let `D` be a Cartan datum of finite type. A nonzero element `β` of `Q⁺` pairs positively with some
simple coroot, because the symmetrized Cartan matrix is positive definite. For such an `i` the
element `sᵢ β = β - ⟨β, αᵢ^∨⟩ αᵢ` has smaller height than `β`, and so have the `β - n αᵢ` with
`n > 0`. This gives an induction principle for the root lattice, and a criterion for a family of
modules indexed by the root lattice to be projective.

## Main results

* `TauCeti.CartanDatum.exists_pos_linearCombination_cartan`: the simple coroot for `β`.
* `TauCeti.CartanDatum.rootLattice_induction`: the induction principle.
* `TauCeti.CartanDatum.projective_of_reflection`: the criterion.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 41.
-/

public section

open DirectSum

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  (D : CartanDatum ι X Y)

/-- In finite type, a nonzero element `β` of `Q⁺` pairs positively with some simple coroot. -/
theorem exists_pos_linearCombination_cartan (hD : D.IsFiniteType) {β : ι →₀ ℤ}
    (hβ : 0 ≤ β) (h0 : β ≠ 0) : ∃ i, 0 < Finsupp.linearCombination ℤ (D.cartan i) β := by
  obtain ⟨d, hd, hpos⟩ := (D.isFiniteType_iff.1 hD).exists_posDef
  by_contra! h
  have hsum := hpos.dotProduct_mulVec_pos (x := β) (fun h => h0 (DFunLike.coe_injective h))
  refine hsum.not_ge ?_
  rw [← Matrix.mulVec_mulVec]
  refine Finset.sum_nonpos fun i _ => ?_
  have := h i
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [star_trivial, Matrix.mulVec_diagonal]
  refine mul_nonpos_of_nonneg_of_nonpos (hβ i) (mul_nonpos_of_nonneg_of_nonpos (hd i).le ?_)
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

/-- **Height induction in finite type.** To prove a statement for all `β` in the root lattice, it is
enough to prove it for `β ∉ Q⁺`, for `β = 0`, and for `β` with `⟨β, αᵢ^∨⟩ > 0` when it is known for
all `β - c αᵢ` with `c > 0`. -/
theorem rootLattice_induction (hD : D.IsFiniteType) {P : (ι →₀ ℤ) → Prop}
    (hneg : ∀ β, ¬ 0 ≤ β → P β) (hzero : P 0)
    (hstep : ∀ β i, 0 < Finsupp.linearCombination ℤ (D.cartan i) β →
      (∀ c : ℤ, 0 < c → P (β - c • Finsupp.single i 1)) → P β) (β : ι →₀ ℤ) : P β := by
  induction hn : (∑ i, β i).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  by_cases hβ : 0 ≤ β
  swap
  · exact hneg β hβ
  rcases eq_or_ne β 0 with rfl | h0
  · exact hzero
  obtain ⟨i, hi⟩ := D.exists_pos_linearCombination_cartan hD hβ h0
  refine hstep β i hi fun c hc => ?_
  by_cases hγ : 0 ≤ β - c • Finsupp.single i 1
  · have hs : ∑ j, (β - c • Finsupp.single i 1 : ι →₀ ℤ) j = ∑ j, β j - c := by
      simp [Finsupp.single_apply, Finset.sum_sub_distrib]
    have hs' : 0 ≤ ∑ j, (β - c • Finsupp.single i 1 : ι →₀ ℤ) j :=
      Finset.sum_nonneg fun j _ => hγ j
    exact ih _ (by lia) _ rfl
  · exact hneg _ hγ

variable {A U : Type*} [Ring A] [AddCommGroup U] [Module A U]

/-- A criterion for projectivity in finite type. Let `M β`, for `β` in the root lattice, and
`S i β`, `S' i β`, for a simple root `i`, be submodules of a module `U`. Suppose that `M 0` is
projective, that `M β = 0` for `β ∉ Q⁺`, that every `M β` is isomorphic to the direct sum over
`n : ℕ` of the `S i (β - n αᵢ)`, and also to that of the `S' i (β - n αᵢ)`, for every `i`, and that
`S i β` is isomorphic to `S' i (sᵢ β)`. Then every `M β` is projective. For the positive part of the
integral form of a quantized enveloping algebra, `S i` and `S' i` are the kernels of the two skew
derivatives at `i`, and the last isomorphism is a braid operator. -/
theorem projective_of_reflection (hD : D.IsFiniteType)
    {M : (ι →₀ ℤ) → Submodule A U} {S S' : ι → (ι →₀ ℤ) → Submodule A U}
    (hzero : Module.Projective A (M 0)) (hneg : ∀ β, ¬ 0 ≤ β → M β = ⊥)
    (hS : ∀ i β, Nonempty (M β ≃ₗ[A] ⨁ n : ℕ, S i (β - n • Finsupp.single i 1)))
    (hS' : ∀ i β, Nonempty (M β ≃ₗ[A] ⨁ n : ℕ, S' i (β - n • Finsupp.single i 1)))
    (hT : ∀ i β, Nonempty (S i β ≃ₗ[A] S' i (D.rootLatticeReflection i β))) (β : ι →₀ ℤ) :
    Module.Projective A (M β) := by
  have hSM {i β} (h : Module.Projective A (M β)) : Module.Projective A (S i β) := by
    have := Module.Projective.directSum_iff.mp (Module.Projective.of_equiv (hS i β).some) 0
    rwa [zero_smul, sub_zero] at this
  have hSM' {i β} (h : Module.Projective A (M β)) : Module.Projective A (S' i β) := by
    have := Module.Projective.directSum_iff.mp (Module.Projective.of_equiv (hS' i β).some) 0
    rwa [zero_smul, sub_zero] at this
  refine D.rootLattice_induction hD (P := fun β => Module.Projective A (M β)) (fun β hβ => ?_)
    hzero (fun β i hi ih => ?_) β
  · rw [hneg β hβ]
    infer_instance
  suffices h : ∀ n : ℕ, Module.Projective A (S i (β - n • Finsupp.single i 1)) from
    Module.Projective.of_equiv (hS i β).some.symm
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := hSM' (i := i) (ih _ hi)
    rw [← D.rootLatticeReflection_apply] at h1
    have := Module.Projective.of_equiv (hT i β).some.symm
    rwa [zero_smul, sub_zero]
  · have := hSM (i := i) (ih n (by exact_mod_cast hn))
    rwa [natCast_zsmul] at this

end TauCeti.CartanDatum
