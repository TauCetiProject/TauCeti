/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.LinearAlgebra.QuadraticForm.Eigenvalue
import TauCeti.Algebra.Jordan.AssociativeForm
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.Algebra.Jordan.Frame.Peirce
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Bounds for eigenvalues in a Jordan algebra

Let `B` be a positive definite bilinear form on a Jordan algebra over a linearly ordered field.
Every nonnegative `c` satisfying `B (x * y) (x * y) ≤ c ^ 2 * B y y` for all `y` bounds the
absolute values of the eigenvalues of `x` (`QuadraticMap.PosDef.abs_le_of_mem_spectralEigenvalues`).

Over a linearly ordered commutative ring with invertible `2`, a bound on the absolute values
of the coefficients of `x` in a complete system implies the quadratic inequality for every
associative bilinear form with nonnegative diagonal
(`TauCeti.Jordan.IsCompleteSystem.associativeForm_mul_mul_le`).

For a positive definite associative form in finite dimension over a real closed field and
`c ≥ 0`, the quadratic inequality holds exactly when `|μ| ≤ c` for every eigenvalue `μ` of `x`
(`TauCeti.Jordan.forall_associativeForm_mul_mul_le_iff`).
In a nontrivial algebra the least such `c` is the largest absolute value of an eigenvalue.
In the zero algebra the spectrum is empty and both bounds hold for every `c ≥ 0`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Section III.1.
-/

public section

namespace TauCeti.Jordan

section CompleteSystem

variable {K J : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]
  [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  {B : LinearMap.BilinForm K J}

/-- If the coefficients of `x` in a complete system have absolute value at most `c`, then
left multiplication by `x` satisfies the quadratic bound for every associative bilinear form
with nonnegative diagonal. -/
theorem IsCompleteSystem.associativeForm_mul_mul_le {ι : Type*} [Fintype ι] {p : ι → J}
    (hp : IsCompleteSystem p) (hB : ∀ x y z, B (x * y) z = B y (x * z)) (hnonneg : B.IsNonneg)
    {x : J} {a : ι → K} (hx : x = ∑ i, a i • p i) {c : K} (ha : ∀ i, |a i| ≤ c) (y : J) :
    B (x * y) (x * y) ≤ c ^ 2 * B y y := by
  classical
  -- On each Peirce block `x` acts by the mean of two eigenvalues.
  have hl (s : Sym2 ι) :
      ∃ l : K, |l| ≤ c ∧ ∀ z ∈ peirceBlock K p s, x * z = l • z := by
    induction s using Sym2.ind with
    | _ i j =>
      refine ⟨(a i + a j) * ⅟2, ?_, fun z hz ↦ hx ▸ sum_smul_mul_of_mem_peirceBlock hp a hz⟩
      have h₂ : 0 ≤ ⅟(2 : K) := invOf_nonneg.mpr zero_le_two
      rw [abs_mul, abs_of_nonneg h₂]
      calc
        _ ≤ (c + c) * ⅟2 :=
          mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (ha i) (ha j))) h₂
        _ = c := by simp [add_mul, ← mul_add, invOf_two_add_invOf_two]
  choose l hlc hl using hl
  obtain ⟨z, rfl⟩ : ∃ z : ∀ s, peirceBlock K p s, ∑ s, (z s : J) = y := by
    have hy : y ∈ ⨆ s ∈ Finset.univ, peirceBlock K p s := by
      simp [iSup_peirceBlock_eq_top hp]
    exact (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hy
  -- The blocks are orthogonal for `B`.
  have hsum (m : Sym2 ι → K) :
      B (∑ s, m s • (z s : J)) (∑ s, m s • (z s : J)) = ∑ s, m s ^ 2 * B (z s) (z s) := by
    rw [B.apply_sum_sum fun s _ t _ hst ↦ associativeForm_eq_zero_of_mem_peirceBlock_ne hp B hB hst
      (Submodule.smul_mem _ _ (z s).property) (Submodule.smul_mem _ _ (z t).property)]
    simp [sq, mul_assoc]
  have h1 := hsum 1
  simp only [Pi.one_apply, one_smul, one_pow, one_mul] at h1
  simp only [Finset.mul_sum, fun s ↦ hl s _ (z s).property, hsum, h1]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hlc s).trans (le_abs_self c))) (hnonneg.nonneg (z s))

end CompleteSystem

variable {K J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  {B : LinearMap.BilinForm K J}

/-- For a positive definite bilinear form, every nonnegative `c` satisfying
`B (x * y) (x * y) ≤ c ^ 2 * B y y` for all `y` bounds every eigenvalue of `x` in absolute value. -/
theorem _root_.QuadraticMap.PosDef.abs_le_of_mem_spectralEigenvalues
    (hpos : B.toQuadraticMap.PosDef) {x : J} {c : K} (hc : 0 ≤ c)
    (h : ∀ y, B (x * y) (x * y) ≤ c ^ 2 * B y y) {μ : K} (hμ : μ ∈ spectralEigenvalues K x) :
    |μ| ≤ c := by
  refine hpos.abs_le_of_hasEigenvalue hc ?_ (hasEigenvalue_mulLeft_of_mem_spectralEigenvalues hμ)
  simpa only [LinearMap.mulLeft_apply, LinearMap.BilinMap.toQuadraticMap_apply] using h

attribute [local instance] IsScalarTower.of_commMagma in
/-- In a finite-dimensional Jordan algebra over a real closed field with a positive definite
associative form, a nonnegative `c` satisfies the quadratic bound for left multiplication by `x`
exactly when every eigenvalue of `x` has absolute value at most `c`. If the algebra is nontrivial,
the least such `c` is the largest absolute value of an eigenvalue of `x`. -/
theorem forall_associativeForm_mul_mul_le_iff [IsRealClosed K] [Module.Finite K J]
    (hB : ∀ x y z, B (x * y) z = B y (x * z))
    (hpos : B.toQuadraticMap.PosDef) {x : J} {c : K} (hc : 0 ≤ c) :
    (∀ y, B (x * y) (x * y) ≤ c ^ 2 * B y y) ↔ ∀ μ ∈ spectralEigenvalues K x, |μ| ≤ c := by
  refine ⟨fun h μ ↦ hpos.abs_le_of_mem_spectralEigenvalues hc h, fun h ↦ ?_⟩
  have : IsFormallyReal J :=
    (formallyReal_iff_exists_associativeForm K).2 ⟨B, associativeForm_comm hB, hpos, hB⟩
  obtain ⟨n, p, a, hp, -, hx⟩ := spectralResolution K x
  exact hp.associativeForm_mul_mul_le hB ⟨hpos.nonneg⟩ hx fun i ↦
    h _ ((mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx).2 ⟨i, rfl⟩)

end TauCeti.Jordan
