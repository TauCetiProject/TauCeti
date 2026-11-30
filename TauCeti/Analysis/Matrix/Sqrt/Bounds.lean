/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform derivative bounds for positive matrix powers

Symmetrizing the argument extends the matrix power to an open neighborhood of the strictly
positive symmetric matrices. On a compact set of uniformly positive matrices, its derivatives
are bounded. The iterated chain rule transfers these bounds to a smooth matrix field.
-/

public section

open Function Matrix Set
open scoped ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Mat (ι : Type*) := Matrix ι ι ℝ

private noncomputable def hermitianPart (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Mat ι →L[ℝ] selfAdjoint (Mat ι) :=
  (selfAdjointPart ℝ).toContinuousLinearMap

private theorem hermitianPart_eq {Q : Mat ι} (hQ : Q.IsHermitian) :
    (hermitianPart ι Q : Mat ι) = Q :=
  (isHermitian_iff_isSelfAdjoint.mp hQ).coe_selfAdjointPart_apply ℝ

/-- The real powers of a smooth positive definite matrix field are smooth. -/
theorem contDiff_posDef_rpow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι ℝ} {k : ℕ∞ω}
    (hA : ContDiff ℝ k A) (hp : ∀ x, (A x).PosDef) (s : ℝ) :
    ContDiff ℝ k (fun x ↦ A x ^ s) := by
  rw [← contDiffOn_univ]
  exact (Matrix.contDiffOn_rpow s).comp hA.contDiffOn (fun x _ ↦ hp x)

private noncomputable def rootBoundSet (c C : ℝ) : Set (Mat ι) :=
  Metric.closedBall 0 C ∩ {Q | Q.IsHermitian} ∩
    ⋂ v : ι → ℝ, {Q | c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v)}

private theorem isCompact_rootBoundSet (c C : ℝ) : IsCompact (rootBoundSet (ι := ι) c C) := by
  have hclosed : IsClosed (⋂ v : ι → ℝ, {Q : Mat ι | c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v)}) :=
    isClosed_iInter fun v ↦ isClosed_le continuous_const (by
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const))
  exact ((isCompact_closedBall 0 C).inter_right Matrix.isClosed_setOfPred_isHermitian).inter_right
    hclosed

private theorem posDef_of_mem_rootBoundSet {c C : ℝ} (hc : 0 < c)
    {Q : Mat ι} (hQ : Q ∈ rootBoundSet c C) : Q.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hQ.1.2, fun v hv ↦ ?_⟩
  have hpos : 0 < v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hv
  exact (mul_pos hc hpos).trans_le (mem_iInter.mp hQ.2 v)

/-- A uniform lower bound on positive quadratic forms and uniform derivative bounds on the
matrix field imply uniform derivative bounds for its real power. Norms are Euclidean operator
norms, including the output norm in the iterated derivatives. -/
theorem exists_bound_iteratedFDeriv_rpow_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι ℝ} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m A) (hc : 0 < c) (hH : ∀ x, (A x).IsHermitian)
    (hlower : ∀ x (v : ι → ℝ), c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A x *ᵥ v))
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) (s : ℝ) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ A y ^ s) x‖ ≤ C' := by
  let U : Set (Mat ι) := (hermitianPart ι) ⁻¹'
    {Q : selfAdjoint (Mat ι) | (Q : Mat ι).PosDef}
  let g : Mat ι → Mat ι := fun Q ↦ (hermitianPart ι Q : Mat ι) ^ s
  have hU : IsOpen U := Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
    (hermitianPart ι).continuous
  have hg : ContDiffOn ℝ m g U :=
    (Matrix.contDiffOn_rpow s).comp
      (((selfAdjoint.submodule ℝ (Mat ι)).subtypeL.comp
        (hermitianPart ι)).contDiff.contDiffOn) (fun _ h ↦ h)
  let K := rootBoundSet (ι := ι) c C
  have hK : IsCompact K := isCompact_rootBoundSet c C
  have hKU : K ⊆ U := fun Q hQ ↦ by
    change (hermitianPart ι Q : Mat ι).PosDef
    rw [hermitianPart_eq hQ.1.2]
    exact posDef_of_mem_rootBoundSet hc hQ
  have hAK (x : X) : A x ∈ K := by
    refine ⟨⟨?_, hH x⟩, mem_iInter.mpr fun v ↦ hlower x v⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := A)]
    exact hC 0 (Nat.zero_le _) x
  have hbounded (i : Fin (m + 1)) :
      ∃ B : ℝ, ∀ Q ∈ K, ‖iteratedFDerivWithin ℝ i g U Q‖ ≤ B :=
    hK.exists_bound_of_continuousOn ((hg.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt) hU.uniqueDiffOn).mono hKU)
  choose B hB using hbounded
  let Bsum := ∑ i : Fin (m + 1), max 0 (B i)
  let D := max 1 C
  have hBsum : 0 ≤ Bsum := Finset.sum_nonneg fun i _ ↦ le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hcomp (i : ℕ) (hi : i ≤ m) (x : X) :
      ‖iteratedFDeriv ℝ i (g ∘ A) x‖ ≤ (Nat.factorial i : ℝ) * Bsum * D ^ i := by
    rw [← iteratedFDerivWithin_univ]
    refine norm_iteratedFDerivWithin_comp_le hg hA.contDiffOn (by exact_mod_cast hi)
      hU.uniqueDiffOn uniqueDiffOn_univ (fun y _ ↦ hKU (hAK y)) (mem_univ x) ?_ ?_
    · intro j hj
      let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le (hj.trans hi)⟩
      exact (hB k _ (hAK x)).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun l _ ↦ le_max_left 0 (B l)) (Finset.mem_univ k)))
    · intro j hj hj'
      rw [iteratedFDerivWithin_univ]
      exact (hC j (hj'.trans hi) x).trans ((le_max_right _ _).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hD hj))
  refine ⟨(Nat.factorial m : ℝ) * Bsum * D ^ m, fun i hi x ↦ ?_⟩
  have hfg : (g ∘ A) = fun y ↦ A y ^ s :=
    funext fun y ↦ congrArg (fun Q : Mat ι ↦ Q ^ s) (hermitianPart_eq (hH y))
  rw [← hfg]
  exact (hcomp i hi x).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hBsum)
    (pow_le_pow_right₀ hD hi) (pow_nonneg (zero_le_one.trans hD) _)
    (mul_nonneg (Nat.cast_nonneg _) hBsum))

/-- The negative half power of a positive definite matrix is the inverse of its square root. -/
theorem PosDef.rpow_neg_half_eq_inv_sqrt {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) : Q ^ (-(1 / 2) : ℝ) = (CFC.sqrt Q)⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.sqrt_eq_rpow,
    CFC.inverse_rpow _ _ hQ.isStrictlyPositive]

/-- Uniform derivative bounds for both root fields of a uniformly positive matrix field. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι ℝ} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m A) (hc : 0 < c) (hH : ∀ x, (A x).IsHermitian)
    (hlower : ∀ x (v : ι → ℝ), c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A x *ᵥ v))
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ CFC.sqrt (A y)) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ (CFC.sqrt (A y))⁻¹) x‖ ≤ C' := by
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_rpow_comp hA hc hH hlower hC (1 / 2)
  obtain ⟨D, hD⟩ := exists_bound_iteratedFDeriv_rpow_comp hA hc hH hlower hC (-(1 / 2))
  have hP (x : X) : (A x).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v hv ↦ ?_⟩
    have hp : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hv
    exact (mul_pos hc hp).trans_le (hlower x v)
  refine ⟨max B D, fun i hi x ↦ ⟨?_, ?_⟩⟩
  · simpa only [CFC.sqrt_eq_rpow] using (hB i hi x).trans (le_max_left B D)
  · simpa only [(hP _).rpow_neg_half_eq_inv_sqrt] using
      (hD i hi x).trans (le_max_right B D)

end Matrix
