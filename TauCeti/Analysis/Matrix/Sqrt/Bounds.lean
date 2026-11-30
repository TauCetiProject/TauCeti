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
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform derivative bounds for positive matrix powers

Real powers of a smooth uniformly positive matrix field have bounded derivatives whenever
the field does. This gives uniform derivative bounds on the square root and inverse square
root used to normalize the positive time coefficient of a symmetric hyperbolic system.
-/

public section

open Function Matrix Set
open scoped ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 : Type*} [RCLike 𝕜]
attribute [local instance] Matrix.l2OpNormedAlgebraReal
private abbrev Mat (ι 𝕜 : Type*) := Matrix ι ι 𝕜

private noncomputable def hermitianPart (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Mat ι 𝕜 →L[ℝ] selfAdjoint (Mat ι 𝕜) :=
  (selfAdjointPart ℝ).toContinuousLinearMap

private theorem hermitianPart_eq {Q : Mat ι 𝕜} (hQ : Q.IsHermitian) :
    (hermitianPart ι Q : Mat ι 𝕜) = Q :=
  (isHermitian_iff_isSelfAdjoint.mp hQ).coe_selfAdjointPart_apply ℝ

private noncomputable def rootBoundSet (c C : ℝ) : Set (Mat ι 𝕜) :=
  Metric.closedBall 0 C ∩ {Q | c • (1 : Mat ι 𝕜) ≤ Q}

private theorem isCompact_rootBoundSet (c C : ℝ) :
    IsCompact (rootBoundSet (ι := ι) (𝕜 := 𝕜) c C) :=
  (isCompact_closedBall 0 C).inter_right (isClosed_le continuous_const continuous_id)

/-- A uniform lower bound on positive quadratic forms and uniform derivative bounds on the
matrix field imply uniform derivative bounds for its real power. Norms are Euclidean operator
norms, including the output norm in the iterated derivatives. -/
theorem exists_bound_iteratedFDeriv_rpow_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m A) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) (s : ℝ) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ A y ^ s) x‖ ≤ C' := by
  let U : Set (Mat ι 𝕜) := (hermitianPart ι) ⁻¹'
    {Q : selfAdjoint (Mat ι 𝕜) | (Q : Mat ι 𝕜).PosDef}
  let g : Mat ι 𝕜 → Mat ι 𝕜 := fun Q ↦ (hermitianPart ι Q : Mat ι 𝕜) ^ s
  have hU : IsOpen U := Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
    (hermitianPart ι).continuous
  have hg : ContDiffOn ℝ m g U :=
    ((Matrix.contDiffOn_rpow s (𝕜 := 𝕜) (n := ι)).restrict_scalars ℝ).comp
      (((selfAdjoint.submodule ℝ (Mat ι 𝕜)).subtypeL.comp
        (hermitianPart ι)).contDiff.contDiffOn) (fun _ h ↦ h)
  let K := rootBoundSet (ι := ι) (𝕜 := 𝕜) c C
  have hK : IsCompact K := isCompact_rootBoundSet c C
  have hKU : K ⊆ U := fun Q hQ ↦ by
    apply Set.mem_preimage.mpr
    have hp := Matrix.PosDef.of_pos_smul_one_le hc hQ.2
    change (hermitianPart ι Q : Mat ι 𝕜).PosDef
    rwa [hermitianPart_eq hp.isHermitian]
  have hAK (x : X) : A x ∈ K := by
    refine ⟨?_, hlower x⟩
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
    funext fun y ↦ congrArg (fun Q : Mat ι 𝕜 ↦ Q ^ s)
      (hermitianPart_eq (Matrix.PosDef.of_pos_smul_one_le hc (hlower y)).isHermitian)
  rw [← hfg]
  exact (hcomp i hi x).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hBsum)
    (pow_le_pow_right₀ hD hi) (pow_nonneg (zero_le_one.trans hD) _)
    (mul_nonneg (Nat.cast_nonneg _) hBsum))

/-- Uniform derivative bounds for both root fields of a uniformly positive matrix field. -/
theorem exists_bound_iteratedFDeriv_sqrt_and_inv_sqrt_comp_l2OpNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m A) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ CFC.sqrt (A y)) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ (CFC.sqrt (A y))⁻¹) x‖ ≤ C' := by
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_rpow_comp hA hc hlower hC (1 / 2)
  obtain ⟨D, hD⟩ := exists_bound_iteratedFDeriv_rpow_comp hA hc hlower hC (-(1 / 2))
  have hP (x : X) : (A x).PosDef := Matrix.PosDef.of_pos_smul_one_le hc (hlower x)
  refine ⟨max B D, fun i hi x ↦ ⟨?_, ?_⟩⟩
  · simpa only [CFC.sqrt_eq_rpow] using (hB i hi x).trans (le_max_left B D)
  · simpa only [(hP _).rpow_neg_half_eq_inv_sqrt] using
      (hD i hi x).trans (le_max_right B D)

private noncomputable def entrywiseEquiv :
    Matrix ι ι 𝕜 ≃L[ℝ] (ι → ι → 𝕜) :=
  (show Matrix ι ι 𝕜 ≃ₗ[ℝ] (ι → ι → 𝕜) from
    { toEquiv := Matrix.of.symm
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearEquiv

/-- Both matrix root fields have uniformly bounded entrywise derivatives when the input
has uniformly bounded entrywise derivatives and a positive Loewner lower bound. -/
theorem exists_bound_iteratedFDeriv_sqrt_and_inv_sqrt_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m (fun x ↦ Matrix.of.symm (A x))) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y)) x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (CFC.sqrt (A y))) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm ((CFC.sqrt (A y))⁻¹)) x‖ ≤ C' := by
  let e := entrywiseEquiv (ι := ι) (𝕜 := 𝕜)
  have hentry (Q : Matrix ι ι 𝕜) : e Q = Matrix.of.symm Q := rfl
  have hrel : e.symm ∘ (fun x ↦ Matrix.of.symm (A x)) = A := by
    funext x
    exact e.symm_apply_apply (A x)
  have hA' : ContDiff ℝ m A := hrel ▸ e.symm.contDiff.comp hA
  have hC' (i : ℕ) (hi : i ≤ m) (x : X) :
      ‖iteratedFDeriv ℝ i A x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * C := by
    rw [← hrel]
    exact (e.symm.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
      hA.contDiffAt (by exact_mod_cast hi)).trans
      (mul_le_mul_of_nonneg_left (hC i hi x) (norm_nonneg _))
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_sqrt_and_inv_sqrt_comp_l2OpNorm hA' hc hlower hC'
  have hp (x : X) : (A x).PosDef := Matrix.PosDef.of_pos_smul_one_le hc (hlower x)
  have hr (r : ℝ) : ContDiff ℝ m (fun x ↦ A x ^ r) :=
    contDiffOn_univ.mp (((Matrix.contDiffOn_rpow r (𝕜 := 𝕜) (n := ι)).restrict_scalars ℝ).comp
      hA'.contDiffOn fun x _ ↦ hp x)
  have hs : ContDiff ℝ m (fun x ↦ CFC.sqrt (A x)) := by
    simpa only [CFC.sqrt_eq_rpow] using hr (1 / 2)
  have ht : ContDiff ℝ m (fun x ↦ (CFC.sqrt (A x))⁻¹) := by
    simpa only [fun x ↦ (hp x).rpow_neg_half_eq_inv_sqrt] using hr (-(1 / 2))
  refine ⟨‖e.toContinuousLinearMap‖ * B, fun i hi x ↦ ⟨?_, ?_⟩⟩
  · simp_rw [← hentry]
    exact (e.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
      hs.contDiffAt (by exact_mod_cast hi)).trans
      (mul_le_mul_of_nonneg_left (hB i hi x).1 (norm_nonneg _))
  · simp_rw [← hentry]
    exact (e.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
      ht.contDiffAt (by exact_mod_cast hi)).trans
      (mul_le_mul_of_nonneg_left (hB i hi x).2 (norm_nonneg _))

end Matrix
