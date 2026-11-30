/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform derivative bounds for positive matrix powers

Real powers of a smooth uniformly positive matrix field have bounded derivatives whenever
the field does. This gives uniform derivative bounds on the square root and inverse square
root used to normalize the positive time coefficient of a symmetric hyperbolic system.

## Main results

* `Matrix.exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm` and
  `Matrix.exists_bound_iteratedFDeriv_rpow_comp` — uniform derivative bounds for a real power of
  a matrix field with a positive Loewner lower bound, in the Euclidean operator norm and in the
  entrywise norm;
* `Matrix.exists_bound_iteratedFDeriv_sqrt_comp_l2_opNorm` and
  `Matrix.exists_bound_iteratedFDeriv_sqrt_comp` — the same bounds for its square root and
  inverse square root.
-/

public section

open Function Matrix Set
open scoped ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 : Type*} [RCLike 𝕜]
attribute [local instance] Matrix.l2OpNormedAlgebraReal
private abbrev Mat (ι 𝕜 : Type*) := Matrix ι ι 𝕜

private noncomputable def rootBoundSet (c C : ℝ) : Set (Mat ι 𝕜) :=
  Metric.closedBall 0 C ∩ {Q | c • (1 : Mat ι 𝕜) ≤ Q}

private theorem isCompact_rootBoundSet (c C : ℝ) :
    IsCompact (rootBoundSet (ι := ι) (𝕜 := 𝕜) c C) :=
  (isCompact_closedBall 0 C).inter_right (isClosed_le continuous_const continuous_id)

/-- A function smooth on an open set `U` has uniformly bounded derivatives along a smooth
field with uniformly bounded derivatives and values in a compact subset of `U`. -/
private theorem exists_bound_iteratedFDeriv_comp_of_isCompact {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {U K : Set E} {A : X → E} {m : ℕ}
    {C : ℝ} (hg : ContDiffOn ℝ m g U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hA : ContDiff ℝ m A) (hAK : ∀ x, A x ∈ K)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (g ∘ A) x‖ ≤ C' := by
  -- The derivatives of `g` up to order `m` are bounded on `K` by `B`; apply the chain rule
  -- bound to `g ∘ A`, then make it uniform in the order `i ≤ m`.
  obtain ⟨B, hB⟩ := hg.exists_bound_iteratedFDerivWithin hU.uniqueDiffOn hK hKU
  let D := max 1 C
  have hD : 1 ≤ D := le_max_left _ _
  have hcomp (i : ℕ) (hi : i ≤ m) (x : X) :
      ‖iteratedFDeriv ℝ i (g ∘ A) x‖ ≤ (Nat.factorial i : ℝ) * B * D ^ i := by
    rw [← iteratedFDerivWithin_univ]
    refine norm_iteratedFDerivWithin_comp_le hg hA.contDiffOn (by exact_mod_cast hi)
      hU.uniqueDiffOn uniqueDiffOn_univ (fun y _ ↦ hKU (hAK y)) (mem_univ x)
      (fun j hj ↦ hB j (hj.trans hi) _ (hAK x)) fun j hj hj' ↦ ?_
    rw [iteratedFDerivWithin_univ]
    exact (hC j (hj'.trans hi) x).trans ((le_max_right _ _).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hD hj))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le m) _ (hAK 0))
  exact ⟨(Nat.factorial m : ℝ) * B * D ^ m, fun i hi x ↦ (hcomp i hi x).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hB0)
    (pow_le_pow_right₀ hD hi) (pow_nonneg (zero_le_one.trans hD) _)
    (mul_nonneg (Nat.cast_nonneg _) hB0))⟩

/-- If a `C^m` matrix field has a positive Loewner lower bound `c • 1 ≤ A x` and uniformly
bounded derivatives up to order `m`, then each real power of it also has uniformly bounded
derivatives up to order `m`. All norms are Euclidean operator norms. -/
theorem exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m A) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) (s : ℝ) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ A y ^ s) x‖ ≤ C' := by
  -- The power `g` of the Hermitian part is smooth on the open set `U` where that part is
  -- positive definite, and agrees with `Q ^ s` on Hermitian `Q`.
  let U : Set (Mat ι 𝕜) := (selfAdjointPartL ℝ (Mat ι 𝕜)) ⁻¹'
    {Q : selfAdjoint (Mat ι 𝕜) | (Q : Mat ι 𝕜).PosDef}
  let g : Mat ι 𝕜 → Mat ι 𝕜 := fun Q ↦ (selfAdjointPartL ℝ (Mat ι 𝕜) Q : Mat ι 𝕜) ^ s
  have hU : IsOpen U := Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
    (selfAdjointPartL ℝ (Mat ι 𝕜)).continuous
  have hg : ContDiffOn ℝ m g U :=
    ((Matrix.contDiffOn_rpow s (𝕜 := 𝕜) (n := ι)).restrict_scalars ℝ).comp
      (((selfAdjoint.submodule ℝ (Mat ι 𝕜)).subtypeL.comp
        (selfAdjointPartL ℝ (Mat ι 𝕜))).contDiff.contDiffOn) (fun _ h ↦ h)
  have hherm {Q : Mat ι 𝕜} (hQ : Q.IsHermitian) : (selfAdjointPartL ℝ (Mat ι 𝕜) Q : Mat ι 𝕜) = Q :=
    (isHermitian_iff_isSelfAdjoint.mp hQ).coe_selfAdjointPart_apply ℝ
  -- The field takes values in the compact set `rootBoundSet c C ⊆ U`.
  have hKU : rootBoundSet (ι := ι) (𝕜 := 𝕜) c C ⊆ U := fun Q hQ ↦ by
    have hp := Matrix.PosDef.of_pos_smul_one_le hc hQ.2
    rwa [Set.mem_preimage, Set.mem_ofPred_eq, hherm hp.isHermitian]
  have hAK (x : X) : A x ∈ rootBoundSet c C := by
    refine ⟨?_, hlower x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := A)]
    exact hC 0 (Nat.zero_le _) x
  have hfg : (g ∘ A) = fun y ↦ A y ^ s :=
    funext fun y ↦ congrArg (fun Q : Mat ι 𝕜 ↦ Q ^ s)
      (hherm (Matrix.PosDef.of_pos_smul_one_le hc (hlower y)).isHermitian)
  rw [← hfg]
  exact exists_bound_iteratedFDeriv_comp_of_isCompact hg hU (isCompact_rootBoundSet c C) hKU
    hA hAK hC

/-- If a `C^m` matrix field has a positive Loewner lower bound `c • 1 ≤ A x` and uniformly
bounded derivatives up to order `m`, then its square root and its inverse square root also have
uniformly bounded derivatives up to order `m`. All norms are Euclidean operator norms. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp_l2_opNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m A) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i A x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ CFC.sqrt (A y)) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ (CFC.sqrt (A y))⁻¹) x‖ ≤ C' := by
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm hA hc hlower hC (1 / 2)
  obtain ⟨D, hD⟩ := exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm hA hc hlower hC (-(1 / 2))
  have hP (x : X) : (A x).PosDef := Matrix.PosDef.of_pos_smul_one_le hc (hlower x)
  refine ⟨max B D, fun i hi x ↦ ⟨?_, ?_⟩⟩
  · simpa only [CFC.sqrt_eq_rpow] using (hB i hi x).trans (le_max_left B D)
  · simpa only [(hP _).rpow_neg_half_eq_inv_sqrt] using
      (hD i hi x).trans (le_max_right B D)

/-- The entrywise form of `Matrix.exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm`: if a `C^m`
matrix field has a positive Loewner lower bound and uniformly bounded entrywise derivatives up
to order `m`, then so does each real power of it. -/
theorem exists_bound_iteratedFDeriv_rpow_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m (fun x ↦ Matrix.of.symm (A x))) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y)) x‖ ≤ C) (s : ℝ) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y ^ s)) x‖ ≤ C' := by
  -- Transport hypotheses and conclusion along the continuous linear equivalence `Matrix.of.symm`.
  let e : Matrix ι ι 𝕜 ≃L[ℝ] (ι → ι → 𝕜) := (ofLinearEquiv ℝ).symm.toContinuousLinearEquiv
  have he : ⇑e = Matrix.of.symm := by
    simp only [e, LinearEquiv.coe_toContinuousLinearEquiv', coe_ofLinearEquiv_symm]
  have hA' : ContDiff ℝ m A := e.comp_contDiff_iff.mp (by rwa [he])
  have hC' (i : ℕ) (hi : i ≤ m) (x : X) :
      ‖iteratedFDeriv ℝ i A x‖ ≤ ‖(e.symm : (ι → ι → 𝕜) →L[ℝ] Matrix ι ι 𝕜)‖ * C := by
    have hAe : A = e.symm ∘ (e ∘ A) := by simp [Function.comp_def]
    rw [hAe, e.symm.iteratedFDeriv_comp_left, he]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_left (hC i hi x) (norm_nonneg _))
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_rpow_comp_l2_opNorm hA' hc hlower hC' s
  refine ⟨‖(e : Matrix ι ι 𝕜 →L[ℝ] (ι → ι → 𝕜))‖ * B, fun i hi x ↦ ?_⟩
  rw [show (fun y ↦ Matrix.of.symm (A y ^ s)) = e ∘ fun y ↦ A y ^ s by
      rw [he, Function.comp_def],
    e.iteratedFDeriv_comp_left]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (hB i hi x) (norm_nonneg _))

/-- If a `C^m` matrix field has a positive Loewner lower bound `c • 1 ≤ A x` and uniformly
bounded entrywise derivatives up to order `m`, then its square root and its inverse square root
also have uniformly bounded entrywise derivatives up to order `m`. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix ι ι 𝕜} {m : ℕ} {c C : ℝ}
    (hA : ContDiff ℝ m (fun x ↦ Matrix.of.symm (A x))) (hc : 0 < c)
    (hlower : ∀ x, c • (1 : Matrix ι ι 𝕜) ≤ A x)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (A y)) x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm (CFC.sqrt (A y))) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ Matrix.of.symm ((CFC.sqrt (A y))⁻¹)) x‖ ≤ C' := by
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_rpow_comp hA hc hlower hC (1 / 2)
  obtain ⟨D, hD⟩ := exists_bound_iteratedFDeriv_rpow_comp hA hc hlower hC (-(1 / 2))
  have hP (x : X) : (A x).PosDef := Matrix.PosDef.of_pos_smul_one_le hc (hlower x)
  refine ⟨max B D, fun i hi x ↦ ⟨?_, ?_⟩⟩
  · simpa only [CFC.sqrt_eq_rpow] using (hB i hi x).trans (le_max_left B D)
  · simpa only [(hP _).rpow_neg_half_eq_inv_sqrt] using
      (hD i hi x).trans (le_max_right B D)

end Matrix
