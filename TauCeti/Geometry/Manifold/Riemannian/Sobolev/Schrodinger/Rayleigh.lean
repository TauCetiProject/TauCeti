/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic

/-!
# Lowest weak Schrödinger eigenvalue on a closed manifold

For a bounded real potential, the Dirichlet and potential forms on `H¹` have a lowest weak
eigenvalue relative to the `L²` norm. Adding a positive mass shift makes the form coercive.
Rellich compactness gives an eigenfunction attaining the optimal Rayleigh bound.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A mass shift above the essential bound of the potential gives coercivity of the
Schrödinger form. -/
theorem isCoercive_shiftedForm_dirichletForm_add_potentialForm
    (V : Lp ℝ ∞ (riemannianVolume I M)) {c : ℝ} (hc : ‖V‖ < c) :
    IsCoercive (toLp.shiftedForm (dirichletForm + potentialForm V) c) := by
  refine ⟨min 1 (c - ‖V‖), lt_min one_pos (sub_pos.mpr hc), fun w ↦ ?_⟩
  have hD := dirichletForm_self_nonneg w
  have hV := (neg_le_of_abs_le (abs_potentialForm_self_le V w))
  rw [mul_assoc, ← sq, norm_sq_eq_dirichletForm_add, ContinuousLinearMap.shiftedForm_apply,
    add_apply, add_apply, real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id, id_eq]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 (c - ‖V‖)) hD,
    mul_le_mul_of_nonneg_right (min_le_right 1 (c - ‖V‖)) (sq_nonneg ‖toLp w‖)]

/-- The lowest weak eigenvalue of the Schrödinger form `D + P_V` is attained on a nonempty
closed manifold and is a lower bound for every Rayleigh quotient. -/
theorem exists_lowest_weakSchrodingerEigenpair [I.Boundaryless] [Nonempty M]
    (V : Lp ℝ ∞ (riemannianVolume I M)) :
    ∃ (lam : ℝ) (u : SobolevH1 I M), u ≠ 0 ∧
      (∀ w : SobolevH1 I M,
        dirichletForm u w + potentialForm V u w = lam * ⟪toLp u, toLp w⟫_ℝ) ∧
      ∀ w : SobolevH1 I M, lam * ‖toLp w‖ ^ 2 ≤ dirichletForm w w + potentialForm V w w := by
  let c := ‖V‖ + 1
  have hc : ‖V‖ < c := lt_add_of_pos_right _ one_pos
  let B := toLp.shiftedForm (dirichletForm + potentialForm V) c
  have hB : IsCoercive B := isCoercive_shiftedForm_dirichletForm_add_potentialForm V hc
  have hB_apply (u w : SobolevH1 I M) :
      B u w = dirichletForm u w + potentialForm V u w + c * ⟪toLp u, toLp w⟫_ℝ := by
    simp only [B, ContinuousLinearMap.shiftedForm_apply, add_apply, RCLike.ofReal_real_eq_id, id_eq]
  have hcomm (u w : SobolevH1 I M) : B u w = B w u := by
    rw [hB_apply, hB_apply]
    rw [dirichletForm_comm u w, potentialForm_comm V u w, real_inner_comm (toLp u) (toLp w)]
  have hJ : (toLp (I := I) (M := M)) ≠ 0 := by
    intro h
    let u : C^∞⟮I, M; ℝ⟯ := 1
    have hu : toLp (ofSmooth u) = 0 := by rw [h, zero_apply]
    rw [toLp_ofSmooth] at hu
    have hzero : ContinuousMap.ofClass u = 0 :=
      ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (riemannianVolume I M)
        (hu.trans (map_zero _).symm)
    exact one_ne_zero (congrArg (· (Classical.arbitrary M)) hzero)
  obtain ⟨u, hu, heq⟩ :=
    hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner isCompactOperator_toLp hcomm hJ
  refine ⟨‖hB.formSolutionOperator toLp‖⁻¹ - c, u, hu, fun w ↦ ?_, fun w ↦ ?_⟩
  · specialize heq w
    rw [hB_apply] at heq
    rw [sub_mul]
    linarith
  · have h := hB.inv_norm_formSolutionOperator_mul_norm_apply_sq_le toLp hcomm w
    rw [hB_apply, real_inner_self_eq_norm_sq] at h
    rw [sub_mul]
    linarith

end TauCeti.Manifold.SobolevH1
