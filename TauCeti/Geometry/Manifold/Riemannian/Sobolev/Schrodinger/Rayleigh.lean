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
import TauCeti.Analysis.Variational.QuadraticEnergy
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic

/-!
# Lowest weak Schrödinger eigenvalue on a closed manifold

For a bounded real potential, the Dirichlet and potential forms on `H¹` have a lowest weak
eigenvalue relative to the `L²` norm. Adding a positive mass shift makes the form coercive.
Rellich compactness gives an eigenfunction attaining the optimal Rayleigh bound. Conversely, every
element of `H¹` attaining a lower Rayleigh bound is a weak eigenfunction
(`TauCeti.Manifold.SobolevH1.dirichletForm_add_potentialForm_eq_mul_inner_of_eq`).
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

/-- **Rayleigh minimizers are weak Schrödinger eigenfunctions.** If `μ ‖w‖²_{L²} ≤ D(w, w) +
P_V(w, w)` for every `w ∈ H¹(M)` and `w` attains this bound, then
`D(w, v) + P_V(w, v) = μ ⟪w, v⟫_{L²}` for every `v ∈ H¹(M)`. -/
theorem dirichletForm_add_potentialForm_eq_mul_inner_of_eq
    (V : Lp ℝ ∞ (riemannianVolume I M)) {μ : ℝ}
    (hμ : ∀ w : SobolevH1 I M, μ * ‖toLp w‖ ^ 2 ≤ dirichletForm w w + potentialForm V w w)
    {w : SobolevH1 I M} (hw : dirichletForm w w + potentialForm V w w = μ * ‖toLp w‖ ^ 2)
    (v : SobolevH1 I M) :
    dirichletForm w v + potentialForm V w v = μ * ⟪toLp w, toLp v⟫_ℝ := by
  -- `w` minimizes the energy of the symmetric form `D + P_V - μ ⟪·, ·⟫_{L²}`, which is
  -- nonnegative and vanishes at `w`.
  set a := toLp.shiftedForm (dirichletForm + potentialForm V) (-μ)
  have hsymm (u u' : SobolevH1 I M) :
      (dirichletForm + potentialForm V : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ) u u' =
        star ((dirichletForm + potentialForm V : SobolevH1 I M →L[ℝ] _ →L[ℝ] ℝ) u' u) := by
    simp only [add_apply, dirichletForm_comm u u', potentialForm_comm V u u', star_trivial]
  have hmin (u : SobolevH1 I M) (_ : u ∈ (⊤ : Submodule ℝ (SobolevH1 I M))) :
      a.quadraticEnergy 0 w ≤ a.quadraticEnergy 0 (w + u) := by
    simp only [a, ContinuousLinearMap.quadraticEnergy_apply,
      ContinuousLinearMap.re_shiftedForm_self, add_apply, zero_apply, map_zero, RCLike.re_to_real]
    linarith [hμ (w + u)]
  have h := ContinuousLinearMap.apply_eq_of_forall_le_quadraticEnergy_add 0
    (ContinuousLinearMap.shiftedForm_eq_star toLp hsymm (-μ)) hmin (Submodule.mem_top (x := v))
  rw [ContinuousLinearMap.shiftedForm_apply, add_apply, add_apply, zero_apply,
    RCLike.ofReal_real_eq_id, id_eq] at h
  linear_combination h

end TauCeti.Manifold.SobolevH1
