/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete
public import TauCeti.NumericalAnalysis.Parabolic.Projection

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Norm.Growth

/-!
# Spatial error of the semidiscrete parabolic Galerkin method

`TauCeti.PDE.IsSemidiscreteSolution.enorm_sub_le` bounds the spatial error using
`TauCeti.IsRitzProjection.hasDerivWithinAt` and `TauCeti.enorm_le_add_lintegral_of_inner_le`.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti.PDE.IsSemidiscreteSolution

open MeasureTheory

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a finite-dimensional trial space and a form positive on its nonzero elements, the
spatial error is bounded by the initial projected error, the final Ritz defect, and the
integrated derivative Ritz defect. Only pointwise Ritz projection predicates are needed.
See Thomée, proof of Theorem 1.2, (1.23)–(1.29). -/
theorem enorm_sub_le
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {f : ℝ → H}
    {u uh : ℝ → V} (huh : IsSemidiscreteSolution ι A S f uh)
    (hu : DifferentiableOn ℝ u (Ici 0))
    (heq : ∀ s ∈ Ici (0 : ℝ), ∀ v ∈ S,
      ⟪ι (derivWithin u (Ici 0) s), ι v⟫_ℝ + A (u s) v = ⟪f s, ι v⟫_ℝ)
    [FiniteDimensional ℝ S] {Ru Rdu : ℝ → V}
    (hR : ∀ s ∈ Ici (0 : ℝ), IsRitzProjection A S (u s) (Ru s))
    (hRd : ∀ s ∈ Ici (0 : ℝ), IsRitzProjection A S (derivWithin u (Ici 0) s) (Rdu s))
    (hpos : ∀ v ∈ S, v ≠ 0 → 0 < A v v) {t : ℝ} (ht : 0 ≤ t) :
    ‖ι (uh t - u t)‖ₑ ≤ ‖ι (uh 0 - Ru 0)‖ₑ + ‖ι (Ru t - u t)‖ₑ +
      ∫⁻ s in Icc 0 t, ‖ι (Rdu s - derivWithin u (Ici 0) s)‖ₑ := by
  let x (s : ℝ) := ι (uh s - Ru s)
  let x' (s : ℝ) := ι (derivWithin uh (Ici 0) s - Rdu s)
  let d (s : ℝ) := ι (Rdu s - derivWithin u (Ici 0) s)
  have hrad (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      ⟪x s, x' s⟫_ℝ ≤ ‖d s‖ * ‖x s‖ := by
    let v := uh s - Ru s
    have hv : v ∈ S := S.sub_mem (huh.mem_trial s hs) (hR s hs).mem
    have henergy : ⟪x s, x' s⟫_ℝ = -⟪d s, x s⟫_ℝ - A v v := by
      have hbalance := (huh.equation s hs v hv).trans (heq s hs v hv).symm
      have hritz := (hR s hs).apply_eq v hv
      rw [real_inner_comm (x' s) (x s)]
      simp only [x, x', d, v, map_sub, inner_sub_left, inner_sub_right, sub_apply]
        at hbalance hritz ⊢
      linarith
    have hnonneg : 0 ≤ A v v :=
      (eq_or_ne v 0).elim (fun hv0 ↦ by simp [hv0]) (fun hv0 ↦ (hpos v hv hv0).le)
    rw [henergy]
    simpa only [inner_neg_left, norm_neg] using
      (sub_le_self ⟪-d s, x s⟫_ℝ hnonneg).trans (real_inner_le_norm (-d s) (x s))
  have hRu (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt Ru (Rdu s) (Ici 0) s :=
    (hRd s hs).hasDerivWithinAt (hu s hs).hasFDerivWithinAt.hasDerivWithinAt hs hR
      (fun _ hv ↦ IsRitzProjection.eq_zero_of_pos_of_forall_apply_eq_zero hpos hv)
  -- Use the completion because `stronglyMeasurable_derivWithin_Ici` requires completeness.
  let C : H →L[ℝ] UniformSpace.Completion H := UniformSpace.Completion.toComplL
  let L := C.comp ι
  have hmap {w : ℝ → V} {s : ℝ} (hw : DifferentiableWithinAt ℝ w (Ici 0) s) :
      HasDerivWithinAt (L ∘ w) (L (derivWithin w (Ici 0) s)) (Ici 0) s :=
    L.comp_hasDerivWithinAt hw.hasFDerivWithinAt.hasDerivWithinAt
  have hx (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt (C ∘ x) (C (x' s)) (Ici 0) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, x, x', L, map_sub] using
      (hmap (huh.differentiableOn s hs)).fun_sub (L.comp_hasDerivWithinAt (hRu s hs))
  have hm : AEMeasurable (fun s ↦ ‖d s‖) (volume.restrict (Icc 0 t)) := by
    refine (stronglyMeasurable_derivWithin_Ici (L ∘ Ru - L ∘ u)).norm.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hd := (L.comp_hasDerivWithinAt (hRu s hs.1)).sub (hmap (hu s hs.1))
    rw [(hd.mono (Ici_subset_Ici.2 hs.1)).derivWithin (uniqueDiffWithinAt_Ici s), ← map_sub]
    exact UniformSpace.Completion.norm_coe (d s)
  have hb : ‖x t‖ₑ ≤ ‖x 0‖ₑ + ∫⁻ s in Icc 0 t, ‖d s‖ₑ := by
    simpa only [Function.comp_apply, ofReal_norm, C, UniformSpace.Completion.coe_toComplL,
      UniformSpace.Completion.eNorm_coe] using
      enorm_le_add_lintegral_of_inner_le (x := C ∘ x) (x' := fun s ↦ C (x' s)) ht
        (fun s hs ↦ (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
        (fun s hs ↦ (hx s hs.1.le).mono (Ioi_subset_Ici_iff.2 hs.1.le))
        (B := fun s ↦ ‖d s‖) hm (fun s hs ↦ by
          simpa only [C, UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe,
            Function.comp_apply, UniformSpace.Completion.inner_coe] using hrad s hs.1.le)
  calc
    ‖ι (uh t - u t)‖ₑ = ‖x t + ι (Ru t - u t)‖ₑ := by rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖x t‖ₑ + ‖ι (Ru t - u t)‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by simpa only [add_right_comm] using add_le_add_left hb ‖ι (Ru t - u t)‖ₑ

end TauCeti.PDE.IsSemidiscreteSolution
