/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Analysis.InnerProductSpace.Trace.Free
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Normalizing a path to determinant one

On an `n`-dimensional real space, an endomorphism `A` of positive determinant is rescaled to
determinant one by `(det A)^(-1/n)` (`ContinuousLinearMap.normalizeDet`,
`ContinuousLinearMap.det_normalizeDet`). Along a differentiable path `Γ` of positive determinant,
Jacobi's formula `(det Γ)' = det Γ · tr (Γ' Γ⁻¹)` shows that the normalized path `G` solves the
linear equation `G' = Y G` for the trace-free part `Y = Γ' Γ⁻¹ - (1 / n) tr (Γ' Γ⁻¹) 1` of the
logarithmic derivative of `Γ` (`HasDerivAt.normalizeDet`). So when `Γ` starts at `1`, the
normalized path is the left Dyson series of `Y` (`TauCeti.dysonSeriesLeft_traceFreePart`): every
path of positive determinant from `1` is, up to a positive scalar factor, the propagator of a
trace-free linear equation.

## Main definitions

* `ContinuousLinearMap.normalizeDet A`: the rescaling `(det A)^(-1/n) A`.

## Main results

* `ContinuousLinearMap.det_normalizeDet`: `det (normalizeDet A) = 1` when `det A > 0`.
* `ContinuousLinearMap.normalizeDet_of_det_eq_one`: `normalizeDet` fixes the maps of
  determinant one.
* `ContinuousLinearMap.continuousOn_normalizeDet`: `normalizeDet` is continuous on the maps of
  positive determinant.
* `IsCompact.exists_pos_forall_dist_lt_normalizeDet`: near a compact set of maps of determinant
  one, the determinant is positive and `normalizeDet` moves maps by less than any given `ε`.
* `HasDerivAt.normalizeDet`: the normalized path solves `G' = Y G` for the trace-free part `Y` of
  the logarithmic derivative.
* `TauCeti.dysonSeriesLeft_traceFreePart`: the normalization of a path from `1` is the left Dyson
  series of the trace-free part of its logarithmic derivative.
-/

public section

noncomputable section

open Module

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rescaling `(det A)^(-1/n) A` of an endomorphism `A` of an `n`-dimensional real space, of
determinant one when `det A > 0` (`ContinuousLinearMap.det_normalizeDet`). -/
def normalizeDet (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (A.det ^ (-(finrank ℝ E : ℝ)⁻¹)) • A

/-- Unfolds `normalizeDet`. -/
theorem normalizeDet_def (A : E →L[ℝ] E) :
    normalizeDet A = (A.det ^ (-(finrank ℝ E : ℝ)⁻¹)) • A := by
  rw [normalizeDet]

/-- `normalizeDet` fixes the maps of determinant one. -/
theorem normalizeDet_of_det_eq_one {A : E →L[ℝ] E} (h : A.det = 1) : normalizeDet A = A := by
  simp [normalizeDet, h]

/-- The normalization of a map of positive determinant has determinant one. -/
theorem det_normalizeDet {A : E →L[ℝ] E} (h : 0 < A.det) : (normalizeDet A).det = 1 := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · exact LinearMap.det_eq_one_of_finrank_eq_zero hn _
  rw [normalizeDet, det_smul, ← Real.rpow_natCast, ← Real.rpow_mul h.le, neg_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), Real.rpow_neg_one, inv_mul_cancel₀ h.ne']

/-- `normalizeDet` is continuous on the maps of positive determinant. -/
theorem continuousOn_normalizeDet :
    ContinuousOn (normalizeDet : (E →L[ℝ] E) → E →L[ℝ] E) {A | 0 < A.det} :=
  (continuous_det.continuousOn.rpow_const fun _ hA ↦ Or.inl (ne_of_gt hA)).smul continuousOn_id

end ContinuousLinearMap

open ContinuousLinearMap in
/-- Near a compact set of determinant-one maps, the determinant is positive and the
normalization to determinant one moves by less than any prescribed `ε`. -/
theorem IsCompact.exists_pos_forall_dist_lt_normalizeDet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set (E →L[ℝ] E)} (hK : IsCompact K) (hdet : ∀ A ∈ K, A.det = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A, ∀ B ∈ K, dist A B < δ → 0 < A.det ∧ ‖normalizeDet A - A‖ < ε := by
  set U : Set (E →L[ℝ] E) := {A | 0 < A.det} ∩ (fun A ↦ ‖normalizeDet A - A‖) ⁻¹' Set.Iio ε
  have hUo : IsOpen U :=
    (continuousOn_normalizeDet.sub continuousOn_id).norm.isOpen_inter_preimage
      (isOpen_lt continuous_const continuous_det) isOpen_Iio
  have hKU : K ⊆ U := fun A hA ↦
    ⟨by simp [hdet A hA], by simp [normalizeDet_of_det_eq_one (hdet A hA), hε]⟩
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hUo hKU
  exact ⟨δ, hδ, fun A B hB hAB ↦ hthick (Metric.mem_thickening_iff.2 ⟨B, hB, hAB⟩)⟩

open ContinuousLinearMap TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Normalizing a path to determinant one.** Along a path `Γ` of positive determinant, the
normalized path `(det Γ)^(-1/n) Γ` solves the linear equation `G' = Y G` for the trace-free part
`Y` of the logarithmic derivative `Γ' Γ⁻¹` of `Γ`, by Jacobi's formula. -/
theorem HasDerivAt.normalizeDet {Γ : ℝ → E →L[ℝ] E} {Γ' : E →L[ℝ] E} {t : ℝ}
    (hΓ : HasDerivAt Γ Γ' t) (hpos : 0 < (Γ t).det) :
    HasDerivAt (fun t ↦ normalizeDet (Γ t))
      (traceFreePart ℝ E (Γ' ∘L (Γ t).inverse) * normalizeDet (Γ t)) t := by
  have hinv := isInvertible_iff_det_ne_zero.2 hpos.ne'
  have hAB : Γ t ∘L (Γ t).inverse = 1 := hinv.self_comp_inverse
  have htr := LinearMap.trace_comp_comm' ((Γ t).inverse : E →ₗ[ℝ] E) (Γ' : E →ₗ[ℝ] E)
  have hD : HasDerivAt (fun t ↦ (Γ t).det) ((Γ t).det * traceCLM ℝ E ((Γ t).inverse ∘L Γ')) t := by
    refine ((hasFDerivAt_det_of_comp_eq_one hAB).comp_hasDerivAt t hΓ).congr_deriv ?_
    simp
  refine ((hD.rpow_const (Or.inl hpos.ne')).smul hΓ).congr_deriv ?_
  simp only [ContinuousLinearMap.normalizeDet, traceFreePart_apply, traceCLM_apply,
    Real.rpow_sub_one hpos.ne', ContinuousLinearMap.mul_def, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_assoc, hinv.inverse_comp_self,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  match_scalars
  · ring
  · field_simp
    rw [htr]

namespace TauCeti

/-- The normalization of a path `Γ` from `1` of positive determinant is the left Dyson series of
the trace-free part of its logarithmic derivative `Γ' Γ⁻¹`. -/
theorem dysonSeriesLeft_traceFreePart {Γ Γ' : ℝ → E →L[ℝ] E}
    (hΓ : ∀ t, HasDerivAt Γ (Γ' t) t) (hpos : ∀ t, 0 < (Γ t).det)
    (hc : Continuous fun t ↦ traceFreePart ℝ E (Γ' t ∘L (Γ t).inverse)) (h₀ : Γ 0 = 1) (t : ℝ) :
    dysonSeriesLeft (fun t ↦ traceFreePart ℝ E (Γ' t ∘L (Γ t).inverse)) t =
      normalizeDet (Γ t) := by
  rw [eq_dysonSeriesLeft_mul hc (fun u ↦ (hΓ u).normalizeDet (hpos u)) t, h₀,
    normalizeDet_of_det_eq_one (by rw [ContinuousLinearMap.one_def, det_id]), mul_one]

end TauCeti
