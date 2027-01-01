/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Complex.Pompeiu.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Complex.Pompeiu.Holder.Lp
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# The Cauchy transform as a compact operator from `Lᵖ` to the continuous functions on a disc

Let `T` be the Cauchy transform and `p > 2`. For `u ∈ Lᵖ(ℂ, E)` let `K u` be the function
`z ↦ T(1_B u)(z) - T(1_B u)(c)` on the closed disc `B` of radius `ρ` about `c`. It is continuous, it
vanishes at the centre, and when `E` is complete its weak `\bar∂` derivative in the disc is `u`. By
the global Hölder estimate for `T`, the functions `K u` satisfy a common Hölder condition for `u` in
a bounded set. So `K` is a bounded operator into the continuous functions on the disc, and by the
Arzelà–Ascoli theorem it is compact when `E` is finite-dimensional.

## Main declarations

* `TauCeti.discCauchyTransformL`: the operator `K`, with
  `TauCeti.discCauchyTransformL_apply` for its values.
* `TauCeti.exists_nonneg_norm_discCauchyTransformL_sub_le`: the Hölder estimate for `K u`.
* `TauCeti.isCompactOperator_discCauchyTransformL`: `K` is a compact operator.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, second edition, Chapter V, §A.
-/

public noncomputable section

open MeasureTheory Metric Set Function
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ}

/-- The Cauchy transform of the part of `u` in the disc, normalized to vanish at the centre. -/
private def discCauchy (c : ℂ) (ρ : ℝ) (u : ℂ → E) (z : ℂ) : E :=
  cauchyTransform ((closedBall c ρ).indicator u) z -
    cauchyTransform ((closedBall c ρ).indicator u) c

omit [NormedSpace ℂ E] in
private theorem memLp_indicator (c : ℂ) (ρ : ℝ) (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) :
    MemLp ((closedBall c ρ).indicator u) (ENNReal.ofReal p) volume :=
  (Lp.memLp u).indicator measurableSet_closedBall.nullMeasurableSet

private theorem discCauchy_congr {c : ℂ} {ρ : ℝ} {u v : ℂ → E} (h : u =ᵐ[volume] v) :
    discCauchy c ρ u = discCauchy c ρ v := by
  ext z
  rw [discCauchy, discCauchy, cauchyTransform_congr_ae h.indicator]

private theorem discCauchy_sub (hp : 2 < p) (c : ℂ) (ρ : ℝ)
    (u v : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (z : ℂ) :
    discCauchy c ρ ⇑(u - v) z = discCauchy c ρ u z - discCauchy c ρ v z := by
  have h := cauchyTransform_sub_of_memLp (ENNReal.ofNat_lt_ofReal.2 hp)
    (memLp_indicator c ρ u) support_indicator_subset (memLp_indicator c ρ v)
    support_indicator_subset
  rw [discCauchy_congr (Lp.coeFn_sub u v)]
  simp only [discCauchy, indicator_sub', h, Pi.sub_apply]
  abel

private theorem discCauchy_smul (c : ℂ) (ρ : ℝ) (a : ℂ)
    (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (z : ℂ) :
    discCauchy c ρ ⇑(a • u) z = a • discCauchy c ρ u z := by
  have h : (closedBall c ρ).indicator (a • ⇑u) = a • (closedBall c ρ).indicator u :=
    indicator_const_smul _ a _
  rw [discCauchy_congr (Lp.coeFn_smul a u)]
  simp only [discCauchy, h, cauchyTransform_smul, Pi.smul_apply, smul_sub]

private theorem continuous_discCauchy (hp : 2 < p) (c : ℂ) (ρ : ℝ)
    (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) : Continuous (discCauchy c ρ u) :=
  (continuous_cauchyTransform_of_memLp (ENNReal.ofNat_lt_ofReal.2 hp)
    (memLp_indicator c ρ u) support_indicator_subset).sub continuous_const

private theorem exists_norm_discCauchy_sub_le (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) (ρ : ℝ)
      (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (z w : ℂ),
      ‖discCauchy c ρ u z - discCauchy c ρ u w‖ ≤ C * ‖u‖ * ‖z - w‖ ^ (1 - 2 / p) := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_cauchyTransform_sub_le hp
  refine ⟨C, hC0, fun {E _ _} c ρ u z w ↦ ?_⟩
  rw [discCauchy, discCauchy, sub_sub_sub_cancel_right]
  refine (hC (memLp_indicator c ρ u) z w).trans ?_
  gcongr
  rw [← toReal_eLpNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_indicator_le _
    measurableSet_closedBall.nullMeasurableSet)

variable [Fact (1 ≤ ENNReal.ofReal p)]

private theorem norm_discCauchy_le {C : ℝ} (hC0 : 0 ≤ C) (hp : 2 < p) {c : ℂ} {ρ : ℝ}
    {u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)}
    (hC : ∀ z w, ‖discCauchy c ρ u z - discCauchy c ρ u w‖ ≤ C * ‖u‖ * ‖z - w‖ ^ (1 - 2 / p))
    (z : closedBall c ρ) : ‖discCauchy c ρ u z‖ ≤ C * |ρ| ^ (1 - 2 / p) * ‖u‖ := by
  have hα : 0 ≤ 1 - 2 / p := by rw [sub_nonneg, div_le_one (by linarith)]; exact hp.le
  have hc : discCauchy c ρ u c = 0 := by simp [discCauchy]
  have h := hC z c
  rw [hc, sub_zero] at h
  refine h.trans ?_
  rw [mul_right_comm]
  gcongr
  exact (mem_closedBall_iff_norm.1 z.property).trans (le_abs_self ρ)

/-- **The Cauchy transform into the continuous functions on a disc.** For `p > 2`, the bounded
operator from `Lᵖ(ℂ, E)` to the continuous functions on the closed disc of radius `ρ` about `c`
which sends `u` to `z ↦ T(1_B u)(z) - T(1_B u)(c)`, where `T` is the Cauchy transform and `B` is the
disc. -/
def discCauchyTransformL (hp : 2 < p) (c : ℂ) (ρ : ℝ) :
    Lp E (ENNReal.ofReal p) (volume : Measure ℂ) →L[ℂ] C(closedBall c ρ, E) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u ↦ ⟨fun z ↦ discCauchy c ρ u z,
        (continuous_discCauchy hp c ρ u).comp continuous_subtypeVal⟩
      map_add' := (AddMonoidHom.ofMapSub (fun u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ) ↦
        (⟨fun z ↦ discCauchy c ρ u z, (continuous_discCauchy hp c ρ u).comp
          continuous_subtypeVal⟩ : C(closedBall c ρ, E)))
        fun u v ↦ ContinuousMap.ext fun z ↦ discCauchy_sub hp c ρ u v z).map_add
      map_smul' := fun a u ↦ ContinuousMap.ext fun z ↦ discCauchy_smul c ρ a u z } <| by
    obtain ⟨C, hC0, hC⟩ := exists_norm_discCauchy_sub_le hp
    exact ⟨C * |ρ| ^ (1 - 2 / p), fun u ↦ (ContinuousMap.norm_le _ (by positivity)).2
      (norm_discCauchy_le hC0 hp (hC c ρ u))⟩

/-- The values of `TauCeti.discCauchyTransformL`. -/
theorem discCauchyTransformL_apply (hp : 2 < p) (c : ℂ) (ρ : ℝ)
    (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (z : closedBall c ρ) :
    discCauchyTransformL hp c ρ u z = cauchyTransform ((closedBall c ρ).indicator u) z -
      cauchyTransform ((closedBall c ρ).indicator u) c :=
  (rfl)

/-- The functions in the range of `TauCeti.discCauchyTransformL` vanish at the centre of the
disc. -/
@[simp]
theorem discCauchyTransformL_apply_center (hp : 2 < p) (c : ℂ) (ρ : ℝ)
    (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (hc : c ∈ closedBall c ρ) :
    discCauchyTransformL hp c ρ u ⟨c, hc⟩ = 0 := by
  rw [discCauchyTransformL_apply, sub_self]

/-- The functions `discCauchyTransformL hp c ρ u` are Hölder continuous with exponent `1 - 2 / p`
and a constant proportional to the norm of `u`. The factor depends only on `p`, not on the
coefficient space `E`. -/
theorem exists_nonneg_norm_discCauchyTransformL_sub_le (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) (ρ : ℝ)
      (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (z w : closedBall c ρ),
      ‖discCauchyTransformL hp c ρ u z - discCauchyTransformL hp c ρ u w‖ ≤
        C * ‖u‖ * ‖(z : ℂ) - w‖ ^ (1 - 2 / p) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_discCauchy_sub_le hp
  refine ⟨C, hC0, fun c ρ u z w ↦ ?_⟩
  simpa only [discCauchyTransformL_apply, discCauchy] using hC c ρ u z w

/-- **Compactness of the Cauchy transform.** For `p > 2` and a finite-dimensional space `E`, the
operator `TauCeti.discCauchyTransformL` from `Lᵖ(ℂ, E)` to the continuous functions on a closed
disc is compact. -/
theorem isCompactOperator_discCauchyTransformL [FiniteDimensional ℂ E] (hp : 2 < p) (c : ℂ)
    (ρ : ℝ) : IsCompactOperator (discCauchyTransformL (E := E) hp c ρ) := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_discCauchyTransformL_sub_le hp
  have hα : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one (by linarith)]; exact hp
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (discCauchyTransformL (E := E) hp c ρ).toLinearMap one_pos).2 ?_
  rw [image_eq_range]
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous ?_ fun z ↦
    ⟨closedBall 0 ‖discCauchyTransformL (E := E) hp c ρ‖, isCompact_closedBall _ _, fun u ↦ ?_⟩
  · refine (Metric.uniformEquicontinuous_of_dist_le_mul_rpow (δ := 1) (C := C) zero_lt_one hα
      fun u z w _ ↦ ?_).equicontinuous
    rw [Subtype.dist_eq, dist_eq_norm (z : ℂ), dist_eq_norm]
    refine (hC c ρ u.val z w).trans ?_
    gcongr
    exact mul_le_of_le_one_right hC0 (mem_closedBall_zero_iff.1 u.property)
  · rw [mem_closedBall_zero_iff]
    refine (ContinuousMap.norm_coe_le_norm _ z).trans ?_
    exact ContinuousLinearMap.unit_le_opNorm _ _ (mem_closedBall_zero_iff.1 u.property)

end TauCeti
