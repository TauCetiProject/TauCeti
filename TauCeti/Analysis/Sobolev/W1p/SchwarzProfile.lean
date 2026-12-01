/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.W1p.PolyaSzego
public import TauCeti.Analysis.Sobolev.WeakDeriv.Radial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Monotone

/-!
# The radial profile of the Schwarz rearrangement of a `W^{1,1}` function

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `n`, and let
`u : W1p volume ⊤ 1` be a `W^{1,1}` function on `E`. The Schwarz rearrangement of its positive part
is `u* x = v ‖x‖` for the radial profile `v = schwarzProfile volume (ENNReal.ofReal ∘ u)`, which is
nonincreasing and finite at every positive radius. Since `u*` lies in `W^{1,1}` with weak gradient
`G = W1p.gradient (W1p.schwarzRearrangement u)` (the `W^{1,1}` Pólya–Szegő theorem), the real
profile `V r = (v r).toReal` is weakly differentiable on `(0, ∞)`, with weak derivative the
spherical mean

`V' r = ⨍ y in sphere 0 r, ⟪G y, ‖y‖⁻¹ • y⟫ ∂Hⁿ⁻¹`

(`TauCeti.W1p.hasWeakLineDerivOn_Ioi_toReal_schwarzProfile`). Consequently `V` is absolutely
continuous on every compact subinterval of `(0, ∞)`
(`TauCeti.W1p.absolutelyContinuousOnInterval_toReal_schwarzProfile`) and its classical derivative
is this spherical mean at almost every positive radius
(`TauCeti.W1p.ae_hasDerivAt_toReal_schwarzProfile`). Polar integration then bounds the weighted
integral `n ω_n ∫₀^∞ |V' r| rⁿ⁻¹ dr` by `∫ ‖∇u‖`
(`TauCeti.W1p.lintegral_enorm_deriv_toReal_schwarzProfile_le`).

The weak derivative alone determines `V` only almost everywhere; it is monotonicity that makes the
absolutely continuous representative equal to `V` at every positive radius, since a monotone
function agreeing almost everywhere with a continuous one agrees with it everywhere
(`AntitoneOn.eqOn_of_ae_eq`).

## References

* G. Bianchi, R. J. Gardner, P. Gronchi, M. Kiderlen, *The Pólya–Szegő inequality for smoothing
  rearrangements*, J. Funct. Anal. **287** (2024), Theorem 6.3.
* J. Brothers, W. P. Ziemer, *Minimal rearrangements of Sobolev functions*, J. Reine Angew. Math.
  **384** (1988), 153–179.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.W1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **The weak derivative of the radial profile.** For `u ∈ W^{1,1}(E)`, the real radial profile
`r ↦ (schwarzProfile volume (ENNReal.ofReal ∘ u) r).toReal` of the Schwarz rearrangement of the
positive part of `u` has weak derivative on `(0, ∞)` the spherical mean over `sphere 0 r` of the
radial component `⟪G y, ‖y‖⁻¹ • y⟫` of the weak gradient `G` of the rearrangement. -/
theorem hasWeakLineDerivOn_Ioi_toReal_schwarzProfile (u : W1p (volume : Measure E) ⊤ 1) :
    HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal)
      (fun r ↦ ⨍ y in sphere (0 : E) r,
        ⟪W1p.gradient (W1p.schwarzRearrangement u) y, ‖y‖⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1]) 1 := by
  have h := hasWeakFDerivOn_toReal_schwarzRearrangement u
  simp_rw [schwarzRearrangement_eq_schwarzProfile] at h
  simpa only [innerSL_apply_apply] using HasWeakFDerivOn.hasWeakLineDerivOn_Ioi_of_comp_norm
    (V := fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) h

/-- On a compact subinterval `[a, b]` of `(0, ∞)`, the real radial profile of the Schwarz
rearrangement of `u ∈ W^{1,1}(E)` is, at every point of `(a, b)`, a constant plus the primitive of
its weak derivative from `a`, and that weak derivative is integrable on `[a, b]`. -/
private theorem integrableOn_Icc_and_exists_eqOn_add_intervalIntegral
    (u : W1p (volume : Measure E) ⊤ 1) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun r ↦ ⨍ y in sphere (0 : E) r,
        ⟪W1p.gradient (W1p.schwarzRearrangement u) y, ‖y‖⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1])
        (Icc a b) ∧
      ∃ c, EqOn
        (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal)
        (fun t ↦ c + ∫ s in a..t, ⨍ y in sphere (0 : E) s,
          ⟪W1p.gradient (W1p.schwarzRearrangement u) y, ‖y‖⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1])
        (Ioo a b) := by
  have h := hasWeakLineDerivOn_Ioi_toReal_schwarzProfile u
  have hsub : Icc a b ⊆ Ioi 0 := fun r hr ↦ ha.trans_le hr.1
  have hint := h.locallyIntegrableOn_deriv.integrableOn_compact_subset hsub isCompact_Icc
  refine ⟨hint, ?_⟩
  -- On `(a, b)` the profile is a constant plus the primitive of its weak derivative, a.e.
  have hab' : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioi 0, isOpen_Ioi⟩ :=
    fun r hr ↦ hsub (Ioo_subset_Icc_self hr)
  obtain ⟨c, hc⟩ := (h.mono hab').exists_ae_eq_add_intervalIntegral_left
    (hint.mono_set Ioo_subset_Icc_self)
  refine ⟨c, AntitoneOn.eqOn_of_ae_eq (fun r hr s _ hrs ↦ ?_) ?_ hc⟩
  · -- The profile is nonincreasing and finite at positive radii.
    exact ENNReal.toReal_mono ((W1p.integrable_value u).schwarzProfile_ofReal_ne_top
      (ha.trans hr.1)) (antitone_schwarzProfile _ _ hrs)
  · have hcont := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hint)
      (left_mem_uIcc (a := a) (b := b))
    rw [uIcc_of_le hab.le] at hcont
    exact (continuousOn_const.add hcont).mono Ioo_subset_Icc_self

/-- **Absolute continuity of the radial profile.** For `u ∈ W^{1,1}(E)`, the real radial profile
`r ↦ (schwarzProfile volume (ENNReal.ofReal ∘ u) r).toReal` of the Schwarz rearrangement of the
positive part of `u` is absolutely continuous on every compact interval of positive radii. -/
theorem absolutelyContinuousOnInterval_toReal_schwarzProfile (u : W1p (volume : Measure E) ⊤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval
      (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) a b := by
  -- Work on an open interval `(a', b')` of positive radii containing `[a, b]`.
  set a' := min a b / 2
  set b' := max a b + 1
  have ha' : 0 < a' := half_pos (lt_min ha hb)
  have hsub : uIcc a b ⊆ Ioo a' b' := fun r hr ↦
    ⟨(half_lt_self (lt_min ha hb)).trans_le hr.1, hr.2.trans_lt (lt_add_one _)⟩
  obtain ⟨hint, c, hc⟩ := integrableOn_Icc_and_exists_eqOn_add_intervalIntegral u ha'
    ((hsub left_mem_uIcc).1.trans (hsub left_mem_uIcc).2)
  have hab' : a' ≤ b' := ((hsub left_mem_uIcc).1.trans (hsub left_mem_uIcc).2).le
  -- The constant plus primitive is absolutely continuous on `[a', b']`, hence on `[a, b]`.
  have hW : AbsolutelyContinuousOnInterval (fun t ↦ c + ∫ s in a'..t, ⨍ y in sphere (0 : E) s,
      ⟪W1p.gradient (W1p.schwarzRearrangement u) y, ‖y‖⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1]) a' b' :=
    (contDiffOn_const.absolutelyContinuousOnInterval).add
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab').2
        hint).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine (hW.mono ?_).congr fun r hr ↦ (hc (hsub hr)).symm
  rw [uIcc_of_le hab']
  exact hsub.trans Ioo_subset_Icc_self

/-- **The derivative of the radial profile.** For `u ∈ W^{1,1}(E)`, at almost every positive
radius `r` the real radial profile `r ↦ (schwarzProfile volume (ENNReal.ofReal ∘ u) r).toReal` of
the Schwarz rearrangement of the positive part of `u` is differentiable, with derivative the
spherical mean over `sphere 0 r` of the radial component `⟪G y, ‖y‖⁻¹ • y⟫` of the weak gradient
`G` of the rearrangement. -/
theorem ae_hasDerivAt_toReal_schwarzProfile (u : W1p (volume : Measure E) ⊤ 1) :
    ∀ᵐ r, 0 < r → HasDerivAt
      (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal)
      (⨍ y in sphere (0 : E) r,
        ⟪W1p.gradient (W1p.schwarzRearrangement u) y, ‖y‖⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1]) r := by
  -- On each interval `((k + 1)⁻¹, k + 2)` the profile is a constant plus a primitive, which is
  -- differentiable almost everywhere by Lebesgue's differentiation theorem.
  have hk (k : ℕ) : ∀ᵐ r, r ∈ Ioo ((k + 1 : ℝ)⁻¹) (k + 2) → HasDerivAt
      (fun r ↦ (schwarzProfile volume (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal)
      (⨍ y in sphere (0 : E) r,
        ⟪W1p.gradient (W1p.schwarzRearrangement u) y, ‖y‖⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1]) r := by
    have hlt : (k + 1 : ℝ)⁻¹ < k + 2 :=
      (inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])).trans_lt
        (by linarith [k.cast_nonneg (α := ℝ)])
    obtain ⟨hint, c, hc⟩ :=
      integrableOn_Icc_and_exists_eqOn_add_intervalIntegral u (by positivity) hlt
    filter_upwards [((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2
      hint).ae_hasDerivAt_integral] with r hr hrI
    have hrI' : r ∈ uIcc (k + 1 : ℝ)⁻¹ (k + 2) := by
      rw [uIcc_of_le hlt.le]
      exact Ioo_subset_Icc_self hrI
    exact ((hr hrI') _ left_mem_uIcc).const_add c |>.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds hrI.1 hrI.2) hc)
  filter_upwards [ae_all_iff.2 hk] with r hr hr0
  obtain ⟨k, hk⟩ := exists_nat_gt (max r r⁻¹)
  refine hr k ⟨inv_lt_of_inv_lt₀ hr0 ?_, ?_⟩
  · linarith [(le_max_right r r⁻¹).trans_lt hk]
  · linarith [(le_max_left r r⁻¹).trans_lt hk]

/-- The derivative of the radial profile at almost every radius `r > 0`, weighted by the area of
`sphere 0 r`, is controlled by the integral of the weak gradient of the rearrangement over that
sphere. -/
private theorem ae_enorm_deriv_toReal_schwarzProfile_mul_le (u : W1p (volume : Measure E) ⊤ 1) :
    ∀ᵐ r, r ∈ Ioi 0 →
      ‖deriv (fun r ↦ (schwarzProfile volume
          (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) r‖ₑ *
        μHE[finrank ℝ E - 1] (sphere (0 : E) r) ≤
      ∫⁻ y in sphere (0 : E) r, ‖W1p.gradient (W1p.schwarzRearrangement u) y‖ₑ
        ∂μHE[finrank ℝ E - 1] := by
  filter_upwards [ae_hasDerivAt_toReal_schwarzProfile u] with r hr hr0
  set G := W1p.gradient (W1p.schwarzRearrangement u)
  have hfin : μHE[finrank ℝ E - 1] (sphere (0 : E) r) ≠ ∞ :=
    (euclideanHausdorffMeasure_sphere_lt_top 0 r).ne
  have hpos : μHE[finrank ℝ E - 1] (sphere (0 : E) r) ≠ 0 := by
    rw [euclideanHausdorffMeasure_sphere 0 hr0]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne')
      (measure_ball_pos volume 0 one_pos).ne')
      (pow_ne_zero _ (ENNReal.ofReal_pos.2 hr0).ne')
  -- The mean times the area is the integral, which is at most the integral of the norm.
  rw [(hr hr0).deriv, setAverage_eq, eNorm_smul, measureReal_def,
    Real.eNorm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hpos hfin), ENNReal.ofReal_toReal hfin,
    mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hpos hfin, one_mul]
  refine eNorm_integral_le_lintegral_eNorm _ |>.trans (lintegral_mono fun y ↦ ?_)
  -- The radial component of `G y` is at most its norm.
  refine eNorm_le_iff_norm_le.2 ((abs_real_inner_le_norm _ _).trans ?_)
  rw [norm_smul, norm_inv, norm_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _))

/-- **The weighted bound for the derivative of the radial profile.** For `u ∈ W^{1,1}(E)` with
`E` of dimension `n`, the derivative of the real radial profile `v` of the Schwarz rearrangement of
the positive part of `u` satisfies `n ω_n ∫₀^∞ |v' r| rⁿ⁻¹ dr ≤ ∫ ‖∇u‖`, where
`ω_n = volume (ball 0 1)`. -/
theorem lintegral_enorm_deriv_toReal_schwarzProfile_le (u : W1p (volume : Measure E) ⊤ 1) :
    finrank ℝ E * volume (ball (0 : E) 1) *
        ∫⁻ r in Ioi 0, ‖deriv (fun r ↦ (schwarzProfile volume
          (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) r‖ₑ *
          ENNReal.ofReal r ^ (finrank ℝ E - 1) ≤
      ∫⁻ x, ‖W1p.gradient u x‖ₑ := by
  set G := W1p.gradient (W1p.schwarzRearrangement u)
  -- Absorb the constant into the area `n ω_n rⁿ⁻¹` of `sphere 0 r`.
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne)]
  calc _ = ∫⁻ r in Ioi 0, ‖deriv (fun r ↦ (schwarzProfile volume
          (fun y ↦ ENNReal.ofReal (W1p.value u y)) r).toReal) r‖ₑ *
            μHE[finrank ℝ E - 1] (sphere (0 : E) r) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [euclideanHausdorffMeasure_sphere 0 hr]
        ring
    _ ≤ ∫⁻ r in Ioi 0, ∫⁻ y in sphere (0 : E) r, ‖G y‖ₑ ∂μHE[finrank ℝ E - 1] :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_enorm_deriv_toReal_schwarzProfile_mul_le u)
    _ = ∫⁻ x, ‖G x‖ₑ :=
        (lintegral_eq_lintegral_Ioi_setLIntegral_sphere 0
          (Lp.stronglyMeasurable _).measurable.eNorm).symm
    _ ≤ ∫⁻ x, ‖W1p.gradient u x‖ₑ := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (W1p.integrable_gradient _),
          ← ofReal_integral_norm_eq_lintegral_eNorm (W1p.integrable_gradient _)]
        exact ENNReal.ofReal_le_ofReal (integral_norm_gradient_schwarzRearrangement_le u)

end TauCeti.W1p
