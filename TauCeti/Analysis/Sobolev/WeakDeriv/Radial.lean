/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Euclidean.Volume.Polar
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.Analysis.Distribution.TestFunction.Radial
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Support
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Weak derivatives of radial functions

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `n`, and let
`w x = V ‖x‖` be a radial function on `E` with a weak derivative `G` on the whole space. This file
proves that the profile `V` is weakly differentiable on the half-line `(0, ∞)`, with weak
derivative the spherical mean of the radial derivative of `w`:

`V' r = ⨍ y in sphere 0 r, G y (‖y‖⁻¹ • y) ∂Hⁿ⁻¹`

(`TauCeti.HasWeakFDerivOn.hasWeakLineDerivOn_Ioi_of_comp_norm`), where `Hⁿ⁻¹ = μHE[n - 1]` is the
normalized Hausdorff measure. The profile and this weak derivative are locally integrable on
`(0, ∞)` but need not be integrable near `0`: radial functions such as `‖x‖ ^ (-α)` with
`0 < α < n - 1` are weakly differentiable on the whole space with an unbounded profile.

Conversely, if `V` has weak derivative `V'` on `(0, ∞)`, then `x ↦ V ‖x‖` has weak gradient
`x ↦ V' ‖x‖ ‖x‖⁻¹ x` on `E \ {0}` (`TauCeti.HasWeakLineDerivOn.hasWeakFDerivOn_comp_norm`). So the
weak gradient of a radial function is radial: its tangential components vanish, and its radial
component at almost every point is the weak derivative of the profile, not only its mean over
spheres. On an annulus `a < ‖x‖ < b` the profile is a constant plus the primitive of `V'`; replacing
`V'` by continuous approximations in `L¹(a, b)` gives classically differentiable radial functions,
whose classical gradients converge in `L¹` of the annulus by polar integration, and the weak
gradient passes to the limit.

By the fundamental theorem of calculus for weak derivatives on an interval
(`TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral`), the profile then agrees almost
everywhere on every compact subinterval of `(0, ∞)` with an absolutely continuous function. For the
Schwarz rearrangement of a `W^{1,1}` function this is used in
`TauCeti.Analysis.Sobolev.W1p.SchwarzProfile` to show that the radial profile is absolutely
continuous away from the origin.

## Proof

For a test function `χ` on `(0, ∞)` let `k r = χ r / rⁿ` and consider the test vector field
`Φ x = k ‖x‖ • x` on `E` (`TauCeti.radialTestField`), which vanishes near the origin. Its
divergence is `n k ‖x‖ + ‖x‖ k' ‖x‖ = χ' ‖x‖ / ‖x‖ⁿ⁻¹`
(`TauCeti.divergenceCLM_radialTestField`), so integrating the identity `∫ div Φ • w = -∫ G Φ`
in polar coordinates gives, on the left, `n ω_n ∫ χ' V` by Mathlib's
`MeasureTheory.integral_fun_norm_addHaar`, and on the right, by
`TauCeti.integral_eq_integral_Ioi_setIntegral_sphere`, the integral over `r > 0` of `χ r / rⁿ⁻¹`
times the integral over `sphere 0 r` of the radial derivative. The area `n ω_n rⁿ⁻¹` of
`sphere 0 r` turns the latter into the spherical mean.

## References

* E. H. Lieb, M. Loss, *Analysis*, 2nd ed., AMS, 2001, Chapter 6, for distributional
  derivatives.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §3.4, for integration in polar coordinates.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter TestFunction TopologicalSpace
open scoped ENNReal Distributions Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Polar integration of the two sides -/

variable [Nontrivial E]

/-- The test function `χ r / rⁿ` attached to a test function `χ` on `(0, ∞)`. -/
private theorem contDiff_div_pow {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Ioi 0)
    (n : ℕ) : ContDiff ℝ ∞ fun r ↦ χ r * (r ^ n)⁻¹ := by
  refine contDiff_iff_contDiffAt.2 fun r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventuallyEq_zero_of_tsupport_subset_Ioi hχs hr] with s hs
    simp [hs]
  · exact hχ.contDiffAt.mul ((contDiffAt_id.pow n).inv (pow_ne_zero n hr.ne'))

/-- Away from the origin, `r ^ (n - 1)` times the divergence profile `n k + r k'` of
`k r = χ r / rⁿ` is `χ'`, for `n ≥ 1`. -/
private theorem pow_mul_divergence_eq_deriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {n : ℕ}
    (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) :
    r ^ (n - 1) * (n * (χ r * (r ^ n)⁻¹) + r * deriv (fun s ↦ χ s * (s ^ n)⁻¹) r) =
      deriv χ r := by
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  have hk : HasDerivAt (fun s ↦ χ s * (s ^ n)⁻¹)
      (deriv χ r * (r ^ n)⁻¹ + χ r * (-(n * r ^ (n - 1)) / (r ^ n) ^ 2)) r :=
    ((hχ.differentiable (by simp) r).hasDerivAt).mul ((hasDerivAt_pow n r).inv hrn)
  rw [hk.deriv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-- **Polar form of the divergence side.** For a test function `χ` on `(0, ∞)` and the radial
field `Φ x = (χ ‖x‖ / ‖x‖ⁿ) • x`, `∫ div Φ • V ‖x‖ = n ω_n ∫ χ' V` over `(0, ∞)`. -/
private theorem integral_divergenceCLM_radialTestField_smul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {hk hkc hks} (V : ℝ → ℝ) :
    ∫ x, divergenceCLM
        (radialTestField (fun r ↦ χ r * (r ^ finrank ℝ E)⁻¹) hk hkc hks : 𝓓(⊤, E)) x • V ‖x‖ =
      finrank ℝ E * volume.real (ball (0 : E) 1) * ∫ r in Ioi (0 : ℝ), deriv χ r * V r := by
  simp_rw [divergenceCLM_radialTestField, smul_eq_mul]
  rw [integral_fun_norm_addHaar volume
    (fun r ↦ (finrank ℝ E * (χ r * (r ^ finrank ℝ E)⁻¹) +
      r * deriv (fun s ↦ χ s * (s ^ finrank ℝ E)⁻¹) r) * V r), nsmul_eq_mul, smul_eq_mul,
    mul_assoc]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, pow_mul_divergence_eq_deriv hχ finrank_pos.ne' hr]

/-- **Polar form of the derivative side.** For a locally integrable `G`, a smooth `k` with
compact support in `(0, ∞)`, `∫ G x (k ‖x‖ • x)` is the integral over `r > 0` of `k r * r` times
the integral of the radial component of `G` over `sphere 0 r`. -/
private theorem integral_apply_radialTestField {G : E → E →L[ℝ] ℝ}
    (hG : LocallyIntegrable G volume) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) :
    ∫ x, G x (k ‖x‖ • x) =
      ∫ r in Ioi (0 : ℝ), k r * r *
        ∫ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] := by
  have hrad (x : E) : G x (k ‖x‖ • x) = (k ‖x‖ * ‖x‖) • G x (‖x‖⁻¹ • x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hx)]
  simp_rw [hrad]
  have hψ : HasCompactSupport fun x : E ↦ k ‖x‖ * ‖x‖ :=
    (hkc.comp_norm (E := E)).mul_right
  have hint : Integrable fun x : E ↦ (k ‖x‖ * ‖x‖) • G x (‖x‖⁻¹ • x) :=
    hG.apply_inv_norm_smul.integrable_smul_left_of_hasCompactSupport
      ((hk.continuous.comp continuous_norm).mul continuous_norm) hψ
  rw [integral_eq_integral_Ioi_setIntegral_sphere 0 hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
  rw [mem_sphere_zero_iff_norm.1 hy, smul_eq_mul]

/-- **Weak derivative of the profile of a radial function.** In a nontrivial finite-dimensional
real inner product space `E` of dimension `n`, if the radial function `x ↦ V ‖x‖` has weak
derivative `G` on `E`, then its profile `V` has weak derivative on `(0, ∞)` the spherical mean
`r ↦ ⨍ y in sphere 0 r, G y (‖y‖⁻¹ • y) ∂Hⁿ⁻¹` of the radial derivative. -/
theorem HasWeakFDerivOn.hasWeakLineDerivOn_Ioi_of_comp_norm {V : ℝ → ℝ} {G : E → E →L[ℝ] ℝ}
    (h : HasWeakFDerivOn volume ⊤ (fun x ↦ V ‖x‖) G) :
    HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ V
      (fun r ↦ ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1]) 1 := by
  have hG : LocallyIntegrable G volume :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn_deriv)
  have hw : LocallyIntegrable (fun x : E ↦ V ‖x‖) volume :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn)
  refine (hasWeakLineDerivOn_iff hw.locallyIntegrableOn_Ioi_of_comp_norm
    (locallyIntegrableOn_Ioi_setAverage_sphere 0 hG.apply_inv_norm_smul)).2
    fun χ hχ hχc hχs ↦ ?_
  have hn : finrank ℝ E ≠ 0 := finrank_pos.ne'
  have hc : (finrank ℝ E * volume.real (ball (0 : E) 1) : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hn) (Metric.measureReal_ball_pos volume 0 one_pos).ne'
  -- Test the weak derivative of `x ↦ V ‖x‖` against `Φ x = (χ ‖x‖ / ‖x‖ⁿ) • x`.
  have hks : tsupport (fun r ↦ χ r * (r ^ finrank ℝ E)⁻¹) ⊆ Ioi 0 :=
    tsupport_mul_subset_left.trans hχs
  have key := h.integral_divergenceCLM_smul_eq_neg_integral
    (radialTestField _ (contDiff_div_pow hχ hχs _) hχc.mul_right hks)
  simp_rw [coe_radialTestField] at key
  rw [integral_divergenceCLM_radialTestField_smul hχ,
    integral_apply_radialTestField hG (contDiff_div_pow hχ hχs _) hχc.mul_right] at key
  -- Both sides of the claim vanish off `(0, ∞)`, where `χ` vanishes near every point.
  have hχ0 (r : ℝ) (hr : r ∉ Ioi 0) : χ =ᶠ[𝓝 r] 0 :=
    eventuallyEq_zero_of_tsupport_subset_Ioi hχs (not_lt.1 hr)
  simp_rw [lineDeriv_one, smul_eq_mul]
  have hL : ∫ r, deriv χ r * V r = ∫ r in Ioi 0, deriv χ r * V r :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
      rw [(hχ0 r hr).deriv_eq]; simp).symm
  have hR : ∫ r, χ r * ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] =
      ∫ r in Ioi 0, χ r * ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
      rw [(hχ0 r hr).eq_of_nhds]; simp).symm
  rw [hL, hR]
  -- On `(0, ∞)` the spherical mean is the sphere integral divided by `n ω_n rⁿ⁻¹`.
  have hrhs : ∫ r in Ioi (0 : ℝ), χ r *
        ⨍ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] =
      (finrank ℝ E * volume.real (ball (0 : E) 1))⁻¹ * ∫ r in Ioi (0 : ℝ),
        χ r * (r ^ finrank ℝ E)⁻¹ * r *
          ∫ y in sphere (0 : E) r, G y (‖y‖⁻¹ • y) ∂μHE[finrank ℝ E - 1] := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [setAverage_sphere_eq 0 _ hr, smul_eq_mul]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    rw [hm, Nat.add_sub_cancel]
    field_simp
    ring
  rw [hrhs, ← mul_neg, ← key, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-! ### Radial functions with a weakly differentiable profile -/

omit [Nontrivial E] in
/-- **Weak gradient of a radial primitive, continuous case.** For continuous `g`, the radial
function `x ↦ c + ∫ s in a..‖x‖, g s` is classically differentiable off the origin, with gradient
`x ↦ g ‖x‖ ‖x‖⁻¹ x`, which is therefore its weak gradient on `E \ {0}`. -/
private theorem hasWeakFDerivOn_const_add_intervalIntegral_comp_norm_of_continuous (a c : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    HasWeakFDerivOn volume ⟨{0}ᶜ, isOpen_compl_singleton⟩
      (fun x : E ↦ c + ∫ s in a..‖x‖, g s) (fun x ↦ innerSL ℝ (g ‖x‖ • ‖x‖⁻¹ • x)) := by
  have hd (r : ℝ) : HasDerivAt (fun r ↦ c + ∫ s in a..r, g s) (g r) r :=
    (hg.integral_hasStrictDerivAt a r).hasDerivAt.const_add c
  refine hasWeakFDerivOn_of_hasFDerivAt_off_countable countable_empty
    ((continuous_iff_continuousAt.2 fun r ↦ (hd r).continuousAt).comp
      continuous_norm).continuousOn ?_ fun x hx ↦ ?_
  · refine ContinuousOn.locallyIntegrableOn ?_ isOpen_compl_singleton.measurableSet
    exact (innerSL ℝ).continuous.comp_continuousOn ((hg.comp continuous_norm).continuousOn.smul
      ((continuous_norm.continuousOn.inv₀ fun x hx ↦ norm_ne_zero_iff.2 hx).smul continuousOn_id))
  · have := (hd ‖x‖).comp_hasFDerivAt x (hasFDerivAt_norm_of_ne hx.1)
    rwa [map_smul, map_smul]

/-- On the annulus `a < ‖x‖ < b`, the radial field `x ↦ g ‖x‖ ‖x‖⁻¹ x` is integrable in every
direction when `g` is measurable and integrable on `(a, b)`: it is `g ‖x‖` times a factor bounded
by `‖v‖`, and `g ∘ ‖·‖` is integrable on the annulus by polar integration. -/
private theorem integrableOn_innerSL_smul_comp_norm {a b : ℝ} {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : IntegrableOn g (Ioo a b)) (v : E) :
    IntegrableOn (fun x ↦ innerSL ℝ (g ‖x‖ • ‖x‖⁻¹ • x) v) ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b) := by
  have hgA : IntegrableOn (fun x : E ↦ g ‖x‖) ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b) :=
    ⟨(hgm.comp measurable_norm).aestronglyMeasurable,
      (setLIntegral_preimage_norm_Ioo_le hgm.eNorm).trans_lt (ENNReal.mul_lt_top
        (by simp [ENNReal.mul_lt_top, measure_ball_lt_top]) hg.2)⟩
  refine (hgA.mul_bdd (c := ‖v‖) (g := fun x : E ↦ inner ℝ (‖x‖⁻¹ • x) v) (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)).congr (ae_of_all _ fun x ↦ ?_)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_inv_norm_smul_le_one x))
  · simp [innerSL_apply_apply, real_inner_smul_left]

/-- **Weak gradient of a radial primitive on an annulus.** For `0 ≤ a ≤ b` and `g` measurable and
integrable on `(a, b)`, the function `x ↦ c + ∫ s in a..‖x‖, g s` has weak gradient
`x ↦ g ‖x‖ ‖x‖⁻¹ x` on the annulus `a < ‖x‖ < b`. It is the `L¹` limit of the same construction
for continuous approximations of `g`. -/
private theorem hasWeakFDerivOn_const_add_intervalIntegral_comp_norm {a b : ℝ} (c : ℝ)
    {g : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hgm : Measurable g) (hg : IntegrableOn g (Ioo a b)) :
    HasWeakFDerivOn volume ⟨(fun x : E ↦ ‖x‖) ⁻¹' Ioo a b, isOpen_Ioo.preimage continuous_norm⟩
      (fun x ↦ c + ∫ s in a..‖x‖, g s) (fun x ↦ innerSL ℝ (g ‖x‖ • ‖x‖⁻¹ • x)) := by
  set A : Opens E := ⟨(fun x : E ↦ ‖x‖) ⁻¹' Ioo a b, isOpen_Ioo.preimage continuous_norm⟩
  have hAfin : volume (A : Set E) ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono (fun x hx ↦ mem_ball_zero_iff.2 (show ‖x‖ ∈ Ioo a b from hx).2 :
      (A : Set E) ⊆ ball 0 b)).trans_lt measure_ball_lt_top).ne
  have hC : (finrank ℝ E * volume (ball (0 : E) 1) * ENNReal.ofReal (b ^ (finrank ℝ E - 1)) :
      ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by simp [ENNReal.mul_eq_top, measure_ball_lt_top.ne]
  -- Approximate `f = 1_(a, b) g` in `L¹(ℝ)` by continuous functions `g' k`.
  set f := (Ioo a b).indicator g
  choose g' _ hg'le hg'c _ using fun k : ℕ ↦
    ((integrable_indicator_iff measurableSet_Ioo).2 hg).exists_hasCompactSupport_lintegral_sub_le
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (u := fun k x ↦ c + ∫ s in a..‖x‖, g' k s) (U := fun k x ↦ innerSL ℝ (g' k ‖x‖ • ‖x‖⁻¹ • x))
    ?_ (fun v ↦ ?_) (fun k ↦ ?_) ?_ ?_
  · -- The primitive of `g` is continuous on `[a, b]`, so the limit is continuous on the annulus.
    have hcont : ContinuousOn (fun r ↦ ∫ s in a..r, g s) (uIcc a b) :=
      intervalIntegral.continuousOn_primitive_interval (by
        rwa [uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioo])
    exact (continuousOn_const.add (hcont.comp continuous_norm.continuousOn
      fun x hx ↦ Icc_subset_uIcc (Ioo_subset_Icc_self hx))).locallyIntegrableOn
        A.isOpen.measurableSet
  · exact (integrableOn_innerSL_smul_comp_norm hgm hg v).locallyIntegrableOn
  · exact (hasWeakFDerivOn_const_add_intervalIntegral_comp_norm_of_continuous a c (hg'c k)).mono
      fun x (hx : ‖x‖ ∈ Ioo a b) ↦ norm_ne_zero_iff.1 (ha.trans_lt hx.1).ne'
  · -- On the annulus the primitives differ by at most `‖f - g' k‖_{L¹} ≤ k⁻¹`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hAfin))
      (fun _ ↦ bot_le) fun k ↦ (setLIntegral_mono' A.isOpen.measurableSet fun x hx ↦ ?_).trans
        (setLIntegral_const _ _).le
    have hx : ‖x‖ ∈ Ioo a b := hx
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub ((hg'c k).intervalIntegrable _ _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
        (hg.mono_set fun s hs ↦ ⟨hs.1, hs.2.trans_lt hx.2⟩)),
      intervalIntegral.integral_of_le hx.1.le]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((le_of_eq ?_).trans
      ((setLIntegral_le_lintegral (Ioc a ‖x‖) _).trans (hg'le k)))
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [indicator_of_mem (show s ∈ Ioo a b from ⟨hs.1, hs.2.trans_lt hx.2⟩), eNorm_sub_rev]
  · -- On the annulus the gradients differ by at most `|f - g' k| ∘ ‖·‖`; integrate in polar
    -- coordinates.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC))
      (fun _ ↦ bot_le) fun k ↦ (setLIntegral_mono' A.isOpen.measurableSet fun x hx ↦ ?_).trans
        ((setLIntegral_preimage_norm_Ioo_le (f := fun r ↦ ‖f r - g' k r‖ₑ)
          ((hgm.indicator measurableSet_Ioo).sub (hg'c k).measurable).eNorm).trans
          (mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans (hg'le k))))
    rw [← map_sub, ← sub_smul, show f ‖x‖ = g ‖x‖ from indicator_of_mem (s := Ioo a b) hx g,
      ← ofReal_norm, ← ofReal_norm, innerSL_apply_norm, norm_smul, norm_sub_rev]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (norm_nonneg _) (norm_inv_norm_smul_le_one x))

/-- **The weak gradient of a radial function with a weakly differentiable profile.** In a
nontrivial finite-dimensional real inner product space `E`, if `V` has weak derivative `V'` on
`(0, ∞)`, then the radial function `x ↦ V ‖x‖` has weak gradient `x ↦ V' ‖x‖ ‖x‖⁻¹ x` on
`E \ {0}`. This is the converse of `TauCeti.HasWeakFDerivOn.hasWeakLineDerivOn_Ioi_of_comp_norm`:
the weak gradient of a radial function is radial, and its radial component is the weak
derivative of the profile. -/
theorem HasWeakLineDerivOn.hasWeakFDerivOn_comp_norm {V V' : ℝ → ℝ}
    (h : HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ V V' 1) :
    HasWeakFDerivOn volume ⟨{0}ᶜ, isOpen_compl_singleton⟩ (fun x : E ↦ V ‖x‖)
      (fun x ↦ innerSL ℝ (V' ‖x‖ • ‖x‖⁻¹ • x)) := by
  -- Almost-everywhere statements about radii lift to `E` through the norm.
  have hlift {S : Set ℝ} (hS : MeasurableSet S) {P : ℝ → Prop}
      (hP : ∀ᵐ r ∂volume.restrict S, P r) :
      ∀ᵐ x ∂(volume : Measure E).restrict ((fun x : E ↦ ‖x‖) ⁻¹' S), P ‖x‖ :=
    (ae_restrict_iff' (measurable_norm hS)).2
      (quasiMeasurePreserving_norm.ae ((ae_restrict_iff' hS).1 hP))
  -- Replace `V'` by a Borel measurable representative `W`.
  have hm := h.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hW : HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ V (hm.mk V') 1 :=
    h.congr_ae_deriv hm.ae_eq_mk
  have hcompl : (fun x : E ↦ ‖x‖) ⁻¹' Ioi 0 = {0}ᶜ := by
    ext x
    simp [norm_pos_iff]
  refine (hasWeakFDerivOn_iff_locally.2 fun x₀ hx₀ ↦ ?_).congr_ae_deriv ?_
    (U := fun x ↦ innerSL ℝ (hm.mk V' ‖x‖ • ‖x‖⁻¹ • x))
  · -- Near `x₀`, on the annulus `‖x₀‖ / 2 < ‖x‖ < 2 ‖x₀‖`, `V` is a constant plus a primitive.
    have hr₀ : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
    have ha : 0 < ‖x₀‖ / 2 := half_pos hr₀
    have hIcc : Icc (‖x₀‖ / 2) (2 * ‖x₀‖) ⊆ Ioi 0 := fun r hr ↦ ha.trans_le hr.1
    have hint : IntegrableOn (hm.mk V') (Ioo (‖x₀‖ / 2) (2 * ‖x₀‖)) :=
      (hW.locallyIntegrableOn_deriv.integrableOn_compact_subset hIcc isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    obtain ⟨c, hc⟩ := (hW.mono (Ω' := ⟨Ioo (‖x₀‖ / 2) (2 * ‖x₀‖), isOpen_Ioo⟩)
      (Ioo_subset_Icc_self.trans hIcc)).exists_ae_eq_add_intervalIntegral_left hint
    refine ⟨⟨(fun x : E ↦ ‖x‖) ⁻¹' Ioo (‖x₀‖ / 2) (2 * ‖x₀‖),
      isOpen_Ioo.preimage continuous_norm⟩, ⟨half_lt_self hr₀, by linarith⟩, ?_⟩
    exact (hasWeakFDerivOn_const_add_intervalIntegral_comp_norm c ha.le (by linarith)
      hm.stronglyMeasurable_mk.measurable hint).congr_ae
      ((hlift measurableSet_Ioo hc).mono fun x hx ↦ hx.symm)
  · have := hlift measurableSet_Ioi hm.ae_eq_mk
    rw [hcompl] at this
    exact this.mono fun x hx ↦ by simp only [hx]

end TauCeti
