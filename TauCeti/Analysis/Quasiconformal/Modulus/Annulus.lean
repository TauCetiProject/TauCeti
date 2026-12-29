/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Quasiconformal.Modulus.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Circle.LIntegral
import TauCeti.MeasureTheory.Integral.CurveIntegral.Trace
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# The modulus of an annulus

For `0 < r < R`, the paths joining the two boundary circles of the round annulus `r < |z - c| < R`
through the annulus form a family of modulus `2π / log (R / r)`. This is the second model
computation of a modulus, after the rectangle: a ring domain neither of whose complementary
components is a single point is conformally equivalent to a round annulus, and its modulus is then
read off from this computation.

The upper bound holds for every family of paths each of which is continuous on `[0, 1]` and meets
there both the disc `|z - c| ≤ r` and the complement of the disc `|z - c| < R`. The extremal density
is `1 / (|z - c| log (R / r))` on the annulus: the distance to `c` runs through `[r, R]` along such
a path, so `∫_γ ρ ds ≥ ∫_r^R dt / (t log (R / r)) = 1`, while `∫ ρ² dA = 2π / log (R / r)`.
Conversely, an admissible density `ρ` has `∫ ρ ds ≥ 1` along every radial segment, so by the
Cauchy–Schwarz inequality `∫_r^R ρ(c + t e^{iθ})² t dt ≥ 1 / log (R / r)`; integrating over the
angle `θ` gives `∫ ρ² dA ≥ 2π / log (R / r)`.

As `r → 0` the upper bound tends to `0`. Hence the nonconstant paths through a given point form a
family of modulus `0`: a single point is invisible to the modulus.

## Main statements

* `TauCeti.pathModulus_le_two_pi_div_log`: the upper bound `2π / log (R / r)` for a family of paths,
  each continuous on `[0, 1]` and meeting both `|z - c| ≤ r` and `R ≤ |z - c|` there.
* `TauCeti.pathModulus_joiningPaths_sphere_sphere`: the modulus of the annulus `r < |z - c| < R`.
* `TauCeti.pathModulus_joiningPaths_annulus`: the same for the annulus `r < |z| < R` about `0`.
* `TauCeti.pathModulus_setOf_mem_image_nontrivial`: the nonconstant paths through a given point have
  modulus `0`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Section D, Example 2.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Chapter I.
-/

open Set Filter MeasureTheory Metric Topology
open scoped ENNReal Real

public section

namespace TauCeti

variable {r R : ℝ}

/-! ### The upper bound -/

/-- The radial profile `t ↦ 1 / (t log (R / r))` on `[r, R]` of the extremal density of the annulus
`r < |z - c| < R`, extended by `0`. -/
private noncomputable def annulusProfile (r R : ℝ) : ℝ → ℝ≥0∞ :=
  (Icc r R).indicator fun t => ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (Real.log (R / r)))⁻¹

private lemma measurable_annulusProfile (r R : ℝ) : Measurable (annulusProfile r R) :=
  (measurable_inv.ennreal_ofReal.mul_const _).indicator measurableSet_Icc

private lemma ofReal_log_div_ne_zero (hr : 0 < r) (hrR : r < R) :
    ENNReal.ofReal (Real.log (R / r)) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (Real.log_div_pos hr hrR)).ne'

/-- The integral of `dt / t` over `[r, R]` is `log (R / r)`. -/
private lemma setLIntegral_Icc_ofReal_inv_eq_log_div (hr : 0 < r) (hrR : r < R) :
    ∫⁻ t in Icc r R, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log (R / r)) := by
  rw [setLIntegral_Icc_ofReal_inv hr hrR.le, Real.log_div (hr.trans hrR).ne' hr.ne']

/-- The profile of the extremal density has integral `1` over `[r, R]`. -/
private lemma setLIntegral_annulusProfile (hr : 0 < r) (hrR : r < R) :
    ∫⁻ t in Icc r R, annulusProfile r R t = 1 := by
  rw [annulusProfile, setLIntegral_indicator measurableSet_Icc, inter_self,
    lintegral_mul_const _ measurable_inv.ennreal_ofReal,
    setLIntegral_Icc_ofReal_inv_eq_log_div hr hrR,
    ENNReal.mul_inv_cancel (ofReal_log_div_ne_zero hr hrR) ENNReal.ofReal_ne_top]

/-- The extremal density of the annulus has energy `2π / log (R / r)`. -/
private lemma lintegral_annulusProfile_norm_sub_sq (c : ℂ) (hr : 0 < r) (hrR : r < R) :
    ∫⁻ z : ℂ, annulusProfile r R ‖z - c‖ ^ 2 = ENNReal.ofReal (2 * π / Real.log (R / r)) := by
  have hL : 0 < Real.log (R / r) := Real.log_div_pos hr hrR
  set L := ENNReal.ofReal (Real.log (R / r))
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal t * annulusProfile r R t ^ 2 =
        (Icc r R).indicator (fun t => ENNReal.ofReal t⁻¹ * L⁻¹ ^ 2) t := by
    by_cases htI : t ∈ Icc r R
    · have hinv : ENNReal.ofReal t * ENNReal.ofReal t⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (le_of_lt ht), mul_inv_cancel₀ (ne_of_gt ht), ENNReal.ofReal_one]
      simp only [annulusProfile, indicator_of_mem htI]
      calc ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ * L⁻¹) ^ 2
          = (ENNReal.ofReal t * ENNReal.ofReal t⁻¹) * (ENNReal.ofReal t⁻¹ * L⁻¹ ^ 2) := by ring
        _ = ENNReal.ofReal t⁻¹ * L⁻¹ ^ 2 := by rw [hinv, one_mul]
    · simp [annulusProfile, indicator_of_notMem htI]
  have hradial : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * annulusProfile r R t ^ 2 =
      L * L⁻¹ ^ 2 := by
    have hsub : Icc r R ⊆ Ioi 0 := fun t ht => hr.trans_le ht.1
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * annulusProfile r R t ^ 2
        = ∫⁻ t in Icc r R, ENNReal.ofReal t⁻¹ * L⁻¹ ^ 2 := by
          rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
            setLIntegral_indicator measurableSet_Icc, inter_eq_left.2 hsub]
      _ = L * L⁻¹ ^ 2 := by
          rw [lintegral_mul_const _ measurable_inv.ennreal_ofReal,
            setLIntegral_Icc_ofReal_inv_eq_log_div hr hrR]
  have hconst : (Module.finrank ℝ ℂ : ℝ≥0∞) * volume (ball (0 : ℂ) 1) = ENNReal.ofReal (2 * π) := by
    simp [ENNReal.ofReal_mul, ← ENNReal.ofReal_coe_nnreal]
  calc ∫⁻ z : ℂ, annulusProfile r R ‖z - c‖ ^ 2
      = ∫⁻ z : ℂ, annulusProfile r R ‖z‖ ^ 2 :=
        lintegral_sub_right_eq_self (fun z : ℂ => annulusProfile r R ‖z‖ ^ 2) c
    _ = ENNReal.ofReal (2 * π) * (L * L⁻¹ ^ 2) := by
        rw [lintegral_fun_norm_addHaar ((measurable_annulusProfile r R).pow_const 2), hconst]
        simp only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one, hradial]
    _ = ENNReal.ofReal (2 * π / Real.log (R / r)) := by
        rw [ENNReal.ofReal_div_of_pos hL, sq, ← mul_assoc L,
          ENNReal.mul_inv_cancel (ofReal_log_div_ne_zero hr hrR) ENNReal.ofReal_ne_top, one_mul,
          ← div_eq_mul_inv]

/-- If every path of `Γ` is continuous and meets both the disc `|z - c| ≤ r` and the set
`R ≤ |z - c|`, where `0 < r < R`, then `M(Γ) ≤ 2π / log (R / r)`. -/
theorem pathModulus_le_two_pi_div_log {Γ : Set (ℝ → ℂ)} (c : ℂ) (hr : 0 < r) (hrR : r < R)
    (hcont : ∀ γ ∈ Γ, ContinuousOn γ (Icc 0 1)) (hin : ∀ γ ∈ Γ, ∃ t ∈ Icc (0 : ℝ) 1, ‖γ t - c‖ ≤ r)
    (hout : ∀ γ ∈ Γ, ∃ t ∈ Icc (0 : ℝ) 1, R ≤ ‖γ t - c‖) :
    pathModulus Γ ≤ ENNReal.ofReal (2 * π / Real.log (R / r)) := by
  have hu : LipschitzWith 1 fun z : ℂ => ‖z - c‖ := by
    simpa only [dist_eq_norm] using LipschitzWith.dist_left c
  rw [← lintegral_annulusProfile_norm_sub_sq c hr hrR]
  refine pathModulus_le ((measurable_annulusProfile r R).comp hu.continuous.measurable)
    fun γ hγ => ?_
  obtain ⟨s, hs, hsr⟩ := hin γ hγ
  obtain ⟨t, ht, htR⟩ := hout γ hγ
  calc (1 : ℝ≥0∞) = ∫⁻ x in Icc r R, annulusProfile r R x :=
        (setLIntegral_annulusProfile hr hrR).symm
    _ ≤ ∫⁻ x in uIcc ‖γ s - c‖ ‖γ t - c‖, annulusProfile r R x :=
        lintegral_mono_set ((Icc_subset_Icc hsr htR).trans Icc_subset_uIcc)
    _ ≤ lineIntegral γ fun z => annulusProfile r R ‖z - c‖ :=
        setLIntegral_uIcc_le_lineIntegral_comp hu (measurable_annulusProfile r R) (hcont γ hγ) hs ht

/-! ### The lower bound -/

/-- The radial segment at angle `θ` joins the boundary circles of the annulus through it. -/
private lemma lineMap_circleMap_mem_joiningPaths (c : ℂ) (hr : 0 < r) (hrR : r < R) (θ : ℝ) :
    (AffineMap.lineMap (circleMap c r θ) (circleMap c R θ) : ℝ → ℂ) ∈
      joiningPaths {z | r < ‖z - c‖ ∧ ‖z - c‖ < R} (sphere c r) (sphere c R) := by
  refine mem_joiningPaths.2 ⟨(AffineMap.lineMap_continuous (R := ℝ)).continuousOn, ?_, ?_,
    fun t ht => ?_⟩
  · simpa using circleMap_mem_sphere c hr.le θ
  · simpa using circleMap_mem_sphere c (hr.trans hrR).le θ
  · have hpt : AffineMap.lineMap (circleMap c r θ) (circleMap c R θ) t - c =
        circleMap 0 (r + t * (R - r)) θ := by
      simp only [AffineMap.lineMap_apply, circleMap, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
      push_cast
      ring
    have h0 : 0 < t * (R - r) := mul_pos ht.1 (sub_pos.2 hrR)
    have h1 : t * (R - r) < R - r := mul_lt_of_lt_one_left (sub_pos.2 hrR) ht.2
    rw [mem_ofPred_eq, hpt, norm_circleMap_zero, abs_of_pos (by linarith)]
    constructor <;> linarith

/-- The line integral along the radial segment at angle `θ`, in the parameter `x = |z - c|`. -/
private lemma lineIntegral_lineMap_circleMap (c : ℂ) (hrR : r < R) (θ : ℝ) (ρ : ℂ → ℝ≥0∞) :
    lineIntegral (AffineMap.lineMap (circleMap c r θ) (circleMap c R θ) : ℝ → ℂ) ρ =
      ∫⁻ x in Icc r R, ρ (circleMap c x θ) := by
  have hpt (s : ℝ) :
      circleMap c r θ + s • Complex.exp (θ * Complex.I) = circleMap c (r + s) θ := by
    simp only [circleMap, Complex.real_smul]
    push_cast
    ring
  have hR : circleMap c R θ = circleMap c r θ + (R - r) • Complex.exp (θ * Complex.I) := by
    rw [hpt, add_sub_cancel]
  rw [hR, lineIntegral_lineMap_add_smul (Complex.norm_exp_ofReal_mul_I θ) _ (sub_nonneg.2 hrR.le)]
  simp_rw [hpt]
  have h := (measurePreserving_add_left volume r).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft r) (fun x => ρ (circleMap c x θ)) (Icc r R)
  rwa [preimage_const_add_Icc, sub_self] at h

/-- Cauchy–Schwarz along a radial segment: if `∫ ρ ds ≥ 1` along it, then
`∫_r^R ρ(c + t e^{iθ})² t dt ≥ 1 / log (R / r)`. -/
private lemma inv_log_le_lintegral_circleMap (c : ℂ) (hr : 0 < r) (hrR : r < R) {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable ρ) (θ : ℝ)
    (h : 1 ≤ lineIntegral (AffineMap.lineMap (circleMap c r θ) (circleMap c R θ) : ℝ → ℂ) ρ) :
    (ENNReal.ofReal (Real.log (R / r)))⁻¹ ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * ρ (circleMap c t θ) ^ 2 := by
  have hm : Measurable fun t : ℝ => ENNReal.ofReal t * ρ (circleMap c t θ) ^ 2 :=
    ENNReal.measurable_ofReal.mul ((hρ.comp (by unfold circleMap; fun_prop)).pow_const 2)
  rw [lineIntegral_lineMap_circleMap c hrR] at h
  rw [ENNReal.inv_le_iff_le_mul (fun _ => ofReal_log_div_ne_zero hr hrR)
    (fun h => absurd h ENNReal.ofReal_ne_top)]
  calc (1 : ℝ≥0∞) ≤ (∫⁻ x in Icc r R, ρ (circleMap c x θ)) ^ 2 := one_le_pow₀ h
    _ ≤ (∫⁻ t in Icc r R, ENNReal.ofReal t⁻¹) *
          ∫⁻ t in Icc r R, ENNReal.ofReal t * ρ (circleMap c t θ) ^ 2 := by
        refine sq_lintegral_le measurable_inv.ennreal_ofReal.aemeasurable hm.aemeasurable
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
        have ht0 : 0 < t := hr.trans_le ht.1
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), inv_mul_cancel₀ ht0.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
        rw [setLIntegral_Icc_ofReal_inv_eq_log_div hr hrR]
        gcongr
        exact fun t ht => hr.trans_le ht.1

/-! ### The annulus -/

/-- **The modulus of an annulus** with center `c`: for `0 < r < R`, the paths joining the circles
`|z - c| = r` and `|z - c| = R` through the annulus `r < |z - c| < R` form a family of modulus
`2π / log (R / r)`. -/
theorem pathModulus_joiningPaths_sphere_sphere (c : ℂ) (hr : 0 < r) (hrR : r < R) :
    pathModulus (joiningPaths {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R} (sphere c r) (sphere c R)) =
      ENNReal.ofReal (2 * π / Real.log (R / r)) := by
  refine le_antisymm ?_ (le_pathModulus_iff.2 fun ρ hρ hadm => ?_)
  · exact pathModulus_le_two_pi_div_log c hr hrR (fun γ hγ => (mem_joiningPaths.1 hγ).1)
      (fun γ hγ => ⟨0, left_mem_Icc.2 zero_le_one,
        (mem_sphere_iff_norm.1 (mem_joiningPaths.1 hγ).2.1).le⟩)
      fun γ hγ => ⟨1, right_mem_Icc.2 zero_le_one,
        (mem_sphere_iff_norm.1 (mem_joiningPaths.1 hγ).2.2.1).ge⟩
  · calc ENNReal.ofReal (2 * π / Real.log (R / r))
        = ∫⁻ _ in Ioc 0 (0 + 2 * π), (ENNReal.ofReal (Real.log (R / r)))⁻¹ := by
          rw [setLIntegral_const, Real.volume_Ioc, zero_add, sub_zero, mul_comm (_⁻¹),
            ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.log_div_pos hr hrR)]
      _ ≤ ∫⁻ θ in Ioc 0 (0 + 2 * π), ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal t * ρ (circleMap c t θ) ^ 2 :=
          lintegral_mono fun θ => inv_log_le_lintegral_circleMap c hr hrR hρ θ
            (hadm _ (lineMap_circleMap_mem_joiningPaths c hr hrR θ))
      _ = ∫⁻ z, ρ z ^ 2 :=
          lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral (hρ.pow_const 2) c 0

/-- **The modulus of an annulus**: for `0 < r < R`, the paths joining the circles `|z| = r` and
`|z| = R` through the annulus `r < |z| < R` form a family of modulus `2π / log (R / r)`. -/
theorem pathModulus_joiningPaths_annulus (hr : 0 < r) (hrR : r < R) :
    pathModulus (joiningPaths {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} (sphere 0 r) (sphere 0 R)) =
      ENNReal.ofReal (2 * π / Real.log (R / r)) := by
  simpa only [sub_zero] using pathModulus_joiningPaths_sphere_sphere 0 hr hrR

/-! ### Paths through a point -/

/-- The nonconstant continuous paths through a given point form a family of modulus `0`. -/
theorem pathModulus_setOf_mem_image_nontrivial (c : ℂ) :
    pathModulus {γ | ContinuousOn γ (Icc 0 1) ∧ c ∈ γ '' Icc 0 1 ∧ (γ '' Icc 0 1).Nontrivial} =
      0 := by
  -- Such a path leaves the disc of radius `1 / (n + 1)` about `c` for some `n`.
  refine measure_mono_null (t := ⋃ n : ℕ, {γ | ContinuousOn γ (Icc 0 1) ∧ c ∈ γ '' Icc 0 1 ∧
    ∃ t ∈ Icc (0 : ℝ) 1, 1 / ((n : ℝ) + 1) ≤ ‖γ t - c‖}) ?_ (measure_iUnion_null fun n => ?_)
  · rintro γ ⟨hγ, hc, hnt⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, htc⟩ := hnt.exists_ne c
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 htc))
    exact mem_iUnion.2 ⟨n, hγ, hc, t, ht, hn.le⟩
  · -- The paths through `c` that leave a fixed disc have modulus at most `2π / log (R / r)` for
    -- every `r < R`, which tends to `0` as `r → 0`.
    set R : ℝ := 1 / ((n : ℝ) + 1)
    have hR : 0 < R := Nat.one_div_pos_of_nat
    have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * π / Real.log (R / r))) (𝓝[>] 0)
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Tendsto.const_div_atTop (Real.tendsto_log_atTop.comp ?_) _)
      exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hR).congr fun r => (div_eq_mul_inv R r).symm
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    refine pathModulus_le_two_pi_div_log c hr.1 hr.2 (fun γ hγ => hγ.1) (fun γ hγ => ?_)
      fun γ hγ => hγ.2.2
    obtain ⟨t, ht, htc⟩ := hγ.2.1
    exact ⟨t, ht, by simpa [htc] using hr.1.le⟩

end TauCeti
