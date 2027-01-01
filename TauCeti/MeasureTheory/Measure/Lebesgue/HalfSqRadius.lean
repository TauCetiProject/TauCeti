/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSinCombination
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Pushing Lebesgue measure forward by half the squared radius

The map `(q, p) ↦ (q² + p²) / 2` sends planar Lebesgue measure to `2π` times Lebesgue measure on
the half-line `[0, ∞)` (`TauCeti.map_volume_half_sq_add_sq`): in polar coordinates `(r, θ)` the
area element is `r dr dθ = ds dθ` for `s = r² / 2`, and the angle ranges over an interval of
length `2π`. Read on `ℂ`, half the squared modulus does the same
(`TauCeti.map_volume_complex_half_sq_norm`). Taking products, the map
`(q, p) ↦ ((q_i² + p_i²) / 2)_i` on `ℝ^ι × ℝ^ι` sends Lebesgue measure to `(2π)^|ι|` times
Lebesgue measure on the closed positive orthant (`TauCeti.map_volume_pi_half_sq_add_sq`), and so
does the same map on `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`
(`TauCeti.map_volume_euclideanSpace_half_sq_add_sq`).

Read on `ℂ^ι` with `z_i = q_i + i p_i`, these maps are the moment maps `|z_i|² / 2` of the reversed
rotation actions `z_i ↦ exp(-i θ_i) z_i` of the circle and of the torus, and the statements
compute their Duistermaat–Heckman measures.

Pushing forward instead by the total squared radius `ω ↦ ∑ ‖ω i‖²` of `ℂ^ι`, `k = card ι ≥ 1`,
gives the measure on `(0, ∞)` with density `π ^ k r ^ (k - 1) / (k - 1)!`
(`TauCeti.measurePreserving_sum_norm_sq`), read off from the volume `a ^ k π ^ k / k!` of the
ball `∑ ‖ω i‖² < a` (`TauCeti.volume_sum_norm_sq_lt`). The density cancels the negative power
`(∑ ‖ω i‖²) ^ -(k - 1)`, whose integral over the ball `∑ ‖ω i‖² ≤ a` is therefore
`π ^ k / (k - 1)! * a` (`TauCeti.setLIntegral_inv_sum_norm_sq_pow`).

## Provenance

`TauCeti.volume_sum_norm_sq_lt` and `TauCeti.measurePreserving_sum_norm_sq` are adapted from
`New.volume_map_normSq_Iio` and `New.measurePreserving_normSq_sphereDensity` in
`src/Lib/DiscreteSeries/Haar/TotalMass.lean` of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). `TauCeti.setLIntegral_inv_sum_norm_sq_pow` is adapted
from `New.Floors.setLIntegral_inv_pow_sphereDensity_le` in
`src/New/Spanning/Frames/RealPlaceGauge.lean` of leanprover-community/riemann-hypothesis at commit
bc0e48a9c6 (Apache 2.0, descended from grh-lean).

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal Real

/-- **Half the squared radius pushes planar Lebesgue measure to `2π` times Lebesgue measure on
`[0, ∞)`.** -/
theorem map_volume_half_sq_add_sq :
    (volume : Measure (ℝ × ℝ)).map (fun x ↦ (x.1 ^ 2 + x.2 ^ 2) / 2) =
      ENNReal.ofReal (2 * π) • volume.restrict (Ici 0) := by
  have hq : Measurable fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2 := by fun_prop
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  ext A hA
  rw [Measure.map_apply hq hA, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    ← lintegral_indicator_one (hq hA), ← lintegral_comp_polarCoord_symm]
  -- In polar coordinates the integrand only depends on the radius `r`, through `r² / 2`.
  have hpolar : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ((fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2) ⁻¹' A).indicator 1 (polarCoord.symm p) =
        ENNReal.ofReal p.1 * A.indicator 1 (p.1 ^ 2 / 2) := fun p _ ↦ by
    have h := Real.mul_cos_sq_add_mul_sin_sq p.1 p.2
    rw [polarCoord_symm_apply, smul_eq_mul]
    congr 1
    by_cases hA' : p.1 ^ 2 / 2 ∈ A
    · rw [indicator_of_mem hA', indicator_of_mem (by simpa only [mem_preimage, h] using hA'),
        Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem hA', indicator_of_notMem (by simpa only [mem_preimage, h] using hA')]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  -- Integrate out the angle, then substitute `s = r² / 2` in the radial integral.
  have hrad := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := fun r : ℝ ↦ r ^ 2 / 2) (f' := fun r ↦ r)
    (fun r _ ↦ by simpa using ((hasDerivAt_pow 2 r).div_const 2).hasDerivWithinAt)
    (fun r hr r' hr' h ↦ by
      simp only at h
      nlinarith [mem_Ioi.1 hr, mem_Ioi.1 hr'])
    (A.indicator 1)
  have himage : (fun r : ℝ ↦ r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
    ext s
    refine ⟨?_, fun hs ↦ ⟨√(2 * s), Real.sqrt_pos.2 (by simpa using hs), ?_⟩⟩
    · rintro ⟨r, hr, rfl⟩
      exact div_pos (pow_pos hr 2) two_pos
    · dsimp only
      rw [Real.sq_sqrt (by linarith [mem_Ioi.1 hs])]
      ring
  rw [himage, setLIntegral_congr_fun measurableSet_Ioi
    (f := fun r ↦ ENNReal.ofReal |r| * A.indicator 1 (r ^ 2 / 2))
    (g := fun r ↦ ENNReal.ofReal r * A.indicator 1 (r ^ 2 / 2))
    (fun r hr ↦ by simp only [abs_of_pos (mem_Ioi.1 hr)])] at hrad
  have hm : Measurable fun r : ℝ ↦ ENNReal.ofReal r * A.indicator 1 (r ^ 2 / 2) :=
    ENNReal.measurable_ofReal.mul ((measurable_one.indicator hA).comp (by fun_prop))
  rw [lintegral_prod (fun z : ℝ × ℝ ↦ ENNReal.ofReal z.1 * A.indicator 1 (z.1 ^ 2 / 2))
    (hm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ hm, ← hrad, lintegral_indicator_one hA, Measure.restrict_apply hA,
    mul_comm]
  ring_nf

/-- **Half the squared modulus pushes Lebesgue measure on `ℂ` to `2π` times Lebesgue measure on
`[0, ∞)`**: the plane case `TauCeti.map_volume_half_sq_add_sq`, read in the coordinates
`z = x + i y`. -/
theorem map_volume_complex_half_sq_norm :
    (volume : Measure ℂ).map (fun z ↦ ‖z‖ ^ 2 / 2) =
      ENNReal.ofReal (2 * π) • volume.restrict (Ici 0) := by
  have he := Complex.volume_preserving_equiv_real_prod.symm
  have hfun : (fun z : ℂ ↦ ‖z‖ ^ 2 / 2) ∘ Complex.measurableEquivRealProd.symm =
      fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2 := by
    ext x
    rw [Function.comp_apply, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
  rw [← he.map_eq, Measure.map_map (by fun_prop) he.measurable, hfun, map_volume_half_sq_add_sq]

/-- The squared modulus pushes planar Lebesgue measure to `π` times Lebesgue measure
on the half-line `[0, ∞)`. -/
theorem _root_.Complex.map_norm_sq_volume :
    (volume : Measure ℂ).map (fun z ↦ ‖z‖ ^ 2) =
      ENNReal.ofReal π • volume.restrict (Ici 0) := by
  have he : (fun z : ℂ ↦ ‖z‖ ^ 2) = (· * 2) ∘ fun z : ℂ ↦ ‖z‖ ^ 2 / 2 := by
    funext z
    exact (div_mul_cancel₀ _ two_ne_zero).symm
  have hscale : ENNReal.ofReal (2 * π) * ENNReal.ofReal (2 : ℝ)⁻¹ = ENNReal.ofReal π := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc
    _ = (ENNReal.ofReal (2 * π) • volume.restrict (Ici (0 : ℝ))).map (· * 2) := by
      rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), map_volume_complex_half_sq_norm]
    _ = _ := by
      rw [Measure.map_smul _ (by fun_prop), map_volume_restrict_Ici_mul_right two_pos]
      simp only [zero_mul, smul_smul, hscale]

variable {ι : Type*} [Fintype ι]

/-- **Half the squared radii push Lebesgue measure on `ℝ^ι × ℝ^ι` to `(2π)^|ι|` times Lebesgue
measure on the closed positive orthant of `ℝ^ι`.** -/
theorem map_volume_pi_half_sq_add_sq :
    (volume : Measure ((ι → ℝ) × (ι → ℝ))).map (fun x i ↦ (x.1 i ^ 2 + x.2 i ^ 2) / 2) =
      ENNReal.ofReal (2 * π) ^ Fintype.card ι • volume.restrict (univ.pi fun _ ↦ Ici 0) := by
  have hq : Measurable fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2 := by fun_prop
  -- `ENNReal.ofReal c` is the coercion of the nonnegative real `c.toNNReal`.
  have hsmul : ENNReal.ofReal (2 * π) • (volume : Measure ℝ).restrict (Ici 0) =
      (2 * π).toNNReal • volume.restrict (Ici 0) := (ENNReal.smul_def _ _).symm
  have : SigmaFinite (ENNReal.ofReal (2 * π) • (volume : Measure ℝ).restrict (Ici 0)) := by
    rw [hsmul]
    infer_instance
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).map fun x ↦ (x.1 ^ 2 + x.2 ^ 2) / 2) := by
    rw [map_volume_half_sq_add_sq]
    infer_instance
  have he := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι).symm
  have hfun : (fun x : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (x.1 i ^ 2 + x.2 i ^ 2) / 2) =
      (fun w i ↦ ((w i).1 ^ 2 + (w i).2 ^ 2) / 2) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm :=
    (rfl)
  rw [hfun, ← Measure.map_map (by fun_prop) he.measurable, he.map_eq, volume_pi,
    Measure.pi_map_pi fun _ ↦ hq.aemeasurable, map_volume_half_sq_add_sq]
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (hs _)]
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← pi_inter_distrib, volume_pi_pi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- **Half the squared radii push Lebesgue measure on `ℂ^ι` to `(2π)^|ι|` times Lebesgue measure
on the closed positive orthant of `ℝ^ι`**, with `ℂ^ι` read as
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
theorem map_volume_euclideanSpace_half_sq_add_sq :
    (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).map
        (fun x i ↦ (x.1 i ^ 2 + x.2 i ^ 2) / 2) =
      ENNReal.ofReal (2 * π) ^ Fintype.card ι • volume.restrict (univ.pi fun _ ↦ Ici 0) := by
  have hp := PiLp.volume_preserving_ofLp ι
  have hP : MeasurePreserving (Prod.map WithLp.ofLp WithLp.ofLp)
      (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) volume :=
    hp.prod hp
  have hfun : (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      fun i ↦ (x.1 i ^ 2 + x.2 i ^ 2) / 2) =
      (fun x : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (x.1 i ^ 2 + x.2 i ^ 2) / 2) ∘
        Prod.map WithLp.ofLp WithLp.ofLp :=
    (rfl)
  rw [hfun, ← Measure.map_map (by fun_prop) hP.measurable, hP.map_eq,
    map_volume_pi_half_sq_add_sq]

section SumNormSq

open scoped Nat

/-- The volume of the set `∑ ‖ω i‖² < a` in `ℂ ^ ι` is `a ^ k π ^ k / k!`, `k = card ι`. -/
theorem volume_sum_norm_sq_lt [Nonempty ι] {a : ℝ} (ha : 0 ≤ a) :
    volume {ω : ι → ℂ | ∑ i, ‖ω i‖ ^ 2 < a} =
      ENNReal.ofReal (a ^ Fintype.card ι * (π ^ Fintype.card ι / (Fintype.card ι)!)) := by
  have h_set : {ω : ι → ℂ | ∑ i, ‖ω i‖ ^ 2 < a} =
      {ω : ι → ℂ | (∑ i, ‖ω i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < √a} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (by positivity)]
    simp only [Real.rpow_two]
  rw [h_set, Complex.volume_sum_rpow_lt _ one_le_two, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), pow_mul, Real.sq_sqrt ha]
  congr 2
  have h2 : Real.Gamma (2 / 2 + 1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  rw [h2, mul_one, mul_div_cancel_left₀ _ two_ne_zero, Real.Gamma_nat_eq_factorial]

/-- The map `ω ↦ ∑ ‖ω i‖²` carries Lebesgue measure on `ℂ ^ ι` to the measure on `(0, ∞)` with
density `π ^ k r ^ (k - 1) / (k - 1)!`, where `k = card ι ≥ 1`: the sphere of radius `√r` has
area `2 π ^ k r ^ (k - 1 / 2) / (k - 1)!`. -/
theorem measurePreserving_sum_norm_sq [Nonempty ι] :
    MeasurePreserving (fun ω : ι → ℂ ↦ ∑ i, ‖ω i‖ ^ 2) volume
      ((volume.restrict (Ioi 0)).withDensity fun r ↦
        ENNReal.ofReal (π ^ Fintype.card ι * r ^ (Fintype.card ι - 1) /
          (Fintype.card ι - 1)!)) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [hm, Nat.add_sub_cancel]
  have h_pre (a : ℝ) :
      (fun ω : ι → ℂ ↦ ∑ i, ‖ω i‖ ^ 2) ⁻¹' Iio a = {ω | ∑ i, ‖ω i‖ ^ 2 < a} := (rfl)
  -- Both measures give `Iio a` the volume of the ball of radius `√a`.
  refine ⟨by fun_prop, Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ ↦ Iio (n : ℝ))
    (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio (iUnion_eq_univ_iff.2 exists_nat_gt) ?_ ?_ ?_⟩
  · simp
  · intro n
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio, h_pre,
      volume_sum_norm_sq_lt n.cast_nonneg]
    exact ENNReal.ofReal_ne_top
  rintro _ ⟨a, rfl⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  rcases le_or_gt a 0 with ha | ha
  · have h_empty : (fun ω : ι → ℂ ↦ ∑ i, ‖ω i‖ ^ 2) ⁻¹' Iio a = ∅ :=
      eq_empty_of_forall_notMem fun ω (hω : _ < a) ↦ hω.not_ge (ha.trans (by positivity))
    have h_inter : Iio a ∩ Ioi (0 : ℝ) = ∅ :=
      eq_empty_of_forall_notMem fun r ⟨h₁, h₂⟩ ↦ (lt_trans h₂ h₁).not_ge ha
    simp [h_empty, h_inter]
  rw [h_pre, volume_sum_norm_sq_lt ha.le, hm, inter_comm, Ioi_inter_Iio,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by have := hr.1.le; positivity),
    ← intervalIntegral.integral_of_le ha.le]
  congr 1
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
  push_cast [Nat.factorial_succ]
  field_simp
  ring

/-- **The integral of a negative power of the length over a ball of `ℂ ^ ι`**, `k = card ι ≥ 1`: the
integral of `(∑ ‖ω i‖²) ^ -(k - 1)` over the `ω` with `∑ ‖ω i‖² ≤ a` is `π ^ k / (k - 1)! * a`, read
as `0` for `a ≤ 0`. -/
theorem setLIntegral_inv_sum_norm_sq_pow [Nonempty ι] (a : ℝ) :
    ∫⁻ ω : ι → ℂ in {ω | ∑ i, ‖ω i‖ ^ 2 ≤ a},
        (ENNReal.ofReal (∑ i, ‖ω i‖ ^ 2))⁻¹ ^ (Fintype.card ι - 1) =
      ENNReal.ofReal (π ^ Fintype.card ι / (Fintype.card ι - 1).factorial) * ENNReal.ofReal a := by
  set s := Fintype.card ι - 1
  set c : ℝ := π ^ Fintype.card ι / s.factorial with hc
  have h_set : MeasurableSet (Iic a) := measurableSet_Iic
  calc ∫⁻ ω : ι → ℂ in {ω | ∑ i, ‖ω i‖ ^ 2 ≤ a}, (ENNReal.ofReal (∑ i, ‖ω i‖ ^ 2))⁻¹ ^ s
      = ∫⁻ r in Iic a, (ENNReal.ofReal r)⁻¹ ^ s ∂((volume.restrict (Ioi 0)).withDensity
          fun r ↦ ENNReal.ofReal (π ^ Fintype.card ι * r ^ s / s.factorial)) :=
        (measurePreserving_sum_norm_sq (ι := ι)).setLIntegral_comp_preimage
          (f := fun r ↦ (ENNReal.ofReal r)⁻¹ ^ s) h_set (by fun_prop)
    _ = ∫⁻ r in Ioc 0 a, ENNReal.ofReal (π ^ Fintype.card ι * r ^ s / s.factorial) *
          (ENNReal.ofReal r)⁻¹ ^ s := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) h_set,
          Measure.restrict_restrict h_set, Iic_inter_Ioi]
        simp only [Pi.mul_apply]
    _ = ∫⁻ _ in Ioc 0 a, ENNReal.ofReal c := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        -- the density cancels the negative power
        have hr0 : 0 < r := hr.1
        have h_real : π ^ Fintype.card ι * r ^ s / s.factorial * r⁻¹ ^ s = c := by
          rw [hc, inv_pow]
          field_simp
        rw [← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), h_real]
    _ = ENNReal.ofReal c * ENNReal.ofReal a := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

end SumNormSq

end TauCeti
