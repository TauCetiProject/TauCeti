/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Data.ENNReal.Holder
public import TauCeti.Data.ENNReal.Inv
import TauCeti.Analysis.ODE.WeaklySingular.Lp

/-!
# Uniqueness of mild solutions in the Prodi–Serrin class

Let `E` be a real inner product space of finite dimension `d`. The mixed Lebesgue spaces
`L^q(0, T; Lʳ)` with

`2 / q + d / r = 1`, `2 < q < ∞`, `d < r < ∞`,

are invariant under the scaling of the Navier–Stokes equations. They are the spaces of Prodi and
Serrin, without the endpoints. For viscosity `ν > 0` and `r ≥ 2`, which is automatic for `d ≥ 2`,
this file proves that the bilinear Duhamel term of the Navier–Stokes equations is bounded on
`L^q(0, T; Lʳ)`, and that mild solutions in this class are determined by their initial datum, which
may lie in any `L^p₀` with `1 ≤ p₀ < ∞`. For `d = 3` and `(q, r) = (4, 6)`, the class contains
`L⁴(0, T; H¹)`, in which Fujita–Kato solutions are constructed.

The operator `e^{νtΔ} ℙ div` maps `L^{r/2}` to `Lʳ` with norm at most `C (νt)^(-(1 - 1/q))`, so the
abstract theory of `TauCeti.Analysis.ODE.WeaklySingular.Lp` applies. The constants do not depend on
`T`.

## Main results

* `TauCeti.exists_eLpNorm_oseenDuhamel_le`: the bilinear estimate, with the constant
  `C ν^(-(1 - 1/q))`.
* `TauCeti.IsNavierStokesMildSolutionAE.ae_eq`: uniqueness.
* `TauCeti.ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four`: for `ν > 0`, `2 ≤ s < ∞` and
  `U, V ∈ L⁴(0, T; L⁴)` the Duhamel integral of `U ⊗ V`, through `L²`, converges in `Lˢ` at almost
  every time whenever the singularity of `e^{tΔ} ℙ div` from `L²` to `Lˢ` is at most `t^{-3/4}`. It
  identifies Duhamel integrals in different spaces when weak solutions are compared with mild
  solutions.

## References

* E. B. Fabes, B. F. Jones, N. M. Rivière, *The initial value problem for the Navier–Stokes
  equations with data in `Lᵖ`*, Arch. Rational Mech. Anal. 45 (1972), 222–240.
* P. G. Lemarié-Rieusset, *The Navier–Stokes Problem in the 21st Century*, 2nd ed., CRC Press,
  2023, Chapter 7.
-/

public section

namespace TauCeti

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] {q : ℝ≥0} {ν T : ℝ}

omit [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The space exponent of a Prodi–Serrin class with `2 < q` is finite. -/
private theorem ne_top_of_two_div_add_div_eq_one (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) : r ≠ ∞ := by
  rintro rfl
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  rw [ENNReal.toReal_top, div_zero, add_zero, div_eq_one_iff_eq (by positivity)] at hqr
  exact hq'.ne hqr

omit [Fact (1 ≤ p)] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In a Prodi–Serrin class, the operator `e^{tΔ} ℙ div` from `Lᵖ`, `p = r / 2`, to `Lʳ` has the
singularity `t^(-(1 - 1/q))`. -/
private theorem neg_half_sub_eq (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) :
    -(1 / 2 : ℝ) - finrank ℝ E / 2 * (1 / p.toReal - 1 / r.toReal) = -(1 - (q : ℝ)⁻¹) := by
  have hrinv : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp : r.toReal⁻¹ + r.toReal⁻¹ = p.toReal⁻¹ := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add hrinv hrinv,
      ENNReal.HolderTriple.inv_add_inv_eq_inv r r p]
  rw [div_eq_mul_inv, div_eq_mul_inv] at hqr
  rw [one_div, one_div p.toReal, one_div r.toReal, ← hp]
  linarith

variable (E p r) in
/-- The singular bound in a Prodi–Serrin class, in the form used by the abstract theory. -/
private theorem exists_norm_oseenConvolutionL_tensorLpL_le
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ t, 0 < t → ∀ x y : Lp E r (volume : Measure E),
      ‖oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t) (tensorLpL p x y)‖ ≤
        (C * ν ^ (-(1 - (q : ℝ)⁻¹))).toNNReal * t ^ (-(1 - (q : ℝ)⁻¹)) * (‖x‖ * ‖y‖) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionL_le E
  refine ⟨C, hC, fun ν hν t ht x y ↦ ?_⟩
  have h := hb (mul_pos hν ht) (ENNReal.HolderTriple.le r r p)
  rw [neg_half_sub_eq hqr, Real.mul_rpow hν.le ht.le, ← mul_assoc] at h
  rw [Real.coe_toNNReal _ (by positivity)]
  exact (ContinuousLinearMap.le_of_opNorm_le _ h _).trans
    (mul_le_mul_of_nonneg_left (norm_tensorLpL_le x y) (by positivity))

variable (E p r) in
/-- **The bilinear estimate in the Prodi–Serrin class.** Let `2 < q < ∞` and `2/q + d/r = 1` with
`r ≥ 2` (automatic for `d ≥ 2`), where `d` is the dimension of `E`. There is a constant `C` such
that, for every `ν > 0`, every `T` and all almost everywhere strongly measurable `u` and `v`, the
Duhamel term `∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ v)(s) ds` has norm at most `C ν^(-(1 - 1/q)) ‖u‖ ‖v‖` in
`L^q(0, T; Lʳ)`. -/
theorem exists_eLpNorm_oseenDuhamel_le (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν T : ℝ⦄, 0 < ν → ∀ ⦃u v : ℝ → Lp E r (volume : Measure E)⦄,
      AEStronglyMeasurable u (volume.restrict (Ioo 0 T)) →
      AEStronglyMeasurable v (volume.restrict (Ioo 0 T)) →
        eLpNorm (oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u v) q
            (volume.restrict (Ioo 0 T)) ≤
          ENNReal.ofReal (C * ν ^ (-(1 - (q : ℝ)⁻¹))) *
            (eLpNorm u q (volume.restrict (Ioo 0 T)) *
              eLpNorm v q (volume.restrict (Ioo 0 T))) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionL_tensorLpL_le E p r hqr
  refine ⟨duhamelConst q * C, by positivity, fun ν T hν u v hu hv ↦ ?_⟩
  have h := eLpNorm_clm_integral_clm_apply_bilin_le (X := Lp E r (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (B := tensorLpL p)
    (S := fun t ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t))
    (P₁ := .id ℝ _) (P₂ := .id ℝ _) hq (continuousOn_oseenConvolutionL_mul_apply _
      (ne_top_of_two_div_add_div_eq_one hq hqr) hν) (.id ℝ _) (hb hν) hu hv
  rw [mul_assoc, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal,
    funext (oseenDuhamel_def _ ν u v)]
  exact h

/-- **The Duhamel integral converges in the Prodi–Serrin class.** Let `2 < q < ∞` and
`2/q + d/r = 1` with `r ≥ 2` (automatic for `d ≥ 2`), where `d` is the dimension of `E`, and let
`ν > 0`. For `u, v ∈ L^q(0, T; Lʳ)`, the integral `∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ v)(s) ds` defining
`TauCeti.oseenDuhamel` converges in `Lʳ` at almost every time `t ∈ (0, T)`. -/
theorem ae_intervalIntegrable_oseenConvolutionL (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) (hν : 0 < ν)
    {u v : ℝ → Lp E r (volume : Measure E)} (hu : MemLp u q (volume.restrict (Ioo 0 T)))
    (hv : MemLp v q (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntervalIntegrable
      (fun s ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * (t - s))
        (tensorLpL p (u s) (v s))) volume 0 t := by
  obtain ⟨C, -, hb⟩ := exists_norm_oseenConvolutionL_tensorLpL_le E p r hqr
  exact ae_intervalIntegrable_clm_apply_bilin (X := Lp E r (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (B := tensorLpL p)
    (S := fun t ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t))
    (P₁ := .id ℝ _) (P₂ := .id ℝ _) hq
    (continuousOn_oseenConvolutionL_mul_apply _ (ne_top_of_two_div_add_div_eq_one hq hqr) hν)
    (fun t ht x y ↦ hb hν t ht.1 x y) hu hv

/-- For `ν > 0`, the operator `e^{ντΔ} ℙ div` from `L²` to `Lˢ`, `2 ≤ s`, applied to tensor products
of `L⁴` fields, is bounded by a multiple of `τ^{-3/4}` for `0 < τ < T`, provided its singularity
`-1/2 - (d/2)(1/2 - 1/s)`, where `d` is the dimension of `E`, is `e - 3/4` with `0 ≤ e`: the extra
power `τ^e` is at most `T^e`. This covers `s = 2` in every dimension (`e = 1/4`) and `2 ≤ s ≤ 4` in
the plane (`e = 1/s - 1/4`). -/
theorem exists_norm_oseenConvolutionL_tensorLpL_four_le (hν : 0 < ν) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs : 2 ≤ s) {e : ℝ} (he : 0 ≤ e)
    (hexp : -(1 / 2 : ℝ) - finrank ℝ E / 2 * (1 / 2 - 1 / s.toReal) = e - 3 / 4) :
    ∃ K : ℝ≥0, ∀ τ ∈ Ioo 0 T, ∀ x y : Lp E 4 (volume : Measure E),
      ‖oseenConvolutionL hs (ν * τ) (tensorLpL 2 x y)‖ ≤
        K * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) * (‖x‖ * ‖y‖) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_oseenConvolutionL_le E
  refine ⟨(C * ν ^ (e - 3 / 4) * T ^ e).toNNReal, fun τ hτ x y ↦ ?_⟩
  have hτ₀ := hτ.1
  have h := hb (mul_pos hν hτ₀) hs
  rw [ENNReal.toReal_ofNat, hexp, Real.mul_rpow hν.le hτ₀.le] at h
  have hτe : τ ^ (e - 3 / 4) ≤ T ^ e * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)) := by
    have hsplit : e - 3 / 4 = e + -(1 - ((4 : ℝ≥0) : ℝ)⁻¹) := by norm_num; ring
    rw [hsplit, Real.rpow_add hτ₀]
    gcongr
    exact hτ.2.le
  rw [Real.coe_toNNReal _ (by have := hτ₀.trans hτ.2; positivity)]
  calc ‖oseenConvolutionL hs (ν * τ) (tensorLpL 2 x y)‖
      ≤ C * (ν ^ (e - 3 / 4) * τ ^ (e - 3 / 4)) * (‖x‖ * ‖y‖) :=
        (ContinuousLinearMap.le_of_opNorm_le _ h _).trans
          (mul_le_mul_of_nonneg_left (norm_tensorLpL_le x y) (by positivity))
    _ ≤ C * (ν ^ (e - 3 / 4) * (T ^ e * τ ^ (-(1 - ((4 : ℝ≥0) : ℝ)⁻¹)))) * (‖x‖ * ‖y‖) := by
        gcongr
    _ = _ := by ring

/-- For `ν > 0`, `U, V ∈ L⁴(0, T; L⁴)` and `2 ≤ s < ∞` as in
`TauCeti.exists_norm_oseenConvolutionL_tensorLpL_four_le`, the Duhamel integral
`∫₀ᵗ e^{ν(t-τ)Δ} ℙ div (U ⊗ V)(τ) dτ` converges in `Lˢ` at almost every time `t ∈ (0, T)`. -/
theorem ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four (hν : 0 < ν) {s : ℝ≥0∞}
    [Fact (1 ≤ s)] (hs : 2 ≤ s) (hs' : s ≠ ∞) {e : ℝ} (he : 0 ≤ e)
    (hexp : -(1 / 2 : ℝ) - finrank ℝ E / 2 * (1 / 2 - 1 / s.toReal) = e - 3 / 4)
    {U V : ℝ → Lp E 4 (volume : Measure E)} (hU : MemLp U 4 (volume.restrict (Ioo 0 T)))
    (hV : MemLp V 4 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntervalIntegrable
      (fun τ ↦ oseenConvolutionL hs (ν * (t - τ)) (tensorLpL 2 (U τ) (V τ))) volume 0 t := by
  obtain ⟨K, hK⟩ := exists_norm_oseenConvolutionL_tensorLpL_four_le (T := T) hν hs he hexp
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞) = 4 := ENNReal.coe_ofNat 4
  have hU' : MemLp U ((4 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Ioo 0 T)) := by rwa [h4]
  have hV' : MemLp V ((4 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Ioo 0 T)) := by rwa [h4]
  exact ae_intervalIntegrable_clm_apply_bilin (X := Lp E 4 (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) 2 (volume : Measure E)) (W := Lp E s (volume : Measure E)) (q := 4)
    (B := tensorLpL 2) (S := fun τ ↦ oseenConvolutionL hs (ν * τ)) (P₁ := .id ℝ _)
    (P₂ := .id ℝ _) (by norm_num) (continuousOn_oseenConvolutionL_mul_apply hs hs' hν) hK hU' hV'

/-- **Uniqueness in the Prodi–Serrin class.** Let `2 < q < ∞` and `2/q + d/r = 1` with `r ≥ 2`
(automatic for `d ≥ 2`), where `d` is the dimension of `E`, and let `ν > 0`. Two mild solutions at
almost every time in `(0, T)` that have the same initial datum and belong to `L^q(0, T; Lʳ)` agree
at almost every time. The datum may lie in any `L^p₀` with `1 ≤ p₀ < ∞`. No smallness is assumed. -/
theorem IsNavierStokesMildSolutionAE.ae_eq {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp₀ : p₀ ≠ ∞}
    {u₀ : Lp E p₀ (volume : Measure E)} {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolutionAE p hp₀ ν T u₀ u)
    (hv : IsNavierStokesMildSolutionAE p hp₀ ν T u₀ v) (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) (hν : 0 < ν)
    (hu' : MemLp u q (volume.restrict (Ioo 0 T))) (hv' : MemLp v q (volume.restrict (Ioo 0 T))) :
    u =ᵐ[volume.restrict (Ioo 0 T)] v := by
  obtain ⟨C, -, hb⟩ := exists_norm_oseenConvolutionL_tensorLpL_le E p r hqr
  -- In the abstract equation the free term is `u + D(u, u)`, and the nonlinearity is `-(u ⊗ u)`.
  have hneg (w : ℝ → Lp E r (volume : Measure E)) (t : ℝ) :
      oseenDuhamel (ENNReal.HolderTriple.le r r p) ν w w t =
        -∫ s in 0..t, oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * (t - s))
          ((-tensorLpL p) (w s) (w s)) := by
    simp only [neg_apply, map_neg, intervalIntegral.integral_neg, neg_neg, oseenDuhamel_def]
  refine ae_eq_of_ae_eq_add_integral_clm_apply_bilin (X := Lp E r (volume : Measure E))
    (Y := Lp (E →L[ℝ] E) p (volume : Measure E)) (B := -tensorLpL p)
    (S := fun t ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * t))
    (U := fun t ↦ u t + oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t) hq
    (continuousOn_oseenConvolutionL_mul_apply _ (ne_top_of_two_div_add_div_eq_one hq hqr) hν)
    (fun t ht x y ↦ by simpa only [neg_apply, map_neg, norm_neg] using hb hν t ht x y) hu' hv'
    (.of_forall fun t ↦ by rw [hneg, neg_add_cancel_right]) ?_
  filter_upwards [(isNavierStokesMildSolutionAE_iff hp₀).1 hu,
    (isNavierStokesMildSolutionAE_iff hp₀).1 hv] with t hut hvt
  have h : v t + oseenDuhamel (ENNReal.HolderTriple.le r r p) ν v v t =
      u t + oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t := by
    refine Lp.ext ((Lp.coeFn_add _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
    filter_upwards [hut, hvt] with x hux hvx
    rw [Pi.add_apply, Pi.add_apply, hux, hvx, Pi.sub_apply, Pi.sub_apply, sub_add_cancel,
      sub_add_cancel]
  rw [← h, hneg, neg_add_cancel_right]

end TauCeti
