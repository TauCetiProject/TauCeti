/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Lower integrals in null coordinates on the plane

The linear change of variables `(t, x) ↦ (x + t, x - t)` of the plane `ℝ × ℝ` has Jacobian
determinant `2`, so for every function `H` on the plane

`∫∫ H(x + t, x - t) dx dt = (1 / 2) ∫ H`,

for lower Lebesgue integrals of a.e.-measurable `ℝ≥0∞`-valued functions, the left-hand side being
the iterated integral. This is how quadratic expressions in a left-moving and a right-moving wave
`F(x + t)`, `G(x - t)` are integrated over space-time, for instance in the null-form estimates for
the one-dimensional wave equation. Integrating each product of a function of `x + t` and a function
of `x - t` separately, and bounding the cross term by the Cauchy–Schwarz inequality, gives the
bilinear estimate

`∫∫ |a(x + t) d(x - t) + c(x + t) b(x - t)|² dx dt ≤ (1 / 2) (‖a‖² + ‖b‖²) (‖c‖² + ‖d‖²)`

with `L²` norms on the right.

## Main declarations

* `TauCeti.lintegral_lintegral_comp_add_comp_sub`:
  `∫⁻ t, ∫⁻ x, H (x + t, x - t) = 2⁻¹ * ∫⁻ p, H p`.
* `TauCeti.lintegral_lintegral_mul_add_mul_sq_le`: the bilinear estimate for `ℝ≥0∞`-valued
  functions.
* `TauCeti.lintegral_lintegral_enorm_mul_add_mul_sq_le`: the bilinear estimate for functions with
  values in a seminormed ring.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- **Integration in null coordinates.** For an a.e.-measurable `H : ℝ × ℝ → ℝ≥0∞`, the change of
variables `(t, x) ↦ (x + t, x - t)`, of Jacobian `2`, gives
`∫∫ H(x + t, x - t) dx dt = (1 / 2) ∫ H`, with the iterated integral on the left. -/
theorem lintegral_lintegral_comp_add_comp_sub {H : ℝ × ℝ → ℝ≥0∞} (hH : AEMeasurable H) :
    ∫⁻ t, ∫⁻ x, H (x + t, x - t) = 2⁻¹ * ∫⁻ p, H p := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.snd ℝ ℝ ℝ + LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ)
  have hdet : LinearMap.det L = 2 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [L, LinearMap.toMatrix_apply]
    norm_num
  have hdet0 : LinearMap.det L ≠ 0 := by rw [hdet]; norm_num
  rw [Measure.volume_eq_prod] at hH ⊢
  have hL := Measure.LinearMap.quasiMeasurePreserving (volume.prod volume) L hdet0
  rw [← lintegral_prod (fun p : ℝ × ℝ ↦ H (p.2 + p.1, p.2 - p.1))
    (hH.comp_quasiMeasurePreserving hL)]
  change ∫⁻ p, H (L p) ∂_ = _
  rw [← lintegral_map' (hH.mono_ac hL.absolutelyContinuous) hL.aemeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet0, lintegral_smul_measure, hdet]
  simp

/-- **The bilinear estimate in null coordinates** for `ℝ≥0∞`-valued functions: for a.e.-measurable
`a, b, c, d : ℝ → ℝ≥0∞`,
`∫∫ (a(x + t) d(x - t) + c(x + t) b(x - t))² dx dt ≤ (1 / 2) (‖a‖² + ‖b‖²) (‖c‖² + ‖d‖²)`, where
`‖f‖² = ∫ f²` is a lower integral that may be `∞`. -/
theorem lintegral_lintegral_mul_add_mul_sq_le {a b c d : ℝ → ℝ≥0∞} (ha : AEMeasurable a)
    (hb : AEMeasurable b) (hc : AEMeasurable c) (hd : AEMeasurable d) :
    ∫⁻ t, ∫⁻ x, (a (x + t) * d (x - t) + c (x + t) * b (x - t)) ^ 2 ≤
      2⁻¹ * ((∫⁻ z, a z ^ 2) + ∫⁻ z, b z ^ 2) * ((∫⁻ z, c z ^ 2) + ∫⁻ z, d z ^ 2) := by
  have hamgm (x y : ℝ≥0∞) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
    rcases eq_or_ne x ⊤ with rfl | hx
    · simp
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    lift x to NNReal using hx
    lift y to NNReal using hy
    exact_mod_cast two_mul_le_add_sq x y
  -- Pass to null coordinates and expand the square into three products of a function of `u` and
  -- a function of `v`.
  have hnull := lintegral_lintegral_comp_add_comp_sub
    (H := fun p ↦ (a p.1 * d p.2 + c p.1 * b p.2) ^ 2) (by fun_prop)
  have hexp : ∫⁻ p : ℝ × ℝ, (a p.1 * d p.2 + c p.1 * b p.2) ^ 2 =
      (∫⁻ z, a z ^ 2) * (∫⁻ z, d z ^ 2) + (∫⁻ z, c z ^ 2) * (∫⁻ z, b z ^ 2) +
        2 * ((∫⁻ z, a z * c z) * ∫⁻ z, d z * b z) := by
    rw [Measure.volume_eq_prod, ← lintegral_prod_mul (by fun_prop) (by fun_prop),
      ← lintegral_prod_mul (by fun_prop) (by fun_prop),
      ← lintegral_prod_mul (by fun_prop) (by fun_prop), ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_add_left' (by fun_prop), ← lintegral_add_left' (by fun_prop)]
    exact lintegral_congr fun p ↦ by ring
  -- The cross term is bounded by the Cauchy–Schwarz inequality.
  have hX : (∫⁻ z, a z * c z) ^ 2 ≤ (∫⁻ z, a z ^ 2) * ∫⁻ z, c z ^ 2 :=
    sq_lintegral_le (by fun_prop) (by fun_prop) (ae_of_all _ fun z ↦ (mul_pow _ _ _).le)
  have hY : (∫⁻ z, d z * b z) ^ 2 ≤ (∫⁻ z, b z ^ 2) * ∫⁻ z, d z ^ 2 :=
    sq_lintegral_le (by fun_prop) (by fun_prop)
      (ae_of_all _ fun z ↦ (by rw [mul_pow, mul_comm]))
  simp only at hnull
  rw [hnull, hexp, mul_assoc]
  gcongr
  calc _ ≤ (∫⁻ z, a z ^ 2) * (∫⁻ z, d z ^ 2) + (∫⁻ z, c z ^ 2) * (∫⁻ z, b z ^ 2) +
        ((∫⁻ z, a z ^ 2) * (∫⁻ z, c z ^ 2) + (∫⁻ z, b z ^ 2) * ∫⁻ z, d z ^ 2) := by
        gcongr
        exact (mul_assoc (2 : ℝ≥0∞) _ _ ▸ hamgm _ _).trans (add_le_add hX hY)
    _ = _ := by ring

/-- **The bilinear estimate in null coordinates.** For a.e. strongly measurable `a, b, c, d` on `ℝ`
with values in a seminormed ring,
`∫∫ |a(x + t) d(x - t) + c(x + t) b(x - t)|² dx dt ≤ (1 / 2) (‖a‖² + ‖b‖²) (‖c‖² + ‖d‖²)`, where
the `L²` norms `‖f‖² = ∫ ‖f‖ₑ²` on the right are lower integrals that may be `∞`. -/
theorem lintegral_lintegral_enorm_mul_add_mul_sq_le {R : Type*} [NonUnitalSeminormedRing R]
    {a b c d : ℝ → R} (ha : AEStronglyMeasurable a) (hb : AEStronglyMeasurable b)
    (hc : AEStronglyMeasurable c) (hd : AEStronglyMeasurable d) :
    ∫⁻ t, ∫⁻ x, ‖a (x + t) * d (x - t) + c (x + t) * b (x - t)‖ₑ ^ 2 ≤
      2⁻¹ * ((∫⁻ z, ‖a z‖ₑ ^ 2) + ∫⁻ z, ‖b z‖ₑ ^ 2) *
        ((∫⁻ z, ‖c z‖ₑ ^ 2) + ∫⁻ z, ‖d z‖ₑ ^ 2) := by
  refine le_trans (lintegral_mono fun t ↦ lintegral_mono fun x ↦ ?_)
    (lintegral_lintegral_mul_add_mul_sq_le ha.eNorm hb.eNorm hc.eNorm hd.eNorm)
  gcongr
  exact (eNorm_add_le _ _).trans (add_le_add (eNorm_mul_le _ _) (eNorm_mul_le _ _))

end TauCeti
