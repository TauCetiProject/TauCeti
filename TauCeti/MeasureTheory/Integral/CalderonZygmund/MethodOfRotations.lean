/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# The Calderón–Zygmund method of rotations

In `n`-dimensional Euclidean space (more generally, any nontrivial finite-dimensional real normed
space `E` equipped with an additive Haar measure `μ`), let `h : E → ℝ`, `Ω : E → ℂ`, and
`F : ℝ → ℂ`. The **method-of-rotations kernel** is

`methodOfRotationsKernel h Ω F x y =
  Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) * (‖x - y‖ ^ n)⁻¹`,

where `n = Module.finrank ℝ E`.

Whenever `(Ω, F)` has opposite parity — i.e. `Ω (-θ) * F (-w) = -(Ω θ * F w)`, which holds both
when `Ω` is odd and `F` is even and when `Ω` is even and `F` is odd — passing to polar
coordinates via `TauCeti.integral_eq_integral_toSphere_integral_Ioi` and symmetrizing under the
antipodal map `θ ↦ -θ` (which preserves `μ.toSphere` by
`MeasureTheory.Measure.isNegInvariant_toSphere`) decomposes the truncated `n`-dimensional singular
integral as a spherical average of 1-dimensional directional singular integrals:

`∫ y in {y | ε < ‖x - y‖}, K x y * f y ∂μ =
  (1 / 2) * ∫ θ, Ω θ * (∫ s in {s | ε < |s|},
    F ((h x - h (x - s • θ)) / s) * f (x - s • θ) * s⁻¹) ∂μ.toSphere`.

Consequently, Minkowski's integral inequality in `L²`
(`TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`) reduces `L²(μ)` boundedness of the
`n`-dimensional operator to uniform `L²` bounds on the 1-dimensional line operators.
Specializing to `Ω θ = θ j` (odd) and `F q = (1 + q²) ^ (-(n + 1) / 2)` (even) recovers the
Riesz / double-layer potential kernel on Lipschitz graphs in `ℝ^{n+1}` (Calderón–Zygmund, 1956;
Coifman–McIntosh–Meyer, 1982).

## Main declarations

* `TauCeti.methodOfRotationsKernel`: the `n`-dimensional kernel
  `Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) * (‖x - y‖ ^ n)⁻¹`.
* `TauCeti.methodOfRotationsKernel_riesz_doubleLayer`: specialization to the Riesz / double-layer
  potential kernel `(x j - y j) * (‖x - y‖² + (h x - h y)²) ^ (-(n + 1) / 2)`.
* `TauCeti.methodOfRotations_polar`: polar-coordinates decomposition of the truncated
  `n`-dimensional integral before antipodal symmetrization.
* `TauCeti.methodOfRotations_polar_symmetrized`: exact polar-coordinates and antipodal
  symmetrization identity expressing the truncated `n`-dimensional integral as a spherical average
  of 1-dimensional directional integrals over `{s : ℝ | ε < |s|}`.
* `TauCeti.lintegral_eNorm_sphericalAverage_sq_le`: `L²` Minkowski integral bound transferring
  uniform directional `L²` bounds to the spherical average operator.

## References

* A. P. Calderón and A. Zygmund, *On singular integrals*, Amer. J. Math. **78** (1956), 289–309.
* R. R. Coifman, A. McIntosh, and Y. Meyer, *L'intégrale de Cauchy définit un opérateur borné sur
  `L²` pour les courbes lipschitziennes*, Ann. of Math. (2) **116** (1982), 361–387.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

namespace TauCeti

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **method-of-rotations kernel** in a real normed space `E` of dimension
`n = Module.finrank ℝ E`:
`Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) * ((‖x - y‖ ^ n : ℝ) : ℂ)⁻¹`. -/
noncomputable def methodOfRotationsKernel (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ) (x y : E) : ℂ :=
  Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) *
    ((‖x - y‖ ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹

theorem methodOfRotationsKernel_def (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ) (x y : E) :
    methodOfRotationsKernel h Ω F x y =
      Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) *
        ((‖x - y‖ ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ :=
  (rfl)

@[simp]
theorem methodOfRotationsKernel_self [FiniteDimensional ℝ E] [Nontrivial E]
    (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ) (x : E) :
    methodOfRotationsKernel h Ω F x x = 0 := by
  have hdim : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  simp [methodOfRotationsKernel_def, zero_pow hdim]

/-- Evaluation of `methodOfRotationsKernel` along a ray `y = x - r • θ` with `0 < r` and
`‖θ‖ = 1`. -/
theorem methodOfRotationsKernel_sub_smul (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ)
    (x : E) {θ : E} (hθ : ‖θ‖ = 1) {r : ℝ} (hr : 0 < r) :
    methodOfRotationsKernel h Ω F x (x - r • θ) =
      Ω θ * F ((h x - h (x - r • θ)) / r) * ((r ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ := by
  have hnorm : ‖r • θ‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [methodOfRotationsKernel_def, sub_sub_cancel, hnorm, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul]

/-- **Opposite-parity cancellation identity** for the 1D directional integrand: if
`Ω (-θ) * F (-w) = -(Ω θ * F w)`, then for `r : ℝ` the antipodal term at `(-θ, r)` equals
the negative-parameter term at `(θ, -r)`. -/
theorem methodOfRotations_parity {Ω : E → ℂ} {F : ℝ → ℂ}
    (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w))
    (h : E → ℝ) (x θ : E) (r : ℝ) :
    Ω (-θ) * F ((h x - h (x - r • (-θ))) / r) * (r : ℂ)⁻¹ =
      Ω θ * F ((h x - h (x - (-r) • θ)) / (-r)) * ((-r : ℝ) : ℂ)⁻¹ := by
  have hpt : x - r • (-θ) = x - (-r) • θ := by simp [smul_neg, neg_smul]
  have hq : (h x - h (x - r • (-θ))) / r = -((h x - h (x - (-r) • θ)) / (-r)) := by
    rw [hpt, div_neg, neg_neg]
  rw [hq, hpar, Complex.ofReal_neg, inv_neg, neg_mul, mul_neg]

/-- **Riesz / double-layer potential kernel on a Lipschitz graph in `ℝ^{n+1}`:**
taking `Ω θ = (θ j : ℂ)` (odd) and `F q = (1 + q ^ 2) ^ (-(n + 1) / 2)` (even) recovers
`(x j - y j) * (‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(n + 1) / 2)`. -/
theorem methodOfRotationsKernel_riesz_doubleLayer {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    methodOfRotationsKernel h (fun θ ↦ (θ j : ℂ))
        (fun q ↦ (((1 + q ^ 2) ^ (-(((n : ℝ) + 1) / 2)) : ℝ) : ℂ)) x y =
      ((x j - y j : ℝ) : ℂ) *
        (((‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) : ℝ) : ℂ) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [methodOfRotationsKernel_def, hdim]
  have hcoord : (‖x - y‖⁻¹ • (x - y)) j = ‖x - y‖⁻¹ * (x j - y j) := by
    simp [PiLp.smul_apply, PiLp.sub_apply]
  rw [hcoord, Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  have hreal : ‖x - y‖⁻¹ * (x j - y j) *
      (1 + ((h x - h y) / ‖x - y‖) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * (‖x - y‖ ^ n)⁻¹ =
      (x j - y j) * (‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
    have hsum : 1 + ((h x - h y) / ‖x - y‖) ^ 2 =
        (‖x - y‖ ^ 2 + (h x - h y) ^ 2) * (‖x - y‖ ^ 2)⁻¹ := by
      rw [div_pow]; field_simp [hr.ne']
    have hpow_pos : 0 < ‖x - y‖ ^ 2 + (h x - h y) ^ 2 := by positivity
    have hexp : ((2 : ℕ) : ℝ) * -(((n : ℝ) + 1) / 2) = -((n : ℝ) + 1) := by push_cast; ring
    rw [hsum, Real.mul_rpow hpow_pos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_natCast ‖x - y‖ 2,
      ← Real.rpow_mul hr.le, hexp, Real.rpow_neg hr.le, inv_inv, Real.rpow_add hr,
      Real.rpow_natCast ‖x - y‖ n, Real.rpow_one]
    field_simp [hr.ne']
  rw [Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal, Complex.ofReal_mul]

end Kernel

section PolarAndSymmetrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Combining integrals of `g r` and `g (-r)` over `(ε, ∞)` gives the integral of `g` over
`{s : ℝ | ε < |s|}`. -/
private theorem integral_Ioi_add_neg {g : ℝ → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg_pos : IntegrableOn g (Ioi ε) volume) (hg_neg : IntegrableOn g (Iio (-ε)) volume) :
    (∫ r in Ioi ε, g r) + (∫ r in Ioi ε, g (-r)) = ∫ s in {s : ℝ | ε < |s|}, g s := by
  have hneg : ∫ r in Ioi ε, g (-r) = ∫ s in Iio (-ε), g s :=
    (integral_comp_neg_Ioi ε g).trans integral_Iic_eq_integral_Iio
  have hunion : {s : ℝ | ε < |s|} = Ioi ε ∪ Iio (-ε) := by
    ext s; simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi ε) (Iio (-ε)) :=
    Set.disjoint_left.2 fun s hs1 hs2 ↦ by linarith [mem_Ioi.1 hs1, mem_Iio.1 hs2]
  rw [hneg, hunion, setIntegral_union hdisj measurableSet_Iio hg_pos hg_neg]

/-- **Polar-coordinates decomposition of the truncated method-of-rotations integral** (before
antipodal symmetrization). -/
theorem methodOfRotations_polar (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ) (f : E → ℂ) (x : E) {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun y ↦ methodOfRotationsKernel h Ω F x y * f y)
      {y : E | ε < ‖x - y‖} μ) :
    ∫ y in {y : E | ε < ‖x - y‖}, methodOfRotationsKernel h Ω F x y * f y ∂μ =
      ∫ θ : sphere (0 : E) 1,
        Ω θ.val * (∫ r in Ioi ε,
          F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹) ∂μ.toSphere := by
  -- Step 1: Translate `y = x - v` via `μ.measurePreserving_sub_left x`.
  have hpre : (fun v ↦ x - v) ⁻¹' {y : E | ε < ‖x - y‖} = {v : E | ε < ‖v‖} := by ext v; simp
  have hmp := Measure.measurePreserving_sub_left μ x
  have htr : ∫ y in {y : E | ε < ‖x - y‖}, methodOfRotationsKernel h Ω F x y * f y ∂μ =
      ∫ v in {v : E | ε < ‖v‖}, methodOfRotationsKernel h Ω F x (x - v) * f (x - v) ∂μ := by
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
      (fun y ↦ methodOfRotationsKernel h Ω F x y * f y) {y : E | ε < ‖x - y‖}).symm
  rw [htr]
  -- Step 2: Rewrite as a global integral of an indicator and apply polar coordinates.
  have hmeas_set : MeasurableSet {v : E | ε < ‖v‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  set G : E → ℂ := ({v : E | ε < ‖v‖}).indicator
    (fun v ↦ methodOfRotationsKernel h Ω F x (x - v) * f (x - v))
  have hG_int : Integrable G μ := by
    have htr_int : IntegrableOn (fun v ↦ methodOfRotationsKernel h Ω F x (x - v) * f (x - v))
        {v : E | ε < ‖v‖} μ := by
      rw [IntegrableOn, ← hpre]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).2 hint
    exact htr_int.integrable_indicator hmeas_set
  rw [← integral_indicator hmeas_set, integral_eq_integral_toSphere_integral_Ioi G hG_int]
  -- Step 3: Cancel the radial Jacobian `r ^ (n - 1)` against the kernel's `‖v‖ ^ (-n)` factor.
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have hθ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.1 θ.property
  have hdim_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hrad : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • G (r • θ.val))
      ((Ioi ε).indicator fun r ↦
        Ω θ.val * (F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹))
      (Ioi (0 : ℝ)) := fun r hr ↦ by
    have hnorm : ‖r • θ.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
    simp only [G, indicator, mem_ofPred_eq, mem_Ioi, hnorm]
    split_ifs with hεr
    · rw [methodOfRotationsKernel_sub_smul h Ω F x hθ hr, Complex.real_smul]
      have hpow : (r ^ (Module.finrank ℝ E - 1) : ℝ) * (r ^ Module.finrank ℝ E)⁻¹ = r⁻¹ := by
        conv_lhs => rw [(Nat.sub_add_cancel hdim_pos).symm, pow_succ]
        rw [Nat.add_sub_cancel]; field_simp [hr.ne']
      calc ((r ^ (Module.finrank ℝ E - 1) : ℝ) : ℂ) *
            (Ω θ.val * F ((h x - h (x - r • θ.val)) / r) *
              ((r ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ * f (x - r • θ.val))
          = Ω θ.val * (F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) *
              (((r ^ (Module.finrank ℝ E - 1) : ℝ) *
                (r ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ)) := by push_cast; ring
        _ = Ω θ.val * (F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹) := by
              rw [hpow, Complex.ofReal_inv]
    · simp
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioi hrad, setIntegral_indicator measurableSet_Ioi]
  have hinter : Ioi (0 : ℝ) ∩ Ioi ε = Ioi ε := by
    ext r; simp only [mem_inter_iff, mem_Ioi, and_iff_right_iff_imp]; exact fun h ↦ hε.trans h
  rw [hinter, integral_const_mul]

/-- **Calderón–Zygmund method of rotations (polar coordinates + antipodal symmetrization).**
If `(Ω, F)` has opposite parity (`Ω (-θ) * F (-w) = -(Ω θ * F w)`), then for every `ε > 0` and
`x : E`, the truncated `n`-dimensional singular integral over `{y | ε < ‖x - y‖}` equals half the
spherical average of the 1-dimensional directional singular integrals over `{s : ℝ | ε < |s|}`. -/
theorem methodOfRotations_polar_symmetrized (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : E → ℂ} {F : ℝ → ℂ}
    (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w))
    (h : E → ℝ) (f : E → ℂ) (x : E) {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun y ↦ methodOfRotationsKernel h Ω F x y * f y)
      {y : E | ε < ‖x - y‖} μ)
    (hint_line : ∀ θ : sphere (0 : E) 1,
      IntegrableOn (fun s : ℝ ↦
        Ω θ.val * F ((h x - h (x - s • θ.val)) / s) * f (x - s • θ.val) * (s : ℂ)⁻¹)
        {s : ℝ | ε < |s|} volume)
    (hint_sph : Integrable (fun θ : sphere (0 : E) 1 ↦
      Ω θ.val * ∫ r in Ioi ε,
        F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹) μ.toSphere) :
    ∫ y in {y : E | ε < ‖x - y‖}, methodOfRotationsKernel h Ω F x y * f y ∂μ =
      (2 : ℂ)⁻¹ * ∫ θ : sphere (0 : E) 1,
        Ω θ.val * (∫ s in {s : ℝ | ε < |s|},
          F ((h x - h (x - s • θ.val)) / s) * f (x - s • θ.val) * (s : ℂ)⁻¹) ∂μ.toSphere := by
  let I_pos : sphere (0 : E) 1 → ℂ := fun θ ↦
    Ω θ.val * ∫ r in Ioi ε,
      F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹
  have h1 : ∫ y in {y : E | ε < ‖x - y‖}, methodOfRotationsKernel h Ω F x y * f y ∂μ =
      ∫ θ, I_pos θ ∂μ.toSphere := methodOfRotations_polar μ h Ω F f x hε hint
  -- Antipodal invariance of `μ.toSphere` gives `∫ I_pos = (1/2) ∫ (I_pos θ + I_pos (-θ))`.
  have hmp : MeasurePreserving (fun θ : sphere (0 : E) 1 ↦ -θ) μ.toSphere μ.toSphere :=
    Measure.measurePreserving_neg μ.toSphere
  have h2 : ∫ θ, I_pos (-θ) ∂μ.toSphere = ∫ θ, I_pos θ ∂μ.toSphere :=
    hmp.integral_comp (Homeomorph.neg (sphere (0 : E) 1)).measurableEmbedding I_pos
  have hint_neg : Integrable (fun θ ↦ I_pos (-θ)) μ.toSphere :=
    (hmp.integrable_comp_emb (Homeomorph.neg (sphere (0 : E) 1)).measurableEmbedding).2 hint_sph
  have hsum : ∫ θ, I_pos θ ∂μ.toSphere =
      (2 : ℂ)⁻¹ * ∫ θ, (I_pos θ + I_pos (-θ)) ∂μ.toSphere := by
    rw [integral_add hint_sph hint_neg, h2]
    ring
  rw [h1, hsum]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  set g : ℝ → ℂ := fun s ↦
    Ω θ.val * F ((h x - h (x - s • θ.val)) / s) * f (x - s • θ.val) * (s : ℂ)⁻¹
  have hg_pos : IntegrableOn g (Ioi ε) volume :=
    (hint_line θ).mono_set fun s hs ↦ by
      simp only [mem_ofPred_eq, mem_Ioi] at hs ⊢
      exact hs.trans_le (le_abs_self s)
  have hg_neg : IntegrableOn g (Iio (-ε)) volume :=
    (hint_line θ).mono_set fun s hs ↦ by
      simp only [mem_ofPred_eq, mem_Iio] at hs ⊢
      rw [abs_of_neg (by linarith)]; linarith
  -- Combine the `(θ, r > ε)` and `(-θ, r > ε)` rays via the opposite-parity identity.
  have hpos_eq : I_pos θ = ∫ r in Ioi ε, g r := by
    simp only [I_pos, g, ← integral_const_mul, mul_assoc]
  have hneg_eq : I_pos (-θ) = ∫ r in Ioi ε, g (-r) := by
    simp only [I_pos, coe_neg_sphere, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hp := methodOfRotations_parity hpar h x θ.val r
    have hpt : x - r • (-θ.val) = x - (-r) • θ.val := by simp [smul_neg, neg_smul]
    calc Ω (-θ.val) * (F ((h x - h (x - r • (-θ.val))) / r) * f (x - r • (-θ.val)) * (r : ℂ)⁻¹)
        = (Ω (-θ.val) * F ((h x - h (x - r • (-θ.val))) / r) * (r : ℂ)⁻¹) *
            f (x - r • (-θ.val)) := by ring
      _ = (Ω θ.val * F ((h x - h (x - (-r) • θ.val)) / (-r)) * ((-r : ℝ) : ℂ)⁻¹) *
            f (x - (-r) • θ.val) := by rw [hp, hpt]
      _ = g (-r) := by simp only [g]; ring
  rw [hpos_eq, hneg_eq, integral_Ioi_add_neg hε.le hg_pos hg_neg]
  simp only [g, ← integral_const_mul, mul_assoc]

end PolarAndSymmetrization

section L2Minkowski

/-- **`L²` Minkowski integral bound for spherical averages** (method-of-rotations transfer).
If a family of directional operators `T θ : X → ℂ` satisfies the uniform `L²(μ)` bound
`∫⁻ x, ‖T θ x‖ₑ ^ 2 ∂μ ≤ C ^ 2` for every `θ`, then the spherical average
`A x = (1 / 2) * ∫ θ, Ω θ * T θ x ∂ν` satisfies
`∫⁻ x, ‖A x‖ₑ ^ 2 ∂μ ≤ (1 / 4) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) ^ 2 * C ^ 2`. -/
theorem lintegral_eNorm_sphericalAverage_sq_le {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X} {ν : Measure Θ}
    [SigmaFinite μ] [SigmaFinite ν] {Ω : Θ → ℂ} {T : Θ → X → ℂ} {C : ℝ≥0∞}
    (hΩ : Measurable Ω) (hT : Measurable (Function.uncurry T))
    (hC : ∀ θ, ∫⁻ x, ‖T θ x‖ₑ ^ 2 ∂μ ≤ C ^ 2) :
    ∫⁻ x, ‖(2 : ℂ)⁻¹ * ∫ θ, Ω θ * T θ x ∂ν‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) ^ 2 * C ^ 2 := by
  -- Apply Minkowski's integral inequality in `L²(μ)` to `F x θ = 2⁻¹ * (Ω θ * T θ x)`.
  let F : X → Θ → ℂ := fun x θ ↦ (2 : ℂ)⁻¹ * (Ω θ * T θ x)
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) :=
    (measurable_const.mul ((hΩ.comp measurable_snd).mul
      (hT.comp measurable_swap))).aestronglyMeasurable
  have hmink := eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF one_le_two ENNReal.ofNat_ne_top
  have h12 : (1 : ℝ) / (2 : ℝ≥0∞).toReal = 2⁻¹ := by norm_num
  have hA_eq (x : X) : (2 : ℂ)⁻¹ * ∫ θ, Ω θ * T θ x ∂ν = ∫ θ, F x θ ∂ν :=
    (integral_const_mul (2 : ℂ)⁻¹ _).symm
  have hF_int : AEStronglyMeasurable (fun x ↦ ∫ θ, F x θ ∂ν) μ := hF.integral_prod_right'
  have hlhs : eLpNorm (fun x ↦ ∫ θ, F x θ ∂ν) 2 μ ^ 2 =
      ∫⁻ x, ‖(2 : ℂ)⁻¹ * ∫ θ, Ω θ * T θ x ∂ν‖ₑ ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF_int,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul, h12,
      inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    simp_rw [hA_eq, ENNReal.toReal_ofNat, ENNReal.rpow_two]
  -- Bound each directional slice `eLpNorm (F · θ) 2 μ` uniformly via `hC θ`.
  have hθ_le (θ : Θ) : eLpNorm (fun x ↦ F x θ) 2 μ ≤ ENNReal.ofReal (2⁻¹) * ‖Ω θ‖ₑ * C := by
    have hTθ : Measurable (T θ) := hT.comp (measurable_const.prodMk measurable_id)
    have hsmul : (fun x ↦ F x θ) = ((2 : ℂ)⁻¹ * Ω θ) • T θ := by
      ext x; simp [F, mul_assoc]
    have h2 : ‖(2 : ℂ)⁻¹‖ₑ = ENNReal.ofReal (2⁻¹) := by rw [← ofReal_norm]; norm_num
    rw [hsmul, eLpNorm_const_smul, eNorm_mul, h2]
    gcongr
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hTθ.aestronglyMeasurable, h12]
    calc (∫⁻ x, ‖T θ x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (2 : ℝ)⁻¹
        ≤ (C ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
          gcongr
          simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hC θ
      _ = C := by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
  calc ∫⁻ x, ‖(2 : ℂ)⁻¹ * ∫ θ, Ω θ * T θ x ∂ν‖ₑ ^ 2 ∂μ
      = eLpNorm (fun x ↦ ∫ θ, F x θ ∂ν) 2 μ ^ 2 := hlhs.symm
    _ ≤ (∫⁻ θ, eLpNorm (fun x ↦ F x θ) 2 μ ∂ν) ^ 2 := pow_le_pow_left hmink 2
    _ ≤ (∫⁻ θ, ENNReal.ofReal (2⁻¹) * ‖Ω θ‖ₑ * C ∂ν) ^ 2 :=
        pow_le_pow_left (lintegral_mono hθ_le) 2
    _ = (ENNReal.ofReal (2⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) * C) ^ 2 := by
        rw [lintegral_mul_const _ (hΩ.eNorm.const_mul _),
          lintegral_const_mul _ hΩ.eNorm]
    _ = ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) ^ 2 * C ^ 2 := by
        rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow (by positivity)]
        norm_num

end L2Minkowski

end TauCeti
