/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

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
coordinates via `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd` and
symmetrizing under the antipodal map `θ ↦ -θ` (which preserves `μ.toSphere`) decomposes the
truncated `n`-dimensional singular integral as a spherical average of 1-dimensional directional
singular integrals:

`∫ y in {y | ε < ‖x - y‖}, K x y * f y ∂μ =
  (1 / 2) * ∫ θ, Ω θ * (∫ s in {s | ε < |s|},
    F ((h x - h (x - s • θ)) / s) * f (x - s • θ) * s⁻¹) ∂μ.toSphere`.

Consequently, Minkowski's integral inequality in `L²` reduces `L²(μ)` boundedness of the
`n`-dimensional operator to uniform `L²` bounds on the 1-dimensional line operators.
Specializing to `Ω θ = θ j` (odd) and `F q = (1 + q²) ^ (-(n + 1) / 2)` (even) recovers the
Riesz / double-layer potential kernel on Lipschitz graphs in `ℝ^{n+1}` (Calderón–Zygmund, 1956;
Coifman–McIntosh–Meyer, 1982).

## Main declarations

* `TauCeti.methodOfRotationsKernel`: the `n`-dimensional kernel
  `Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) * (‖x - y‖ ^ n)⁻¹`.
* `TauCeti.methodOfRotationsKernel_riesz_doubleLayer`: specialization to the Riesz / double-layer
  potential kernel `(x j - y j) * (‖x - y‖² + (h x - h y)²) ^ (-(n + 1) / 2)`.
* `TauCeti.measurePreserving_antipodal_toSphere`: the antipodal map `θ ↦ -θ` preserves `μ.toSphere`.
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
open scoped ENNReal NNReal Pointwise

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

section Antipodal

/-- The antipodal involution `θ ↦ -θ` on the unit sphere `sphere (0 : E) 1`. -/
def antipodalSphere (E : Type*) [NormedAddCommGroup E] :
    sphere (0 : E) 1 → sphere (0 : E) 1 :=
  fun θ ↦ ⟨-θ.val, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using θ.property⟩

@[simp]
theorem antipodalSphere_val {E : Type*} [NormedAddCommGroup E] (θ : sphere (0 : E) 1) :
    (antipodalSphere E θ).val = -θ.val := by
  unfold antipodalSphere; rfl

@[simp]
theorem antipodalSphere_antipodalSphere {E : Type*} [NormedAddCommGroup E] (θ : sphere (0 : E) 1) :
    antipodalSphere E (antipodalSphere E θ) = θ :=
  Subtype.ext (by simp)

/-- The antipodal map on the unit sphere as a homeomorphism. -/
def antipodalSphereHomeomorph (E : Type*) [NormedAddCommGroup E] :
    sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun := antipodalSphere E
  invFun := antipodalSphere E
  left_inv := antipodalSphere_antipodalSphere
  right_inv := antipodalSphere_antipodalSphere
  continuous_toFun := (continuous_neg.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_neg.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem antipodalSphereHomeomorph_apply {E : Type*} [NormedAddCommGroup E] (θ : sphere (0 : E) 1) :
    antipodalSphereHomeomorph E θ = antipodalSphere E θ := by
  rfl

/-- The antipodal involution on the unit sphere is measurable. -/
theorem measurable_antipodalSphere {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] : Measurable (antipodalSphere E) :=
  (antipodalSphereHomeomorph E).continuous.measurable

end Antipodal

section PolarAndSymmetrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
/-- **Antipodal invariance of the spherical measure `μ.toSphere`**: for any additive Haar measure
`μ` on `E`, the antipodal map `θ ↦ -θ` preserves `μ.toSphere`. -/
theorem measurePreserving_antipodal_toSphere (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving (antipodalSphere E) μ.toSphere μ.toSphere := by
  refine ⟨measurable_antipodalSphere, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_antipodalSphere hs,
    μ.toSphere_apply' (measurable_antipodalSphere hs), μ.toSphere_apply' hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E) 1 → E) '' (antipodalSphere E ⁻¹' s)) =
      -(Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E) 1 → E) '' s)) := by
    ext x
    simp only [Set.mem_neg, Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨r, hr, -θ.val, ⟨antipodalSphere E θ, hθ, rfl⟩, by simp [smul_neg]⟩
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, hx⟩
      refine ⟨r, hr, -θ.val, ⟨antipodalSphere E θ, ?_, rfl⟩, ?_⟩
      · simpa [antipodalSphere_antipodalSphere] using hθ
      · rw [smul_neg, hx, neg_neg]
  rw [hset, Measure.measure_neg]

private theorem integral_Ioi_add_neg {g : ℝ → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg_pos : IntegrableOn g (Ioi ε) volume) (hg_neg : IntegrableOn g (Iio (-ε)) volume) :
    (∫ r in Ioi ε, g r) + (∫ r in Ioi ε, g (-r)) = ∫ s in {s : ℝ | ε < |s|}, g s := by
  have hneg : ∫ r in Ioi ε, g (-r) = ∫ s in Iio (-ε), g s := by
    have hmp : MeasurePreserving (fun r : ℝ ↦ -r) volume volume := Measure.measurePreserving_neg _
    have hpre : (fun r : ℝ ↦ -r) ⁻¹' Iio (-ε) = Ioi ε := by ext r; simp
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding g (Iio (-ε))
  have hunion : {s : ℝ | ε < |s|} = Ioi ε ∪ Iio (-ε) := by
    ext s; simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi ε) (Iio (-ε)) :=
    Set.disjoint_left.2 fun s hs1 hs2 ↦ by linarith [mem_Ioi.1 hs1, mem_Iio.1 hs2]
  rw [hneg, hunion, setIntegral_union hdisj measurableSet_Iio hg_pos hg_neg]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem methodOfRotations_radial_integral (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ)
    (f : E → ℂ) (x : E) {ε : ℝ} (hε : 0 < ε) (θ : sphere (0 : E) 1) :
    ∫ r : Ioi (0 : ℝ),
        ({v : E | ε < ‖v‖}).indicator
          (fun v ↦ methodOfRotationsKernel h Ω F x (x - v) * f (x - v))
          ((homeomorphUnitSphereProd E).symm (θ, r)).val
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) =
      Ω θ.val * ∫ r in Ioi ε,
        F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹ := by
  -- Unfold the radial density r^(n-1) and cancel it against the kernel's |v|^(-n) factor.
  have hdim_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hdens_meas : Measurable fun r : Ioi (0 : ℝ) ↦
      ENNReal.ofReal (r.val ^ (Module.finrank ℝ E - 1)) :=
    (measurable_subtypeVal.pow_const _).ennreal_ofReal
  have hdens_lt : ∀ᵐ r : Ioi (0 : ℝ) ∂(volume.comap Subtype.val),
      ENNReal.ofReal (r.val ^ (Module.finrank ℝ E - 1)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  have hrad_eq : ∀ r : Ioi (0 : ℝ),
      (ENNReal.ofReal (r.val ^ (Module.finrank ℝ E - 1))).toReal •
        ({v : E | ε < ‖v‖}).indicator
          (fun v ↦ methodOfRotationsKernel h Ω F x (x - v) * f (x - v))
          ((homeomorphUnitSphereProd E).symm (θ, r)).val =
        (Ioi ε).indicator (fun r ↦
          Ω θ.val * (F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹)) r.val := by
    intro r
    have hr : 0 < r.val := r.property
    have hθ : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.1 θ.property
    have hsymm : ((homeomorphUnitSphereProd E).symm (θ, r)).val = r.val • θ.val := rfl
    have hnorm : ‖r.val • θ.val‖ = r.val := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
    simp only [hsymm, indicator, mem_ofPred_eq, mem_Ioi, hnorm]
    split_ifs with hεr
    · rw [ENNReal.toReal_ofReal (by positivity), methodOfRotationsKernel_sub_smul h Ω F x hθ hr,
        Complex.real_smul]
      have hpow : (r.val ^ (Module.finrank ℝ E - 1) : ℝ) * (r.val ^ Module.finrank ℝ E)⁻¹ =
          r.val⁻¹ := by
        have hsub : Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 :=
          (Nat.sub_add_cancel hdim_pos).symm
        conv_lhs => rw [hsub, pow_succ]
        rw [Nat.add_sub_cancel]; field_simp [hr.ne']
      calc ((r.val ^ (Module.finrank ℝ E - 1) : ℝ) : ℂ) *
            (Ω θ.val * F ((h x - h (x - r.val • θ.val)) / r.val) *
              ((r.val ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ * f (x - r.val • θ.val))
          = Ω θ.val * (F ((h x - h (x - r.val • θ.val)) / r.val) * f (x - r.val • θ.val) *
              (((r.val ^ (Module.finrank ℝ E - 1) : ℝ) *
                (r.val ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ)) := by push_cast; ring
        _ = Ω θ.val * (F ((h x - h (x - r.val • θ.val)) / r.val) * f (x - r.val • θ.val) *
              (r.val : ℂ)⁻¹) := by rw [hpow, Complex.ofReal_inv]
    · simp
  simp_rw [hrad_eq]
  rw [integral_subtype_comap measurableSet_Ioi, setIntegral_indicator measurableSet_Ioi]
  have hinter : Ioi (0 : ℝ) ∩ Ioi ε = Ioi ε := by
    ext r; simp only [mem_inter_iff, mem_Ioi, and_iff_right_iff_imp]; exact fun h ↦ hε.trans h
  rw [hinter, integral_const_mul]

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
  have htr : ∫ y in {y : E | ε < ‖x - y‖}, methodOfRotationsKernel h Ω F x y * f y ∂μ =
      ∫ v in {v : E | ε < ‖v‖}, methodOfRotationsKernel h Ω F x (x - v) * f (x - v) ∂μ := by
    have hmp := Measure.measurePreserving_sub_left μ x
    have hpre : (fun v ↦ x - v) ⁻¹' {y : E | ε < ‖x - y‖} = {v : E | ε < ‖v‖} := by ext v; simp
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
      (fun y ↦ methodOfRotationsKernel h Ω F x y * f y) {y : E | ε < ‖x - y‖}).symm
  rw [htr]
  -- Step 2: Restrict to `{0}ᶜ` and apply `μ.measurePreserving_homeomorphUnitSphereProd`.
  set G : E → ℂ := ({v : E | ε < ‖v‖}).indicator
    (fun v ↦ methodOfRotationsKernel h Ω F x (x - v) * f (x - v))
  have hG_int : Integrable G μ := by
    have htr_int : IntegrableOn (fun v ↦ methodOfRotationsKernel h Ω F x (x - v) * f (x - v))
        {v : E | ε < ‖v‖} μ := by
      have hmp := Measure.measurePreserving_sub_left μ x
      have hpre : (fun v ↦ x - v) ⁻¹' {y : E | ε < ‖x - y‖} = {v : E | ε < ‖v‖} := by ext v; simp
      rw [IntegrableOn, ← hpre]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).2 hint
    exact htr_int.integrable_indicator (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmeas_set : MeasurableSet {v : E | ε < ‖v‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integral_indicator hmeas_set]
  have hcompl : ∫ v, G v ∂μ = ∫ v in ({(0 : E)}ᶜ : Set E), G v ∂μ := by
    rw [restrict_compl_singleton (μ := μ) (0 : E)]
  rw [hcompl, ← integral_subtype_comap (measurableSet_singleton (0 : E)).compl G]
  have hmp_sph := μ.measurePreserving_homeomorphUnitSphereProd
  set H : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℂ :=
    fun p ↦ G ((homeomorphUnitSphereProd E).symm p).val
  have hH_eq : (G ∘ Subtype.val) = H ∘ homeomorphUnitSphereProd E := by
    ext v
    simp only [Function.comp_apply, H, Homeomorph.symm_apply_apply]
  have hH_int : Integrable H (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    have hG_comap :
        Integrable (G ∘ (Subtype.val : ({(0 : E)}ᶜ : Set E) → E)) (μ.comap Subtype.val) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).1
        hG_int.integrableOn
    rw [hH_eq] at hG_comap
    exact (hmp_sph.integrable_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding).1 hG_comap
  have hpolar : ∫ v : ({(0 : E)}ᶜ : Set E), G v.val ∂(μ.comap Subtype.val) =
      ∫ p, H p ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    have hcomp := hmp_sph.integral_comp (homeomorphUnitSphereProd E).measurableEmbedding H
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    exact congrArg (fun f ↦ f v) hH_eq
  rw [hpolar, integral_prod H hH_int]
  -- Step 3: Evaluate the inner radial integral over `volumeIoiPow (dim E - 1)`.
  exact integral_congr_ae (ae_of_all _ fun θ ↦ methodOfRotations_radial_integral h Ω F f x hε θ)

/-- **Calderón–Zygmund method of rotations (polar coordinates + antipodal symmetrization).**
If `(Ω, F)` has opposite parity (`Ω (-θ) * F (-w) = -(Ω θ * F w)`), then for every `ε > 0` and
`x : E`, the truncated `n`-dimensional singular integral equals half the spherical average of
the 1-dimensional directional singular integrals over `{s : ℝ | ε < |s|}`. -/
theorem methodOfRotations_polar_symmetrized (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : E → ℝ) {Ω : E → ℂ} {F : ℝ → ℂ}
    (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w))
    (f : E → ℂ) (x : E) {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun y ↦ methodOfRotationsKernel h Ω F x y * f y)
      {y : E | ε < ‖x - y‖} μ)
    (hint_line : ∀ θ : sphere (0 : E) 1,
      IntegrableOn (fun s : ℝ ↦
        Ω θ.val * F ((h x - h (x - s • θ.val)) / s) * f (x - s • θ.val) * (s : ℂ)⁻¹)
        {s : ℝ | ε < |s|} volume)
    (hint_sph : Integrable (fun θ : sphere (0 : E) 1 ↦
        Ω θ.val * (∫ r in Ioi ε,
          F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹)) μ.toSphere) :
    ∫ y in {y : E | ε < ‖x - y‖}, methodOfRotationsKernel h Ω F x y * f y ∂μ =
      (2 : ℂ)⁻¹ * ∫ θ : sphere (0 : E) 1,
        Ω θ.val * (∫ s in {s : ℝ | ε < |s|},
          F ((h x - h (x - s • θ.val)) / s) * f (x - s • θ.val) * (s : ℂ)⁻¹) ∂μ.toSphere := by
  set I_pos : sphere (0 : E) 1 → ℂ := fun θ ↦
    Ω θ.val * (∫ r in Ioi ε,
      F ((h x - h (x - r • θ.val)) / r) * f (x - r • θ.val) * (r : ℂ)⁻¹)
  have h1 : ∫ y in {y : E | ε < ‖x - y‖}, methodOfRotationsKernel h Ω F x y * f y ∂μ =
      ∫ θ, I_pos θ ∂μ.toSphere :=
    methodOfRotations_polar μ h Ω F f x hε hint
  -- Symmetrize over `θ` and `-θ` using antipodal invariance of `μ.toSphere`.
  have hmp := measurePreserving_antipodal_toSphere μ
  have hemb := (antipodalSphereHomeomorph E).measurableEmbedding
  have h2 : ∫ θ, I_pos (antipodalSphere E θ) ∂μ.toSphere = ∫ θ, I_pos θ ∂μ.toSphere :=
    hmp.integral_comp hemb I_pos
  have hint_neg : Integrable (fun θ ↦ I_pos (antipodalSphere E θ)) μ.toSphere :=
    (hmp.integrable_comp_emb hemb).2 hint_sph
  have hsum : ∫ θ, I_pos θ ∂μ.toSphere =
      (2 : ℂ)⁻¹ * ∫ θ, (I_pos θ + I_pos (antipodalSphere E θ)) ∂μ.toSphere := by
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
  have hneg_eq : I_pos (antipodalSphere E θ) = ∫ r in Ioi ε, g (-r) := by
    simp only [I_pos, antipodalSphere_val, ← integral_const_mul]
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

/-- **Minkowski's integral inequality in `L²` for spherical averages.**
Let `(X, μ)` and `(S, ν)` be `σ`-finite measure spaces, `Ω : S → ℂ`, and `T : S → X → ℂ`
be a jointly measurable family of functions such that
`∫⁻ x, ‖T θ x‖ₑ ^ 2 ∂μ ≤ C ^ 2` uniformly in `θ`. Then for
`A x = (2 : ℂ)⁻¹ * ∫ θ, Ω θ * T θ x ∂ν`,
`∫⁻ x, ‖A x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) ^ 2 * C ^ 2`. -/
private theorem eNorm_sphericalAverage_sq_le {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {Ω g : S → ℂ} (hΩ : Measurable Ω) (hg : Measurable g) :
    ‖(2 : ℂ)⁻¹ * ∫ θ, Ω θ * g θ ∂ν‖ₑ ^ 2 ≤
      ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) * (∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ^ 2 ∂ν) := by
  have hnorm : ‖(2 : ℂ)⁻¹ * ∫ θ, Ω θ * g θ ∂ν‖ₑ ≤
      ENNReal.ofReal (2⁻¹) * ∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ∂ν := by
    rw [eNorm_mul]
    have hhalf : ‖(2 : ℂ)⁻¹‖ₑ = ENNReal.ofReal (2⁻¹) := by
      rw [eNorm_eq_nnNorm, nnNorm_inv, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp
    rw [hhalf]
    gcongr
    calc ‖∫ θ, Ω θ * g θ ∂ν‖ₑ ≤ ∫⁻ θ, ‖Ω θ * g θ‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ∂ν := by simp_rw [eNorm_mul]
  -- Apply Cauchy–Schwarz with weight `‖Ω θ‖ₑ`.
  have hcs : (∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ∂ν) ^ 2 ≤
      (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) * (∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ^ 2 ∂ν) := by
    have h1 : (∫⁻ θ, (‖Ω θ‖ₑ ^ ((2 : ℝ)⁻¹)) * (‖Ω θ‖ₑ ^ ((2 : ℝ)⁻¹) * ‖g θ‖ₑ) ∂ν) ≤
        (∫⁻ θ, (‖Ω θ‖ₑ ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) *
        (∫⁻ θ, (‖Ω θ‖ₑ ^ ((2 : ℝ)⁻¹) * ‖g θ‖ₑ) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
      simpa only [Pi.mul_apply] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
          (hΩ.eNorm.aemeasurable.pow_const ((2 : ℝ)⁻¹))
          ((hΩ.eNorm.aemeasurable.pow_const ((2 : ℝ)⁻¹)).mul hg.eNorm.aemeasurable)
    have hsplit : ∀ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ =
        (‖Ω θ‖ₑ ^ ((2 : ℝ)⁻¹)) * (‖Ω θ‖ₑ ^ ((2 : ℝ)⁻¹) * ‖g θ‖ₑ) := fun θ ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]; norm_num
    simp_rw [← hsplit] at h1
    have h2 := pow_le_pow_left h1 2
    rw [mul_pow] at h2
    have hsq (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have hpow2 (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ 2 := by rw [← ENNReal.rpow_natCast]; norm_num
    rw [hsq, hsq] at h2
    refine h2.trans_eq ?_
    congr 1
    · exact lintegral_congr fun θ ↦ by rw [← ENNReal.rpow_mul]; norm_num
    · exact lintegral_congr fun θ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, hpow2]; norm_num
  calc ‖(2 : ℂ)⁻¹ * ∫ θ, Ω θ * g θ ∂ν‖ₑ ^ 2
      ≤ (ENNReal.ofReal (2⁻¹) * ∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ∂ν) ^ 2 := pow_le_pow_left hnorm 2
    _ = ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ∂ν) ^ 2 := by
        rw [mul_pow, sq, ← ENNReal.ofReal_mul (by positivity)]; norm_num
    _ ≤ ENNReal.ofReal (4⁻¹) *
          ((∫⁻ θ, ‖Ω θ‖ₑ ∂ν) * (∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ^ 2 ∂ν)) := by gcongr
    _ = ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) *
          (∫⁻ θ, ‖Ω θ‖ₑ * ‖g θ‖ₑ ^ 2 ∂ν) := (mul_assoc _ _ _).symm

/-- **`L²` Minkowski bound for spherical averages.** If every slice `T θ` has `‖T θ‖²_{L²(μ)} ≤ C²`,
then the averaged operator `x ↦ 2⁻¹ * ∫ θ, Ω θ * T θ x ∂ν` satisfies
`‖·‖²_{L²(μ)} ≤ 4⁻¹ * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν)² * C²`. -/
theorem lintegral_eNorm_sphericalAverage_sq_le {X S : Type*}
    [MeasurableSpace X] [MeasurableSpace S] {μ : Measure X} {ν : Measure S}
    [SigmaFinite μ] [SigmaFinite ν]
    {Ω : S → ℂ} {T : S → X → ℂ}
    (hΩ : Measurable Ω) (hT : Measurable (Function.uncurry T))
    {C : ℝ≥0∞} (hC : ∀ θ, ∫⁻ x, ‖T θ x‖ₑ ^ 2 ∂μ ≤ C ^ 2) :
    ∫⁻ x, ‖(2 : ℂ)⁻¹ * ∫ θ, Ω θ * T θ x ∂ν‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) ^ 2 * C ^ 2 := by
  have hpoint (x : X) := eNorm_sphericalAverage_sq_le (ν := ν) hΩ
    (hT.comp (measurable_id.prodMk (measurable_const (a := x))))
  calc ∫⁻ x, ‖(2 : ℂ)⁻¹ * ∫ θ, Ω θ * T θ x ∂ν‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) *
          (∫⁻ θ, ‖Ω θ‖ₑ * ‖T θ x‖ₑ ^ 2 ∂ν) ∂μ := lintegral_mono hpoint
    _ = ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) *
          ∫⁻ x, ∫⁻ θ, ‖Ω θ‖ₑ * ‖T θ x‖ₑ ^ 2 ∂ν ∂μ := lintegral_const_mul _ (by
            exact (Measurable.lintegral_prod_left'
              ((hΩ.eNorm.comp measurable_fst).mul (hT.eNorm.pow_const 2))))
    _ = ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) *
          ∫⁻ θ, ∫⁻ x, ‖Ω θ‖ₑ * ‖T θ x‖ₑ ^ 2 ∂μ ∂ν := by
        rw [lintegral_lintegral_swap ((hΩ.eNorm.comp measurable_snd).mul
          ((hT.comp measurable_swap).eNorm.pow_const 2)).aemeasurable]
    _ = ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) *
          ∫⁻ θ, ‖Ω θ‖ₑ * ∫⁻ x, ‖T θ x‖ₑ ^ 2 ∂μ ∂ν := by
        congr 1; refine lintegral_congr fun θ ↦ lintegral_const_mul _ ?_
        exact (hT.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2
    _ ≤ ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) *
          ∫⁻ θ, ‖Ω θ‖ₑ * C ^ 2 ∂ν := by
        gcongr with θ; exact hC θ
    _ = ENNReal.ofReal (4⁻¹) * (∫⁻ θ, ‖Ω θ‖ₑ ∂ν) ^ 2 * C ^ 2 := by
        rw [lintegral_mul_const _ hΩ.eNorm, sq]; ring

end L2Minkowski

end TauCeti
