/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Coordinates
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.SqAdd
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.SpecialFunctions.Arcosh
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The invariant volume of the hyperboloid model

On `ℍⁿ = {x ∈ ℝⁿ⁺¹ : [x, x] = 1, x₀ > 0}`, with the chart `y ↦ (√(1 + |y|²), y)` over `ℝⁿ`, the
Riemannian volume is `dm = dy / √(1 + |y|²)`. It is defined here by this formula, as a measure on
`ℝⁿ⁺¹` carried by `ℍⁿ`; the identification with the volume of a Riemannian metric is not part of
this file. The measure is invariant under `SO₀(n, 1)`, and is computed in polar and in
horospherical coordinates.

## Main definitions

* `TauCeti.RealHyperbolic.hyperbolicMeasure`: the volume of `ℍⁿ`.

## Main results

* `TauCeti.RealHyperbolic.lintegral_hyperbolicMeasure`: the integral in the chart.
* `TauCeti.RealHyperbolic.map_hyperbolicMeasure`: invariance under `SO₀(n, 1)`, also as an
  instance of `MeasureTheory.SMulInvariantMeasure`.
* `TauCeti.RealHyperbolic.lintegral_hyperbolicMeasure_polar`: `dm = sinhⁿ⁻¹ t dt du` at the point
  `(cosh t, sinh t • u)`, for `n ≠ 0`.
* `TauCeti.RealHyperbolic.lintegral_hyperbolicMeasure_radial`,
  `TauCeti.RealHyperbolic.map_arcosh_hyperbolicMeasure`,
  `TauCeti.RealHyperbolic.integral_hyperbolicMeasure_radial`: integrals of functions of the
  distance from the base point.
* `TauCeti.RealHyperbolic.lintegral_hyperbolicMeasure_horospherical`: the integral in
  horospherical coordinates on `ℍⁿ⁺¹`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, §11.2, (11.2.13), p. 400.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  §9.1.5, (16)–(18), p. 13, and §9.1.9, (8′), (11), pp. 22–23.

The statements and the method are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), files `SFVK/RankOne/Hyperbolic.lean`,
`SFVK/RankOne/LorentzInvariance.lean` and `SFVK/RankOne/Horospherical.lean`.
-/

public section

noncomputable section

open Function MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace TauCeti.RealHyperbolic

variable {n : ℕ}

/-! ### The chart and the measure -/

/-- The Riemannian volume of `ℍⁿ`, as a measure on `ℝⁿ⁺¹`: the image of `dy / √(1 + |y|²)` under
the chart `hyperboloidChart n`. -/
def hyperbolicMeasure (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  ((volume : Measure (Fin n → ℝ)).withDensity fun y ↦
    ENNReal.ofReal (√(1 + ∑ i, y i ^ 2))⁻¹).map (hyperboloidChart n)

/-- The defining formula of `hyperbolicMeasure`. -/
theorem hyperbolicMeasure_def (n : ℕ) :
    hyperbolicMeasure n = ((volume : Measure (Fin n → ℝ)).withDensity fun y ↦
      ENNReal.ofReal (√(1 + ∑ i, y i ^ 2))⁻¹).map (hyperboloidChart n) :=
  (rfl)

/-- The hyperbolic volume of `ℍⁿ` is finite on compact subsets of `ℝⁿ⁺¹`. -/
instance (n : ℕ) : IsFiniteMeasureOnCompacts (hyperbolicMeasure n) := by
  rw [hyperbolicMeasure_def]
  have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := (volume : Measure (Fin n → ℝ)))
    (f := fun y ↦ (√(1 + ∑ i, y i ^ 2))⁻¹) (by fun_prop (disch := intros; positivity))
  exact Measure.isFiniteMeasureOnCompacts_map_of_isProperMap _
    (isClosedEmbedding_hyperboloidChart n).isProperMap

/-- The Bochner integral over the hyperboloid in spatial coordinates. -/
theorem integral_hyperbolicMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : (Fin (n + 1) → ℝ) → E) :
    ∫ x, f x ∂hyperbolicMeasure n =
      ∫ y : Fin n → ℝ, (√(1 + ∑ i, y i ^ 2))⁻¹ • f (hyperboloidChart n y) := by
  rw [hyperbolicMeasure_def,
    (isClosedEmbedding_hyperboloidChart n).measurableEmbedding.integral_map,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (Measurable.aemeasurable (by fun_prop))
      (.of_forall fun _ ↦ by positivity)]

/-- The integral over `ℍⁿ` in the chart. The function need not be measurable. -/
theorem lintegral_hyperbolicMeasure (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x, f x ∂hyperbolicMeasure n =
      ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (√(1 + ∑ i, y i ^ 2))⁻¹ * f (hyperboloidChart n y) := by
  rw [hyperbolicMeasure_def,
    (isClosedEmbedding_hyperboloidChart n).measurableEmbedding.lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- The measure `hyperbolicMeasure n` is carried by `ℍⁿ`. -/
theorem ae_hyperbolicMeasure_mem_hyperboloid (n : ℕ) :
    ∀ᵐ x ∂hyperbolicMeasure n, x ∈ hyperboloid n := by
  rw [hyperbolicMeasure_def, (isClosedEmbedding_hyperboloidChart n).measurableEmbedding.ae_map_iff]
  exact .of_forall hyperboloidChart_mem_hyperboloid

/-! ### Invariance -/

/-- The open forward cone. -/
private def cone (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  coordEquiv n ⁻¹' futureCone (EuclideanSpace ℝ (Fin n))

private theorem measurableSet_cone (n : ℕ) : MeasurableSet (cone n) := by
  have ho : IsOpen (futureCone (EuclideanSpace ℝ (Fin n))) := by
    rw [← Set.ofPred_mem_eq (s := futureCone _)]
    simp only [mem_futureCone]
    exact isOpen_lt continuous_snd.norm continuous_fst
  exact (ho.preimage (coordEquiv n).toLinearMap.continuous_of_finiteDimensional).measurableSet

private theorem cons_mem_cone_iff {t : ℝ} {y : Fin n → ℝ} :
    (Fin.cons t y : Fin (n + 1) → ℝ) ∈ cone n ↔ √(∑ i, y i ^ 2) < t := by
  simp [cone, mem_futureCone, EuclideanSpace.norm_eq]

/-- Polar coordinates in the forward cone: Lebesgue measure is `rⁿ dr dm`. -/
private theorem setLIntegral_cone (n : ℕ) {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in cone n, g x =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ∫⁻ x, g (r • x) ∂hyperbolicMeasure n := by
  have hmeas : Measurable ((cone n).indicator g) := hg.indicator (measurableSet_cone n)
  -- the time coordinate `t = √(r² + |y|²)` at fixed `y`
  have hslice (y : Fin n → ℝ) : ∫⁻ t, (cone n).indicator g (Fin.cons t y) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / √(r ^ 2 + ∑ i, y i ^ 2)) *
        g (Fin.cons √(r ^ 2 + ∑ i, y i ^ 2) y) := by
    rw [← lintegral_Ioi_sqrt_sq_add (q := ∑ i, y i ^ 2) (by positivity)
      (fun t ↦ g (Fin.cons t y)),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    simp only [indicator, cons_mem_cone_iff, mem_Ioi]
  -- the dilation `y ↦ r y` at fixed `r`
  have hdil (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (r / √(r ^ 2 + ∑ i, y i ^ 2)) *
        g (Fin.cons √(r ^ 2 + ∑ i, y i ^ 2) y) =
      ENNReal.ofReal (r ^ n) * ∫⁻ x, g (r • x) ∂hyperbolicMeasure n := by
    have hr0 : 0 < r := hr
    have h := Measure.lintegral_comp_inv_smul volume (fun y : Fin n → ℝ ↦
      ENNReal.ofReal (r / √(r ^ 2 + ∑ i, (r • y) i ^ 2)) *
        g (Fin.cons √(r ^ 2 + ∑ i, (r • y) i ^ 2) (r • y))) hr0.ne'
    simp only [smul_inv_smul₀ hr0.ne', Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      abs_of_pos (pow_pos hr0 n)] at h
    rw [h, lintegral_hyperbolicMeasure]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    have hs : √(r ^ 2 + ∑ i, (r • y) i ^ 2) = r * √(1 + ∑ i, y i ^ 2) := by
      rw [Finset.sum_smul_pow, ← abs_of_pos hr0, ← Real.sqrt_sq_mul, mul_add, mul_one, sq_abs]
    rw [hs, div_mul_cancel_left₀ hr0.ne', hyperboloidChart_def]
    congr 2
    ext i
    cases i using Fin.cases <;> simp
  rw [← lintegral_indicator (measurableSet_cone n),
    ← (volume_preserving_finCons ℝ n).lintegral_comp hmeas, Measure.volume_eq_prod,
    lintegral_prod_symm' (fun p : ℝ × (Fin n → ℝ) ↦ (cone n).indicator g (Fin.cons p.1 p.2))
      (hmeas.comp (volume_preserving_finCons ℝ n).measurable)]
  simp only [hslice]
  rw [lintegral_lintegral_swap, setLIntegral_congr_fun measurableSet_Ioi hdil]
  have hcons : Measurable fun p : (Fin n → ℝ) × ℝ ↦
      (Fin.cons √(p.2 ^ 2 + ∑ i, p.1 i ^ 2) p.1 : Fin (n + 1) → ℝ) :=
    (volume_preserving_finCons ℝ n).measurable.comp
      (f := fun p : (Fin n → ℝ) × ℝ ↦ (√(p.2 ^ 2 + ∑ i, p.1 i ^ 2), p.1)) (by fun_prop)
  exact (Measurable.mul (by fun_prop) (hg.comp hcons)).aemeasurable

/-- An extension of a function `f` on `ℍⁿ` to the shell `1 < √[x, x] ≤ 2` of the cone, weighted
so that its Lebesgue integral is the integral of `f` over `ℍⁿ`. -/
private def shellExtension (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  (Ioc (1 : ℝ) 2).indicator (fun r ↦ ENNReal.ofReal (r ^ n)⁻¹ * f (r⁻¹ • x)) √(lorentz x x)

private theorem shellExtension_def (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (x : Fin (n + 1) → ℝ) :
    shellExtension n f x = (Ioc (1 : ℝ) 2).indicator
      (fun r ↦ ENNReal.ofReal (r ^ n)⁻¹ * f (r⁻¹ • x)) √(lorentz x x) := rfl

private theorem measurable_shellExtension {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (shellExtension n f) := by
  have hr : Measurable fun x : Fin (n + 1) → ℝ ↦ √(lorentz x x) :=
    (continuous_lorentz.comp (continuous_id.prodMk continuous_id)).measurable.sqrt
  have h : Measurable fun x : Fin (n + 1) → ℝ ↦
      ENNReal.ofReal (√(lorentz x x) ^ n)⁻¹ * f ((√(lorentz x x))⁻¹ • x) :=
    (by fun_prop : Measurable _).mul (hf.comp (hr.inv.smul measurable_id))
  exact h.indicator (hr measurableSet_Ioc)

private theorem setLIntegral_cone_shellExtension {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in cone n, shellExtension n f x = ∫⁻ x, f x ∂hyperbolicMeasure n := by
  have hshell (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal (r ^ n) * ∫⁻ x, shellExtension n f (r • x) ∂hyperbolicMeasure n =
        (Ioc (1 : ℝ) 2).indicator (fun _ ↦ ∫⁻ x, f x ∂hyperbolicMeasure n) r := by
    have hr0 : 0 < r := hr
    have hpt : ∀ᵐ x ∂hyperbolicMeasure n, shellExtension n f (r • x) =
        (Ioc (1 : ℝ) 2).indicator (fun r ↦ ENNReal.ofReal (r ^ n)⁻¹) r * f x := by
      filter_upwards [ae_hyperbolicMeasure_mem_hyperboloid n] with x hx
      have hlor : √(lorentz (r • x) (r • x)) = r := by
        rw [lorentz_smul_left, lorentz_smul_right, (mem_hyperboloid.1 hx).1, mul_one,
          Real.sqrt_mul_self hr0.le]
      by_cases h : r ∈ Ioc (1 : ℝ) 2 <;> simp [shellExtension_def, hlor, h, smul_smul, hr0.ne']
    rw [lintegral_congr_ae hpt, lintegral_const_mul _ hf, ← mul_assoc]
    by_cases h : r ∈ Ioc (1 : ℝ) 2
    · simp [h, ← ENNReal.ofReal_mul (pow_pos hr0 n).le, hr0.ne']
    · simp [h]
  rw [setLIntegral_cone n (measurable_shellExtension hf),
    setLIntegral_congr_fun measurableSet_Ioi hshell, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)),
    setLIntegral_const, Real.volume_Ioc]
  norm_num

private theorem mem_cone_iff_smul_mem_hyperboloid {x : Fin (n + 1) → ℝ} :
    x ∈ cone n ↔ 0 < lorentz x x ∧ (√(lorentz x x))⁻¹ • x ∈ hyperboloid n := by
  rw [lorentz_self_eq_minkowskiNormSq, mem_hyperboloid_iff_coordEquiv_mem, map_smul]
  constructor
  · intro hx
    rw [← hyperboloidNormalize_def]
    exact ⟨minkowskiNormSq_pos hx, hyperboloidNormalize_mem hx⟩
  · rintro ⟨h, hx⟩
    have hc := mem_futureCone.mp (hyperboloid_subset_futureCone hx)
    have hr := inv_pos.mpr (Real.sqrt_pos.mpr h)
    rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hr, Prod.smul_fst,
      smul_eq_mul, mul_lt_mul_iff_right₀ hr] at hc
    exact mem_futureCone.mpr hc

private theorem preimage_cone (g : lorentzGroup n) :
    (fun x ↦ (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x) ⁻¹' cone n = cone n := by
  have hmem (x : Fin (n + 1) → ℝ) : g.val.val *ᵥ x ∈ hyperboloid n ↔ x ∈ hyperboloid n := by
    refine ⟨fun h ↦ ?_, mulVec_mem_hyperboloid g⟩
    have h' := mulVec_mem_hyperboloid g⁻¹ h
    rwa [← lorentzGroup_smul_eq_mulVec, ← lorentzGroup_smul_eq_mulVec, inv_smul_smul] at h'
  ext x
  simp only [mem_preimage, mem_cone_iff_smul_mem_hyperboloid, lorentz_mulVec, ← Matrix.mulVec_smul,
    hmem]

/-- **Invariance of the volume** of `ℍⁿ` under `SO₀(n, 1)`. -/
theorem map_hyperbolicMeasure (n : ℕ) (g : lorentzGroup n) :
    (hyperbolicMeasure n).map
        (fun x ↦ (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x) =
      hyperbolicMeasure n := by
  have hA := g.val.measurePreserving_mulVec
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hA.measurable, ← setLIntegral_cone_shellExtension hf,
    ← setLIntegral_cone_shellExtension (f := fun x ↦ f (g.val.val *ᵥ x)) (hf.comp hA.measurable),
    ← hA.setLIntegral_comp_preimage (measurableSet_cone n) (measurable_shellExtension hf),
    preimage_cone]
  simp only [shellExtension_def, lorentz_mulVec, Matrix.mulVec_smul]

/-- The volume of `ℍⁿ` is invariant under the action of `SO₀(n, 1)` on `ℝⁿ⁺¹`. -/
instance (n : ℕ) :
    SMulInvariantMeasure (lorentzGroup n) (Fin (n + 1) → ℝ) (hyperbolicMeasure n) where
  measure_preimage_smul g s hs := by
    conv_rhs => rw [← map_hyperbolicMeasure n g,
      Measure.map_apply (g.val.measurePreserving_mulVec).measurable hs]
    simp only [lorentzGroup_smul_eq_mulVec]

/-! ### Polar coordinates -/

/-- **Polar coordinates on `ℍⁿ`**, for `n ≠ 0`: at the point `(cosh t, sinh t • u)`, with `t > 0`
and `u` in the unit sphere of `ℝⁿ`, the volume is `sinhⁿ⁻¹ t dt du`. -/
theorem lintegral_hyperbolicMeasure_polar (hn : n ≠ 0) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂hyperbolicMeasure n =
      ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh t ^ (n - 1)) *
          f (Fin.cons (Real.cosh t) (Real.sinh t • (u : EuclideanSpace ℝ (Fin n))).ofLp))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : NeZero n := ⟨hn⟩
  let F (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    ENNReal.ofReal (√(1 + ‖z‖ ^ 2))⁻¹ * f (Fin.cons √(1 + ‖z‖ ^ 2) z.ofLp)
  have hF : Measurable F := (by fun_prop : Measurable _).mul
    (hf.comp (Continuous.finCons (by fun_prop) (by fun_prop)).measurable)
  have hchart : ∫⁻ x, f x ∂hyperbolicMeasure n = ∫⁻ z, F z := by
    rw [lintegral_hyperbolicMeasure, ← (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp hF]
    refine lintegral_congr fun y ↦ ?_
    simp only [F, EuclideanSpace.real_norm_sq_eq, hyperboloidChart_def]
  rw [hchart, lintegral_eq_lintegral_toSphere_lintegral_Ioi hF, finrank_euclideanSpace_fin]
  refine lintegral_congr fun u ↦ ?_
  have himage : Real.sinh '' Ioi 0 = Ioi 0 := by
    simpa using Real.sinhOrderIso.image_Ioi 0
  conv_lhs => rw [← himage]
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_sinh t).hasDerivWithinAt)
    (Real.sinh_strictMono.monotone.monotoneOn _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hnorm : ‖Real.sinh t • (u : EuclideanSpace ℝ (Fin n))‖ = Real.sinh t := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg (Real.sinh_pos_iff.2 ht).le]
  have hcosh : √(1 + Real.sinh t ^ 2) = Real.cosh t := by
    rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos t).le]
  have hcancel : ENNReal.ofReal (Real.cosh t) * ENNReal.ofReal (Real.cosh t)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (Real.cosh_pos t).le, mul_inv_cancel₀ (Real.cosh_pos t).ne',
      ENNReal.ofReal_one]
  simp only [F, hnorm, hcosh]
  rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal (Real.cosh t)), hcancel, one_mul]

/-- The image of the volume of `ℍⁿ`, `n ≠ 0`, under the distance `arcosh x₀` from the base point
is `|Sⁿ⁻¹| sinhⁿ⁻¹ t dt` on `(0, ∞)`. -/
theorem map_arcosh_hyperbolicMeasure (hn : n ≠ 0) :
    (hyperbolicMeasure n).map (fun x ↦ Real.arcosh (x 0)) =
      ENNReal.ofReal (roundSphereVolume (n - 1)) • (volume.restrict (Ioi 0)).withDensity
        fun t ↦ ENNReal.ofReal (Real.sinh t ^ (n - 1)) := by
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hm : Measurable fun x : Fin (n + 1) → ℝ ↦ Real.arcosh (x 0) := by fun_prop
  rw [lintegral_map hF hm, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
  simp only [Pi.mul_apply]
  have hsphere : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (roundSphereVolume (n - 1)) := by
    rw [toSphere_volume_apply_univ, roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
      finrank_euclideanSpace_fin, Nat.cast_pred (Nat.pos_of_ne_zero hn), sub_add_cancel]
  have hinner : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.sinh t ^ (n - 1)) *
      F (Real.arcosh (Real.cosh t)) =
        ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.sinh t ^ (n - 1)) * F t :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [Real.arcosh_cosh (mem_Ioi.1 ht).le]
  refine (lintegral_hyperbolicMeasure_polar hn (hF.comp hm)).trans ?_
  simp only [Function.comp_apply, Fin.cons_zero, hinner, lintegral_const, hsphere]
  exact mul_comm _ _

private theorem map_arcosh_hyperbolicMeasure_ac (hn : n ≠ 0) :
    (hyperbolicMeasure n).map (fun x ↦ Real.arcosh (x 0)) ≪ volume.restrict (Ioi 0) := by
  rw [map_arcosh_hyperbolicMeasure hn]
  exact (withDensity_absolutelyContinuous _ _).smul_left _

/-- **Integration of radial functions on `ℍⁿ`**, for `n ≠ 0`: for `F ≥ 0` a.e. measurable
on `(0, ∞)`,
`∫ F(d(o, x)) dm(x) = |Sⁿ⁻¹| ∫₀^∞ F(t) sinhⁿ⁻¹ t dt`, where `d(o, x) = arcosh x₀` is the distance
from the base point and `|Sⁿ⁻¹| = 2 π ^ (n / 2) / Γ(n / 2)`. -/
theorem lintegral_hyperbolicMeasure_radial (hn : n ≠ 0) {F : ℝ → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict (Ioi 0))) :
    ∫⁻ x, F (Real.arcosh (x 0)) ∂hyperbolicMeasure n =
      ENNReal.ofReal (roundSphereVolume (n - 1)) *
        ∫⁻ t in Ioi 0, F t * ENNReal.ofReal (Real.sinh t ^ (n - 1)) := by
  have hm : Measurable fun x : Fin (n + 1) → ℝ ↦ Real.arcosh (x 0) := by fun_prop
  have hF' := hF.mono_ac (map_arcosh_hyperbolicMeasure_ac hn)
  rw [← lintegral_map' hF' hm.aemeasurable, map_arcosh_hyperbolicMeasure hn,
    lintegral_smul_measure,
    smul_eq_mul, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hF]
  simp only [Pi.mul_apply, mul_comm (F _)]

/-- **Integration of radial functions on `ℍⁿ`**, for `n ≠ 0` and vector-valued functions:
`∫ F(d(o, x)) dm(x) = |Sⁿ⁻¹| ∫₀^∞ sinhⁿ⁻¹ t F(t) dt`, where `d(o, x) = arcosh x₀` is the distance
from the base point. The integrals are Bochner integrals, and are `0` when `F` is not integrable
against `sinhⁿ⁻¹ t dt` on `(0, ∞)`. -/
theorem integral_hyperbolicMeasure_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : n ≠ 0) {F : ℝ → E} (hF : AEStronglyMeasurable F (volume.restrict (Ioi 0))) :
    ∫ x, F (Real.arcosh (x 0)) ∂hyperbolicMeasure n =
      roundSphereVolume (n - 1) • ∫ t in Ioi 0, Real.sinh t ^ (n - 1) • F t := by
  have hm : Measurable fun x : Fin (n + 1) → ℝ ↦ Real.arcosh (x 0) := by fun_prop
  have hF' := hF.mono_ac (map_arcosh_hyperbolicMeasure_ac hn)
  rw [← integral_map hm.aemeasurable hF', map_arcosh_hyperbolicMeasure hn, integral_smul_measure,
    ENNReal.toReal_ofReal (roundSphereVolume_pos _).le,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [ENNReal.toReal_ofReal (pow_nonneg (Real.sinh_nonneg_iff.2 (mem_Ioi.1 ht).le) _)]

/-! ### Horospherical coordinates -/

/-- The last coordinate `a = -sinh s - q eˢ / 2` of a point of a horosphere. -/
private def axial (q s : ℝ) : ℝ := -Real.sinh s - q * Real.exp s / 2

/-- The time coordinate of a point of a horosphere. -/
private def time (q s : ℝ) : ℝ := Real.cosh s + q * Real.exp s / 2

private theorem time_pos {q : ℝ} (hq : 0 ≤ q) (s : ℝ) : 0 < time q s :=
  add_pos_of_pos_of_nonneg (Real.cosh_pos s) (by positivity)

private theorem time_add_axial (q s : ℝ) : time q s + axial q s = Real.exp (-s) := by
  rw [time, axial, ← Real.cosh_sub_sinh]
  ring

private theorem time_sq (q s : ℝ) : time q s ^ 2 = 1 + q + axial q s ^ 2 := by
  have h : Real.exp (-s) * Real.exp s = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos s).ne']
  have hsub : time q s - axial q s = (1 + q) * Real.exp s := by
    rw [time, axial, ← Real.cosh_add_sinh]
    ring
  linear_combination (time q s - axial q s) * time_add_axial q s + Real.exp (-s) * hsub +
    (1 + q) * h

private theorem sqrt_axial {q : ℝ} (hq : 0 ≤ q) (s : ℝ) :
    √(1 + (q + axial q s ^ 2)) = time q s := by
  rw [← add_assoc, ← time_sq, Real.sqrt_sq (time_pos hq s).le]

private theorem hasDerivAt_axial (q s : ℝ) : HasDerivAt (axial q) (-time q s) s := by
  have h := (Real.hasDerivAt_sinh s).fun_neg.fun_sub
    (((Real.hasDerivAt_exp s).const_mul q).div_const 2)
  refine h.congr_deriv ?_
  rw [time]
  ring

private theorem strictAnti_axial {q : ℝ} (hq : 0 ≤ q) : StrictAnti (axial q) :=
  strictAnti_of_hasDerivAt_neg (hasDerivAt_axial q) fun s ↦ neg_neg_of_pos (time_pos hq s)

private theorem surjective_axial {q : ℝ} (hq : 0 ≤ q) : Surjective (axial q) := by
  intro a
  have hp : √(1 + q + a ^ 2) ^ 2 = 1 + q + a ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < √(1 + q + a ^ 2) + a := by
    have : -a < √(1 + q + a ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith)
    linarith
  refine ⟨-Real.log (√(1 + q + a ^ 2) + a), ?_⟩
  -- `time + axial = p + a` and `time ^ 2 - axial ^ 2 = p ^ 2 - a ^ 2`
  have h1 := time_add_axial q (-Real.log (√(1 + q + a ^ 2) + a))
  have h2 := time_sq q (-Real.log (√(1 + q + a ^ 2) + a))
  rw [neg_neg, Real.exp_log hpos] at h1
  rw [eq_sub_of_add_eq h1] at h2
  refine mul_left_cancel₀ hpos.ne' ?_
  linear_combination (hp - h2) / 2

/-- Integration along the last coordinate, at fixed transverse coordinates of squared length `q`. -/
private theorem lintegral_axial {q : ℝ} (hq : 0 ≤ q) (u : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ a, ENNReal.ofReal (√(1 + (q + a ^ 2)))⁻¹ * u √(1 + (q + a ^ 2)) a =
      ∫⁻ s, u (time q s) (axial q s) := by
  rw [← setLIntegral_univ, ← (surjective_axial hq).range_eq, ← image_univ,
    lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn .univ
      (fun s _ ↦ (hasDerivAt_axial q s).hasDerivWithinAt)
      ((strictAnti_axial hq).antitone.antitoneOn _),
    setLIntegral_univ]
  refine lintegral_congr fun s ↦ ?_
  rw [sqrt_axial hq, neg_neg, ← mul_assoc, ← ENNReal.ofReal_mul (time_pos hq s).le,
    mul_inv_cancel₀ (time_pos hq s).ne', ENNReal.ofReal_one, one_mul]

/-- **Horospherical coordinates on `ℍⁿ⁺¹`**: for measurable `f ≥ 0`, with
`x(s, v) = (cosh s + |v|² e⁻ˢ / 2, e⁻ˢ v, -sinh s - |v|² e⁻ˢ / 2)` for `s ∈ ℝ` and `v ∈ ℝⁿ`,
`∫ f dm = ∫ ∫ f(x(s, v)) e^{-ns} dv ds`. -/
theorem lintegral_hyperbolicMeasure_horospherical (n : ℕ) {f : (Fin (n + 2) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂hyperbolicMeasure (n + 1) =
      ∫⁻ s, ∫⁻ v : Fin n → ℝ,
        f (Fin.cons (Real.cosh s + (∑ i, v i ^ 2) * Real.exp (-s) / 2)
            (Fin.snoc (fun i ↦ v i * Real.exp (-s))
              (-Real.sinh s - (∑ i, v i ^ 2) * Real.exp (-s) / 2))) *
          ENNReal.ofReal (Real.exp (-(n * s))) := by
  have hlast := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  have hpt : Measurable fun p : (Fin n → ℝ) × ℝ × ℝ ↦
      (Fin.cons p.2.1 (Fin.snoc p.1 p.2.2) : Fin (n + 2) → ℝ) :=
    (Continuous.finCons (by fun_prop) (Continuous.finSnoc (by fun_prop) (by fun_prop))).measurable
  let G (y : Fin n → ℝ) (s : ℝ) : ℝ≥0∞ :=
    f (Fin.cons (time (∑ i, y i ^ 2) s) (Fin.snoc y (axial (∑ i, y i ^ 2) s)))
  have hG : Measurable (uncurry G) := hf.comp (hpt.comp
    (f := fun p : (Fin n → ℝ) × ℝ ↦
      (p.1, time (∑ i, p.1 i ^ 2) p.2, axial (∑ i, p.1 i ^ 2) p.2))
    (by unfold time axial; fun_prop))
  have hF : Measurable fun z : Fin (n + 1) → ℝ ↦
      ENNReal.ofReal (√(1 + ∑ i, z i ^ 2))⁻¹ * f (hyperboloidChart (n + 1) z) :=
    (by fun_prop : Measurable _).mul (hf.comp (continuous_hyperboloidChart _).measurable)
  have hsum (y : Fin n → ℝ) (a : ℝ) :
      ∑ i, (Fin.snoc y a : Fin (n + 1) → ℝ) i ^ 2 = ∑ i, y i ^ 2 + a ^ 2 := by
    simp [Fin.sum_univ_castSucc]
  calc ∫⁻ x, f x ∂hyperbolicMeasure (n + 1)
      = ∫⁻ y : Fin n → ℝ, ∫⁻ s, G y s := by
        rw [lintegral_hyperbolicMeasure, ← hlast.lintegral_comp hF, Measure.volume_eq_prod]
        refine (lintegral_prod_symm' _ (hF.comp hlast.measurable)).trans
          (lintegral_congr fun y ↦ ?_)
        simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth_last', hyperboloidChart_def, hsum]
        exact lintegral_axial (q := ∑ i, y i ^ 2) (by positivity)
          fun t a ↦ f (Fin.cons t (Fin.snoc y a))
    _ = ∫⁻ s, ∫⁻ y, G y s := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := lintegral_congr fun s ↦ ?_
  -- the dilation `y = e⁻ˢ v`
  have hexp : Real.exp (-s) ≠ 0 := (Real.exp_pos _).ne'
  have h := Measure.lintegral_comp_inv_smul volume (fun v ↦ G (Real.exp (-s) • v) s) hexp
  simp only [smul_inv_smul₀ hexp, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    ← Real.exp_natCast_mul, mul_neg, Real.abs_exp] at h
  have hmeas : Measurable fun v ↦ G (Real.exp (-s) • v) s :=
    hG.comp (f := fun v ↦ (Real.exp (-s) • v, s)) (by fun_prop)
  rw [h, mul_comm, ← lintegral_mul_const _ hmeas]
  refine lintegral_congr fun v ↦ ?_
  have hs : (∑ i, (Real.exp (-s) • v) i ^ 2) * Real.exp s = (∑ i, v i ^ 2) * Real.exp (-s) := by
    rw [Finset.sum_smul_pow, mul_comm (_ ^ 2), mul_assoc, sq, mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  simp only [G, time, axial, hs]
  rw [show Real.exp (-s) • v = fun i ↦ v i * Real.exp (-s) by ext; simp [mul_comm]]

end TauCeti.RealHyperbolic
