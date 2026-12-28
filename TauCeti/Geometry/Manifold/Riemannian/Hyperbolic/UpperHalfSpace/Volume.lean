/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# The volume of the upper half-space model

The Riemannian volume of the upper half-space model `UpperHalfSpace E` of hyperbolic space, of
dimension `n = dim E + 1`, has density `t⁻ⁿ` against Lebesgue measure of `E × ℝ`:

`dV = t⁻ⁿ dx dt`.

The hyperbolic metric is the Euclidean metric divided by `t²`, so in the inclusion chart its Gram
matrix is `t⁻²` times the Euclidean Gram matrix, and the square root of its determinant is `t⁻ⁿ`
times the Euclidean one. This chart computation and the proof of
`TauCeti.UpperHalfSpace.map_coe_riemannianVolume` generalize the proof of
`UpperHalfPlane.riemannianVolume_eq_volume` (in
`TauCeti/Analysis/Complex/UpperHalfPlane/Riemannian/Basic.lean`) from the upper half-plane `ℍ`
to a finite-dimensional inner product space `E`.

## Main results

* `TauCeti.UpperHalfSpace.map_coe_riemannianVolume`: the image of the Riemannian volume in
  `E × ℝ` is Lebesgue measure on the open half-space `{0 < t}` with density `t⁻ⁿ`.
* `TauCeti.UpperHalfSpace.riemannianVolume_eq_withDensity`: the Riemannian volume is the pullback
  of Lebesgue measure with density `t⁻ⁿ`.
* `TauCeti.UpperHalfSpace.riemannianVolume_setOf_fst_mem_and_height_mem`: the product form
  `vol {(x, t) | x ∈ A, t ∈ T} = vol A · ∫_{T ∩ (0, ∞)} t⁻ⁿ dt`.
* `TauCeti.UpperHalfSpace.riemannianVolume_setOf_fst_mem_and_apply_le_height`: the region
  `{(x, t) | x ∈ A, f x ≤ t}` above the graph of a function `f` positive on `A` has volume
  `∫_A f(x)^{-(n - 1)} / (n - 1) dx` when `n ≥ 2`.
* `TauCeti.UpperHalfSpace.riemannianVolume_setOf_fst_mem_and_le_height`: a cusp region
  `{(x, t) | x ∈ A, c ≤ t}` has volume `vol A · c^{-(n - 1)} / (n - 1)` when `n ≥ 2`; for
  hyperbolic three-space and a horizontal region of area `a` above height `1`, this is `a / 2`.
* `TauCeti.UpperHalfSpace.riemannianVolume_setOf_fst_mem_and_height_mem_Icc`: a slab region
  `{(x, t) | x ∈ A, t₀ ≤ t ≤ t₁}`, `0 < t₀ ≤ t₁`, has volume
  `vol A · (t₀^{-(n - 1)} - t₁^{-(n - 1)}) / (n - 1)` when `n ≥ 2`.
* `TauCeti.UpperHalfSpace.instMeasureSpace`: the Riemannian volume as the `MeasureSpace` instance,
  so that `volume` on `UpperHalfSpace E` is the hyperbolic volume; it is locally finite and
  positive on nonempty open sets.
* `TauCeti.UpperHalfSpace.map_coe_volume_absolutelyContinuous`,
  `TauCeti.UpperHalfSpace.absolutelyContinuous_map_coe_volume`: the hyperbolic volume and Lebesgue
  measure on the open half-space `{0 < t}` are mutually absolutely continuous.
* `TauCeti.UpperHalfSpace.volume_preimage_coe_null`: a set of points of the upper half-space
  whose image in `E × ℝ` lies in a Lebesgue-null set is null.
* `TauCeti.UpperHalfSpace.volume_eq_withDensity`: the volume of hyperbolic three-space
  `ℍ³ = UpperHalfSpace ℂ` is the pullback of Lebesgue measure of `ℂ × ℝ` with density `t⁻³`.
* `TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_height_mem_Icc`: the box
  `[x₀, x₁] × [y₀, y₁] × [t₀, t₁]` in `ℍ³`, `x₀ ≤ x₁`, `y₀ ≤ y₁`, `0 < t₀ ≤ t₁`, has volume
  `(x₁ - x₀)(y₁ - y₀)(t₀⁻² - t₁⁻²) / 2`.
* `TauCeti.UpperHalfSpace.volume_setOf_fst_mem_reProdIm_and_le_height`: the cusp box
  `[x₀, x₁] × [y₀, y₁] × [t₀, ∞)` in `ℍ³`, `x₀ ≤ x₁`, `y₀ ≤ y₁`, `0 < t₀`, has volume
  `(x₁ - x₀)(y₁ - y₀) t₀⁻² / 2`; for the unit square above height `1` this is `1 / 2`.
* `TauCeti.UpperHalfSpace.volume_setOf_fst_mem_and_one_le_sq_norm_add_height_sq`: the points
  `(w, t)` of `ℍ³` with `w` in a measurable subset `A` of the open unit disc and `|w|² + t² ≥ 1`
  have volume `∫_A 1 / (2 (1 - |w|²)) dw`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (the Riemannian volume form in coordinates) and Chapter 3 (the upper half-space model).
* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Springer GTM 149 (2019), §4.6
  (the hyperbolic volume element of the upper half-space model).
-/

public section

open Bundle MeasureTheory Riemannian.Tensor Set
open scoped Manifold

noncomputable section

namespace TauCeti.UpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, WithLp 2 (E × ℝ))

/-- In every chart, the Gram matrix of the hyperbolic metric at `x` is `height x⁻²` times the
Euclidean Gram matrix of the model basis. -/
private theorem chartGramMatrix_eq (α x : UpperHalfSpace E) :
    chartGramMatrix (I := J) α x = (height x ^ 2)⁻¹ • Matrix.gram ℝ (Module.finBasis ℝ P) := by
  ext i j
  rw [chartGramMatrix_apply, chartLocalFrame_eq_symmL, chartLocalFrame_eq_symmL, inner_def]
  simp [Matrix.gram_apply, div_eq_inv_mul]

/-- In every chart, the Riemannian volume density at `x` is `height x⁻ⁿ` times the Euclidean
volume density of the model basis. -/
private theorem chartVolumeDensity_eq (α x : UpperHalfSpace E) :
    chartVolumeDensity (I := J) α x =
      (height x ^ (Module.finrank ℝ E + 1))⁻¹ * √(Matrix.gram ℝ (Module.finBasis ℝ P)).det := by
  have h : ((height x ^ 2)⁻¹) ^ Module.finrank ℝ P =
      ((height x ^ (Module.finrank ℝ E + 1))⁻¹) ^ 2 := by
    rw [finrank_model E, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have := (height_pos x).le
  rw [chartVolumeDensity_def, chartGramMatrix_eq, Matrix.det_smul, Fintype.card_fin, h,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

section MeasurableSpace

variable [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The inclusion of the upper half-space into `E × ℝ` is a measurable embedding. -/
theorem measurableEmbedding_coe [MeasurableSpace P] [BorelSpace P] :
    MeasurableEmbedding (coe : UpperHalfSpace E → P) :=
  isOpenEmbedding_coe.measurableEmbedding

/-- `map_coe_riemannianVolume` for a measurable structure on `E × ℝ` equal to the Borel one. The
chart volumes are built on the Borel structure of the model space, while the volume of `E × ℝ`
lives on the product structure of `WithLp`; taking the structure as a variable lets the two be
identified. -/
private theorem map_coe_riemannianVolume_of_eq_borel [m : MeasurableSpace P] [BorelSpace P]
    (hm : m = borel P) :
    (riemannianVolume J (UpperHalfSpace E)).map coe =
      (volume.restrict {p : P | 0 < p.snd}).withDensity
        fun p ↦ ENNReal.ofReal (p.snd ^ (Module.finrank ℝ E + 1))⁻¹ := by
  subst hm
  let : MeasurableSpace P := borel P
  have hemb : MeasurableEmbedding (coe : UpperHalfSpace E → P) := measurableEmbedding_coe
  have hpos : MeasurableSet {p : P | 0 < p.snd} :=
    (isOpen_lt continuous_const (WithLp.continuous_snd 2 E ℝ)).measurableSet
  -- Every chart of the upper half-space is defined everywhere; use the one at `(0, 1)`.
  let α : UpperHalfSpace E := basePoint
  ext t ht
  rw [hemb.map_apply, withDensity_apply _ ht, Measure.restrict_restrict ht,
    riemannianVolume_apply_of_subset (α := α) (by simp), chartRiemannianVolume_apply _
      (hemb.measurable ht), (Module.finBasis ℝ P).volume_eq_smul_addHaar,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsrc : (extChartAt J α).source = univ := by simp
  have hcoe : ⇑(extChartAt J α) = coe := by ext1 x; simp
  rw [hsrc, inter_univ, hcoe, image_preimage_eq_inter_range, range_coe]
  refine setLIntegral_congr_fun (ht.inter hpos) fun p hp ↦ ?_
  obtain ⟨x, rfl⟩ : p ∈ range coe := by simpa using hp.2
  have hx : (extChartAt J α).symm x = x := by
    simpa [hcoe] using (extChartAt J α).left_inv (x := x) (by simp)
  rw [hx, chartVolumeDensity_eq, snd_coe, mul_comm, ENNReal.ofReal_mul (by positivity)]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The volume form of the upper half-space**: the image in `E × ℝ` of the Riemannian volume of
the upper half-space model of hyperbolic `n`-space is Lebesgue measure on the half-space
`{0 < t}` with density `t⁻ⁿ`, `n = dim E + 1`. -/
theorem map_coe_riemannianVolume :
    (riemannianVolume J (UpperHalfSpace E)).map coe =
      (volume.restrict {p : P | 0 < p.snd}).withDensity
        fun p ↦ ENNReal.ofReal (p.snd ^ (Module.finrank ℝ E + 1))⁻¹ :=
  map_coe_riemannianVolume_of_eq_borel BorelSpace.measurable_eq

/-- **The volume form of the upper half-space**: the Riemannian volume of the upper half-space
model of hyperbolic `n`-space, `n = dim E + 1`, is the pullback of Lebesgue measure of `E × ℝ`
with density `t⁻ⁿ`. -/
theorem riemannianVolume_eq_withDensity :
    riemannianVolume J (UpperHalfSpace E) =
      (volume.comap coe).withDensity
        fun x ↦ ENNReal.ofReal (height x ^ (Module.finrank ℝ E + 1))⁻¹ := by
  have hemb : MeasurableEmbedding (coe : UpperHalfSpace E → P) := measurableEmbedding_coe
  rw [← hemb.comap_map (riemannianVolume J _), map_coe_riemannianVolume, ← range_coe,
    ← hemb.map_comap, ← hemb.map_withDensity_comp, hemb.comap_map]
  -- The density `t⁻ⁿ` composed with `coe` is `height⁻ⁿ`.
  simp [Function.comp_def]

/-- **The volume of a product region of the upper half-space**: the points `(x, t)` with `x ∈ A`
and `t ∈ T` have volume `vol A · ∫_{T ∩ (0, ∞)} t⁻ⁿ dt`, `n = dim E + 1`. -/
theorem riemannianVolume_setOf_fst_mem_and_height_mem {A : Set E} (hA : MeasurableSet A)
    {T : Set ℝ} (hT : MeasurableSet T) :
    riemannianVolume J (UpperHalfSpace E) {x | (x : P).fst ∈ A ∧ height x ∈ T} =
      volume A * ∫⁻ t in T ∩ Ioi 0, ENNReal.ofReal (t ^ (Module.finrank ℝ E + 1))⁻¹ := by
  have hemb : MeasurableEmbedding (coe : UpperHalfSpace E → P) := measurableEmbedding_coe
  have hS : MeasurableSet (WithLp.ofLp ⁻¹' (A ×ˢ T) : Set P) :=
    (hA.prod hT).preimage (by fun_prop)
  have hT' : MeasurableSet (T ∩ Ioi 0) := hT.inter measurableSet_Ioi
  have hset : {x : UpperHalfSpace E | (x : P).fst ∈ A ∧ height x ∈ T} =
      coe ⁻¹' (WithLp.ofLp ⁻¹' (A ×ˢ T)) := by
    ext x
    simp
  have hset' : (WithLp.ofLp ⁻¹' (A ×ˢ T) : Set P) ∩ {p | 0 < p.snd} =
      WithLp.ofLp ⁻¹' (A ×ˢ (T ∩ Ioi 0)) := by
    ext p
    simp [and_assoc]
  rw [hset, ← hemb.map_apply, map_coe_riemannianVolume, withDensity_apply _ hS,
    Measure.restrict_restrict hS, hset']
  simp only [← WithLp.ofLp_snd]
  rw [(WithLp.volume_preserving_ofLp E ℝ).setLIntegral_comp_preimage (hA.prod hT')
      (f := fun q : E × ℝ ↦ ENNReal.ofReal (q.2 ^ (Module.finrank ℝ E + 1))⁻¹) (by fun_prop),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa using lintegral_prod_mul (μ := volume.restrict A) (ν := volume.restrict (T ∩ Ioi 0))
    (f := fun _ ↦ 1) (g := fun t ↦ ENNReal.ofReal (t ^ (Module.finrank ℝ E + 1))⁻¹)
    aemeasurable_const (by fun_prop)

/-- **The volume of the region above a graph**: for `dim E ≠ 0` and a measurable function `f`
positive on `A`, the points `(x, t)` with `x ∈ A` and `f x ≤ t` have volume
`∫_A f(x)^{-(n - 1)} / (n - 1) dx`, `n = dim E + 1`. -/
theorem riemannianVolume_setOf_fst_mem_and_apply_le_height (hE : Module.finrank ℝ E ≠ 0)
    {A : Set E} (hA : MeasurableSet A) {f : E → ℝ} (hf : Measurable f)
    (hfA : ∀ x ∈ A, 0 < f x) :
    riemannianVolume J (UpperHalfSpace E) {x | (x : P).fst ∈ A ∧ f (x : P).fst ≤ height x} =
      ∫⁻ x in A, ENNReal.ofReal ((f x ^ Module.finrank ℝ E)⁻¹ / Module.finrank ℝ E) := by
  set m := Module.finrank ℝ E
  have hemb : MeasurableEmbedding (coe : UpperHalfSpace E → P) := measurableEmbedding_coe
  set S : Set (E × ℝ) := {q | q.1 ∈ A ∧ f q.1 ≤ q.2 ∧ 0 < q.2}
  have hS : MeasurableSet S := (measurable_fst hA).inter
    ((measurableSet_le (hf.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_const measurable_snd))
  have hS' : MeasurableSet (WithLp.ofLp ⁻¹' {q : E × ℝ | q.1 ∈ A ∧ f q.1 ≤ q.2} : Set P) :=
    ((measurable_fst hA).inter (measurableSet_le (hf.comp measurable_fst) measurable_snd)).preimage
      (by fun_prop)
  have hset : {x : UpperHalfSpace E | (x : P).fst ∈ A ∧ f (x : P).fst ≤ height x} =
      coe ⁻¹' (WithLp.ofLp ⁻¹' {q : E × ℝ | q.1 ∈ A ∧ f q.1 ≤ q.2}) := by
    ext x
    simp
  have hset' : (WithLp.ofLp ⁻¹' {q : E × ℝ | q.1 ∈ A ∧ f q.1 ≤ q.2} : Set P) ∩
      {p | 0 < p.snd} = WithLp.ofLp ⁻¹' S := by
    ext p
    simp [S, and_assoc]
  rw [hset, ← hemb.map_apply, map_coe_riemannianVolume, withDensity_apply _ hS',
    Measure.restrict_restrict hS', hset']
  simp only [← WithLp.ofLp_snd]
  rw [(WithLp.volume_preserving_ofLp E ℝ).setLIntegral_comp_preimage hS
      (f := fun q : E × ℝ ↦ ENNReal.ofReal (q.2 ^ (m + 1))⁻¹) (by fun_prop),
    ← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod _ ((Measurable.indicator (by fun_prop) hS).aemeasurable),
    ← lintegral_indicator hA]
  -- Over each `x ∈ A` the fibre is the ray `[f x, ∞)`, which lies in `(0, ∞)`.
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, div_eq_inv_mul, ← mul_inv,
      ← lintegral_Ici_ofReal_inv_pow_succ hE (hfA x hx), ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : f x ≤ t
    · simp [S, hx, ht, (hfA x hx).trans_le ht]
    · simp [S, ht]
  · simp [S, hx]

/-- **The volume of a cusp region**: for `0 < c` and `dim E ≠ 0`, the points `(x, t)` with
`x ∈ A` and `c ≤ t` have volume `vol A · c^{-(n - 1)} / (n - 1)`, `n = dim E + 1`. -/
theorem riemannianVolume_setOf_fst_mem_and_le_height (hE : Module.finrank ℝ E ≠ 0)
    {A : Set E} (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c) :
    riemannianVolume J (UpperHalfSpace E) {x | (x : P).fst ∈ A ∧ c ≤ height x} =
      volume A * ENNReal.ofReal ((c ^ Module.finrank ℝ E)⁻¹ / Module.finrank ℝ E) := by
  rw [riemannianVolume_setOf_fst_mem_and_apply_le_height hE hA (f := fun _ ↦ c)
    measurable_const fun _ _ ↦ hc, setLIntegral_const, mul_comm]

/-- **The volume of a slab region**: for `0 < t₀`, `0 < t₁` and `dim E ≠ 0`, the points `(x, t)`
with `x ∈ A` and `t₀ ≤ t ≤ t₁` have volume `vol A · (t₀^{-(n - 1)} - t₁^{-(n - 1)}) / (n - 1)`,
`n = dim E + 1`; when `t₁ < t₀` both sides vanish. -/
theorem riemannianVolume_setOf_fst_mem_and_height_mem_Icc (hE : Module.finrank ℝ E ≠ 0)
    {A : Set E} (hA : MeasurableSet A) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    riemannianVolume J (UpperHalfSpace E) {x | (x : P).fst ∈ A ∧ height x ∈ Icc t₀ t₁} =
      volume A * ENNReal.ofReal
        (((t₀ ^ Module.finrank ℝ E)⁻¹ - (t₁ ^ Module.finrank ℝ E)⁻¹) / Module.finrank ℝ E) := by
  set m := Module.finrank ℝ E
  rw [riemannianVolume_setOf_fst_mem_and_height_mem hA measurableSet_Icc]
  congr 1
  rcases lt_or_ge t₁ t₀ with ht | ht
  · -- The slab is empty, and `t₀^{-m} ≤ t₁^{-m}`.
    rw [Icc_eq_empty ht.not_ge, empty_inter, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 <|
        inv_anti₀ (pow_pos ht₁ m) (pow_le_pow_left₀ ht₁.le ht.le m)) m.cast_nonneg)]
  -- The density `t⁻ⁿ` is continuous on `[t₀, t₁]`, away from `0`, where it is `t ^ (-(m + 1))`.
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (m + 1))⁻¹) (Icc t₀ t₁) :=
    (continuousOn_pow (m + 1)).inv₀ (f := fun t : ℝ ↦ t ^ (m + 1)) fun t ht' ↦
      pow_ne_zero _ (ht₀.trans_le ht'.1).ne'
  have hzpow : (fun t : ℝ ↦ (t ^ (m + 1))⁻¹) = fun t ↦ t ^ (-((m : ℤ) + 1)) := by
    ext t
    rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast]
  rw [inter_eq_left.2 ((Icc_subset_Ioi_iff ht).2 ht₀),
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht' ↦
        (inv_pos.2 (pow_pos (ht₀.trans_le ht'.1) _)).le)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht, hzpow,
    integral_zpow (Or.inr ⟨by omega, notMem_uIcc_of_lt ht₀ ht₁⟩)]
  congr 1
  push_cast
  have hexpZ : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
  have hexpR : -((m : ℝ) + 1) + 1 = -m := by ring
  rw [hexpZ, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hexpR, div_neg, ← neg_div, neg_sub]

end MeasurableSpace

/-! ### The volume as a `MeasureSpace` instance -/

/-- The volume of the upper half-space model of hyperbolic space is its Riemannian volume, as for
the upper half-plane `UpperHalfPlane`. -/
instance instMeasureSpace : MeasureSpace (UpperHalfSpace E) where
  volume := riemannianVolume J (UpperHalfSpace E)

/-- The measure `volume` on the upper half-space is the Riemannian volume of the hyperbolic
metric. -/
theorem volume_eq_riemannianVolume :
    (volume : Measure (UpperHalfSpace E)) = riemannianVolume J (UpperHalfSpace E) :=
  (rfl)

instance : IsLocallyFiniteMeasure (volume : Measure (UpperHalfSpace E)) :=
  isLocallyFiniteMeasure_riemannianVolume

instance : (volume : Measure (UpperHalfSpace E)).IsOpenPosMeasure :=
  isOpenPosMeasure_riemannianVolume

variable [MeasurableSpace E] [BorelSpace E]

/-- The image in `E × ℝ` of the hyperbolic volume is absolutely continuous with respect to
Lebesgue measure on the half-space `{0 < t}`. -/
theorem map_coe_volume_absolutelyContinuous :
    (volume : Measure (UpperHalfSpace E)).map coe ≪ volume.restrict {p : P | 0 < p.snd} := by
  rw [volume_eq_riemannianVolume, map_coe_riemannianVolume]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure on the half-space `{0 < t}` of `E × ℝ` is absolutely continuous with respect
to the image of the hyperbolic volume, since the density `t⁻ⁿ` is positive there. -/
theorem absolutelyContinuous_map_coe_volume :
    volume.restrict {p : P | 0 < p.snd} ≪ (volume : Measure (UpperHalfSpace E)).map coe := by
  rw [volume_eq_riemannianVolume, map_coe_riemannianVolume]
  refine withDensity_absolutelyContinuous' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const (by fun_prop))] with p hp
  exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos hp _))).ne'

/-- **Lebesgue-null sets are hyperbolically null**: if a set `S ⊆ E × ℝ` has Lebesgue measure
zero, then the points of the upper half-space lying in `S` have hyperbolic volume zero. -/
theorem volume_preimage_coe_null {S : Set P} (hS : volume S = 0) :
    volume (coe ⁻¹' S : Set (UpperHalfSpace E)) = 0 := by
  rw [← measurableEmbedding_coe.map_apply]
  exact map_coe_volume_absolutelyContinuous
    (nonpos_iff_eq_zero.mp (hS ▸ Measure.restrict_apply_le _ S))

/-! ### Hyperbolic three-space -/

/-- **The volume form of hyperbolic three-space**: the volume of `ℍ³` is the pullback of Lebesgue
measure of `ℂ × ℝ` with density `t⁻³`. -/
theorem volume_eq_withDensity :
    (volume : Measure (UpperHalfSpace ℂ)) =
      (volume.comap coe).withDensity fun p ↦ ENNReal.ofReal (height p ^ 3)⁻¹ := by
  rw [volume_eq_riemannianVolume, riemannianVolume_eq_withDensity, Complex.finrank_real_complex]

/-- **The volume of a box in `ℍ³`**: for `0 < t₀` and `0 < t₁`, the points `(x + y i, t)` with
`x ∈ [x₀, x₁]`, `y ∈ [y₀, y₁]` and `t ∈ [t₀, t₁]` have volume
`(x₁ - x₀)(y₁ - y₀)(t₀⁻² - t₁⁻²) / 2`, where a negative factor counts as `0`. -/
theorem volume_setOf_fst_mem_reProdIm_and_height_mem_Icc {x₀ x₁ y₀ y₁ t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) :
    volume {p : UpperHalfSpace ℂ |
        (p : WithLp 2 (ℂ × ℝ)).fst ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ ∧ height p ∈ Icc t₀ t₁} =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) *
        ENNReal.ofReal (((t₀ ^ 2)⁻¹ - (t₁ ^ 2)⁻¹) / 2) := by
  rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_height_mem_Icc (by simp)
    (measurableSet_Icc.reProdIm measurableSet_Icc) ht₀ ht₁, Complex.volume_reProdIm,
    Real.volume_Icc, Real.volume_Icc, Complex.finrank_real_complex, Nat.cast_ofNat]

/-- **The volume of a cusp box in `ℍ³`**: for `0 < t₀`, the points `(x + y i, t)` with
`x ∈ [x₀, x₁]`, `y ∈ [y₀, y₁]` and `t₀ ≤ t` have volume `(x₁ - x₀)(y₁ - y₀) t₀⁻² / 2`, where a
negative factor counts as `0`. -/
theorem volume_setOf_fst_mem_reProdIm_and_le_height {x₀ x₁ y₀ y₁ t₀ : ℝ} (ht₀ : 0 < t₀) :
    volume {p : UpperHalfSpace ℂ |
        (p : WithLp 2 (ℂ × ℝ)).fst ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ ∧ t₀ ≤ height p} =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) * ENNReal.ofReal ((t₀ ^ 2)⁻¹ / 2) := by
  rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_le_height (by simp)
    (measurableSet_Icc.reProdIm measurableSet_Icc) ht₀, Complex.volume_reProdIm,
    Real.volume_Icc, Real.volume_Icc, Complex.finrank_real_complex, Nat.cast_ofNat]

/-- **The volume above the unit hemisphere in `ℍ³`**: over a measurable subset `A` of the open
unit disc, the points `(w, t)` on or outside the unit hemisphere, `|w|² + t² ≥ 1`, have volume
`∫_A 1 / (2 (1 - |w|²)) dw`. -/
theorem volume_setOf_fst_mem_and_one_le_sq_norm_add_height_sq {A : Set ℂ} (hA : MeasurableSet A)
    (hA₁ : ∀ w ∈ A, ‖w‖ < 1) :
    volume {p : UpperHalfSpace ℂ | (p : WithLp 2 (ℂ × ℝ)).fst ∈ A ∧
        1 ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2} =
      ∫⁻ w in A, ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ / 2) := by
  have hpos : ∀ w ∈ A, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦
    sub_pos.2 ((sq_lt_one_iff₀ (norm_nonneg w)).2 (hA₁ w hw))
  have hset : {p : UpperHalfSpace ℂ | (p : WithLp 2 (ℂ × ℝ)).fst ∈ A ∧
      1 ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2} =
      {p : UpperHalfSpace ℂ | (p : WithLp 2 (ℂ × ℝ)).fst ∈ A ∧
        √(1 - ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2) ≤ height p} := by
    ext p
    simp only [mem_ofPred_eq, Real.sqrt_le_left (height_pos p).le, sub_le_iff_le_add']
  rw [hset, volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_apply_le_height
    (f := fun w : ℂ ↦ √(1 - ‖w‖ ^ 2)) (by simp) hA (by fun_prop)
    fun w hw ↦ Real.sqrt_pos.2 (hpos w hw), Complex.finrank_real_complex]
  refine setLIntegral_congr_fun hA fun w hw ↦ ?_
  rw [Real.sq_sqrt (hpos w hw).le, Nat.cast_ofNat]

end TauCeti.UpperHalfSpace
