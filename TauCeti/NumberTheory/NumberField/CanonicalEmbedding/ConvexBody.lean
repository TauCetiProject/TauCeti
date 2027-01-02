/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Closed-ball boxes and the closed unit ball in the mixed space

Mathlib's `NumberField.mixedEmbedding.convexBodyLT` cuts out the open product of balls
`‖x w‖ < f w` in `mixedSpace K` and computes its volume in `convexBodyLT_volume`.
Geometry-of-numbers arguments on compact bodies, such as the archimedean halves of approximation
domains, instead impose closed inequalities `normAtPlace w x ≤ f w` at the infinite places.

Because closed and open balls in `ℝ` and `ℂ` have the same Lebesgue measure at nonnegative radii,
the closed box `{x : mixedSpace K | ∀ w, normAtPlace w x ≤ f w}` has the same volume formula
`convexBodyLTFactor K * ∏ w, f w ^ mult w` whenever `f` is nonnegative, and is empty if `f` takes a
negative value at some infinite place. The proof of `volume_setOf_forall_normAtPlace_le` is adapted
from Mathlib's `NumberField.mixedEmbedding.convexBodyLT_volume` (Xavier Roblot, Apache 2.0),
replacing `volume_ball` with `volume_closedBall`.

When `f` is the constant radius `r`, the box coincides with `Metric.closedBall (0 : mixedSpace K) r`
(`TauCeti.NumberField.mixedEmbedding.closedBall_zero_eq_setOf_forall_normAtPlace_le`). Specializing
`r = 1` and using `2 ≤ π` yields the signature lower bound
`2 ^ r₁ * 2 ^ r₂ ≤ volume.real (Metric.closedBall (0 : mixedSpace K) 1)`.

## Main results

* `NumberField.mixedEmbedding.minkowskiBound_eq_ofReal`: the Minkowski bound of a fractional ideal
  `I` is `N(I) * 2 ^ (r₁ + r₂) * √|discr K|`.
* `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_le`: Minkowski's theorem for a fractional
  ideal and a closed box. If `minkowskiBound K I` is at most the volume of the box, then `I` has a
  nonzero element `a` with `w a ≤ f w` at every infinite place.
* `NumberField.mixedEmbedding.minkowskiBound_le_volume_setOf_forall_normAtPlace_le`: the box reaches
  the Minkowski bound of `I` when `N(I) * (2 / π) ^ r₂ * √|discr K| ≤ ∏ w, f w ^ mult w`.
* `NumberField.mixedEmbedding.setOf_forall_normAtPlace_le_eq_prod`: the set
  `{x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ f w}` is the product of the closed
  balls of radii `f w` at the real and complex places.
* `NumberField.mixedEmbedding.coe_convexBodyLTFactor`: the coercion of `convexBodyLTFactor K` to `ℝ`
  is `2 ^ nrRealPlaces K * π ^ nrComplexPlaces K`.
* `NumberField.mixedEmbedding.two_le_convexBodyLTFactor`: `convexBodyLTFactor K` is at least `2`.
* `NumberField.mixedEmbedding.volume_setOf_forall_normAtPlace_le` and
  `NumberField.mixedEmbedding.volume_real_setOf_forall_normAtPlace_le`: its `ℝ≥0∞`-valued volume
  (unconditionally, since `ENNReal.ofReal` vanishes on negative radii) and its `ℝ`-valued volume for
  nonnegative `f`.
* `NumberField.mixedEmbedding.setOf_forall_normAtPlace_le_eq_empty_of_neg`: if `f w < 0` at
  some infinite place `w`, the box is empty.
* `TauCeti.NumberField.mixedEmbedding.closedBall_zero_eq_setOf_forall_normAtPlace_le`:
  `Metric.closedBall (0 : mixedSpace K) r` equals `{x | ∀ w, normAtPlace w x ≤ r}`.
* `TauCeti.NumberField.mixedEmbedding.two_pow_mul_two_pow_le_volume_real_closedBall`:
  `2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K` is at most
  `volume.real (Metric.closedBall (0 : mixedSpace K) 1)`.
* `TauCeti.NumberField.mixedEmbedding.norm_le_convexBodySumFun_div_pow`: the norm of `x` is at most
  `((∑ w, mult w * normAtPlace w x) / n) ^ n`, where `n = [K : ℚ]`.
-/

public section

open ENNReal MeasureTheory Metric NNReal NumberField NumberField.InfinitePlace

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K]

/-- The set of points of `mixedSpace K` bounded at every infinite place `w` by `f w` is the product
of the closed balls of radii `f w` at the real and complex places. -/
theorem setOf_forall_normAtPlace_le_eq_prod (f : InfinitePlace K → ℝ) :
    {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ f w} =
      (Set.univ.pi fun w : {w : InfinitePlace K // IsReal w} ↦ closedBall 0 (f w.val)) ×ˢ
      (Set.univ.pi fun w : {w : InfinitePlace K // IsComplex w} ↦ closedBall 0 (f w.val)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
    mem_closedBall_zero_iff]
  refine ⟨fun hx ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩, fun ⟨h₁, h₂⟩ w ↦ ?_⟩
  · simpa only [normAtPlace_apply_of_isReal w.property, Real.norm_eq_abs] using hx w.val
  · simpa only [normAtPlace_apply_of_isComplex w.property] using hx w.val
  · by_cases hw : IsReal w
    · simpa only [normAtPlace_apply_of_isReal hw, Real.norm_eq_abs] using h₁ ⟨w, hw⟩
    · have hwc : IsComplex w := not_isReal_iff_isComplex.mp hw
      simpa only [normAtPlace_apply_of_isComplex hwc] using h₂ ⟨w, hwc⟩

/-- If `f w < 0` at some infinite place `w`, the closed-ball box `{x | ∀ w, normAtPlace u x ≤ f u}`
is empty. -/
theorem setOf_forall_normAtPlace_le_eq_empty_of_neg {f : InfinitePlace K → ℝ}
    {w : InfinitePlace K} (hw : f w < 0) :
    {x : mixedSpace K | ∀ u : InfinitePlace K, normAtPlace u x ≤ f u} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    ((normAtPlace_nonneg w x).trans (hx w)).not_gt hw

variable [NumberField K]

/-- The coercion of `convexBodyLTFactor K` to `ℝ` is
`2 ^ nrRealPlaces K * π ^ nrComplexPlaces K`. -/
theorem coe_convexBodyLTFactor :
    (convexBodyLTFactor K : ℝ) = 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
  simp [convexBodyLTFactor]

variable (K) in
/-- `convexBodyLTFactor K` is at least `2`, because `K` has an infinite place and `2 ≤ π`. -/
theorem two_le_convexBodyLTFactor : 2 ≤ convexBodyLTFactor K := by
  rw [← NNReal.coe_le_coe, coe_convexBodyLTFactor, NNReal.coe_ofNat]
  have hcard : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_pos
  calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
    _ ≤ 2 ^ (nrRealPlaces K + nrComplexPlaces K) := pow_le_pow_right₀ one_le_two hcard
    _ = 2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K := pow_add _ _ _
    _ ≤ 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
      gcongr
      exact Real.two_le_pi

-- Adapted from `NumberField.mixedEmbedding.convexBodyLT_volume` in Mathlib.
open scoped Classical in
/-- **Volume of a closed-ball box in the mixed space.** The set of points `x : mixedSpace K` with
`normAtPlace w x ≤ f w` at every infinite place has volume
`convexBodyLTFactor K * ∏ w, ENNReal.ofReal (f w) ^ mult w` (vanishing automatically via
`ENNReal.ofReal` if `f w < 0` at some place). -/
theorem volume_setOf_forall_normAtPlace_le (f : InfinitePlace K → ℝ) :
    volume {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ f w} =
      convexBodyLTFactor K * ∏ w, ENNReal.ofReal (f w) ^ mult w := by
  rw [setOf_forall_normAtPlace_le_eq_prod]
  calc
    _ = (∏ x : {w // IsReal w}, ENNReal.ofReal (2 * f x.val)) *
          ∏ x : {w // IsComplex w}, ENNReal.ofReal (f x.val) ^ 2 * NNReal.pi := by
      simp_rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi,
        Real.volume_closedBall, Complex.volume_closedBall]
    _ = ((2 : ℝ≥0) ^ nrRealPlaces K *
          ∏ x : {w // IsReal w}, ENNReal.ofReal (f x.val)) *
          ((∏ x : {w // IsComplex w}, ENNReal.ofReal (f x.val) ^ 2) *
            NNReal.pi ^ nrComplexPlaces K) := by
      simp_rw [ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, ofReal_ofNat, coe_ofNat]
    _ = convexBodyLTFactor K * ((∏ x : {w // IsReal w}, ENNReal.ofReal (f x.val)) *
          ∏ x : {w // IsComplex w}, ENNReal.ofReal (f x.val) ^ 2) := by
      simp_rw [convexBodyLTFactor, coe_mul, ENNReal.coe_pow]
      ring
    _ = convexBodyLTFactor K * ∏ w, ENNReal.ofReal (f w) ^ mult w := by
      simp_rw [prod_eq_prod_mul_prod, mult_isReal, mult_isComplex, pow_one]

open scoped Classical in
/-- **Real-valued volume of a closed-ball box in the mixed space.** For nonnegative radii `f w`,
the real volume of `{x : mixedSpace K | ∀ w, normAtPlace w x ≤ f w}` is
`2 ^ nrRealPlaces K * π ^ nrComplexPlaces K * ∏ w, f w ^ mult w`. -/
theorem volume_real_setOf_forall_normAtPlace_le {f : InfinitePlace K → ℝ} (hf : ∀ w, 0 ≤ f w) :
    volume.real {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ f w} =
      2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * ∏ w, f w ^ mult w := by
  rw [measureReal_def, volume_setOf_forall_normAtPlace_le, ENNReal.toReal_mul, coe_toReal,
    coe_convexBodyLTFactor, ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun w _ ↦ by rw [ENNReal.toReal_pow, toReal_ofReal (hf w)]

open scoped nonZeroDivisors in
/-- The Minkowski bound of a fractional ideal `I` is `N(I) * 2 ^ (r₁ + r₂) * √|discr K|`, where
`(r₁, r₂)` is the signature of `K`. -/
theorem minkowskiBound_eq_ofReal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
      2 ^ (nrRealPlaces K + nrComplexPlaces K) * √|(discr K : ℝ)|) := by
  classical
  have hN : (0 : ℝ) ≤ FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg _
  have hsqrt : ENNReal.ofReal √|(discr K : ℝ)| = NNReal.sqrt ‖discr K‖₊ := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  have hofReal : ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
      2 ^ (nrRealPlaces K + nrComplexPlaces K) * √|(discr K : ℝ)|) =
      ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) *
        2 ^ (nrRealPlaces K + nrComplexPlaces K) * NNReal.sqrt ‖discr K‖₊ := by
    rw [ENNReal.ofReal_mul (mul_nonneg hN (by positivity)), ENNReal.ofReal_mul hN,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, hsqrt]
  have htwo : (2 : ℝ≥0∞) ^ nrComplexPlaces K =
      2⁻¹ ^ nrComplexPlaces K * (2 ^ 2) ^ nrComplexPlaces K := by
    rw [← mul_pow, pow_two, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_mul]
  rw [hofReal, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  rw [mixedEmbedding.finrank, ← card_add_two_mul_card_eq_rank]
  simp only [pow_add, pow_mul, htwo]
  ring

open scoped Classical nonZeroDivisors in
/-- **Minkowski's theorem for a fractional ideal and a closed box.** If `minkowskiBound K I` is at
most the volume of the box `{x | ∀ w, normAtPlace w x ≤ f w}`, then the fractional ideal `I` has a
nonzero element `a` with `w a ≤ f w` at every infinite place `w`. This is the closed version of
`NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt`: equality of the volumes suffices. -/
theorem exists_ne_zero_mem_ideal_le (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {f : InfinitePlace K → ℝ}
    (h : minkowskiBound K I ≤ volume {x : mixedSpace K | ∀ w, normAtPlace w x ≤ f w}) :
    ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧ ∀ w : InfinitePlace K, w a ≤ f w := by
  set L := Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K I))
  set B := {x : mixedSpace K | ∀ w, normAtPlace w x ≤ f w} with hB
  have hfund := ZSpan.isAddFundamentalDomain' (fractionalIdealLatticeBasis K I) volume
  -- The subtypes of `L.toAddSubgroup` and `L` agree definitionally, so the instances on `L`
  -- transfer, as in Mathlib's `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt`.
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have hsymm : ∀ x ∈ B, -x ∈ B := fun x hx w ↦ by
    simpa only [normAtPlace_neg] using hx w
  have hconv : Convex ℝ B := by
    rw [hB, setOf_forall_normAtPlace_le_eq_prod]
    exact (convex_pi fun _ _ ↦ convex_closedBall _ _).prod
      (convex_pi fun _ _ ↦ convex_closedBall _ _)
  have hcpt : IsCompact B := by
    rw [hB, setOf_forall_normAtPlace_le_eq_prod]
    exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  obtain ⟨⟨x, hx⟩, hx0, hxf⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    hfund hsymm hconv hcpt h
  rw [Submodule.mem_toAddSubgroup, mem_span_fractionalIdealLatticeBasis] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨a, ha, by simpa using hx0, fun w ↦ ?_⟩
  simpa only [Set.mem_ofPred_eq, normAtPlace_apply] using hxf w

open scoped Classical nonZeroDivisors in
/-- **The Minkowski bound and a closed box.** For nonnegative radii `f`, the box
`{x | ∀ w, normAtPlace w x ≤ f w}` has volume at least `minkowskiBound K I` as soon as
`N(I) * (2 / π) ^ r₂ * √|discr K| ≤ ∏ w, f w ^ mult w`, where `r₂` is the number of complex places
of `K`. Combined with `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_le`, this produces a
nonzero element `a ∈ I` with `w a ≤ f w` at every infinite place. -/
theorem minkowskiBound_le_volume_setOf_forall_normAtPlace_le (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {f : InfinitePlace K → ℝ} (hf : ∀ w, 0 ≤ f w)
    (h : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
      ((2 / Real.pi) ^ nrComplexPlaces K * √|(discr K : ℝ)|) ≤ ∏ w, f w ^ mult w) :
    minkowskiBound K I ≤ volume {x : mixedSpace K | ∀ w, normAtPlace w x ≤ f w} := by
  rw [minkowskiBound_eq_ofReal, volume_setOf_forall_normAtPlace_le, ← ofReal_coe_nnreal,
    coe_convexBodyLTFactor]
  simp_rw [← ofReal_pow (hf _)]
  rw [← ofReal_prod_of_nonneg fun w _ ↦ pow_nonneg (hf w) _, ← ofReal_mul (by positivity)]
  refine ofReal_le_ofReal ?_
  calc (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        2 ^ (nrRealPlaces K + nrComplexPlaces K) * √|(discr K : ℝ)|
      = 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
            ((2 / Real.pi) ^ nrComplexPlaces K * √|(discr K : ℝ)|)) := by
        rw [div_pow, pow_add]
        field_simp
    _ ≤ 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * ∏ w, f w ^ mult w := by gcongr

end NumberField.mixedEmbedding

open NumberField.mixedEmbedding

namespace TauCeti.NumberField.mixedEmbedding

open scoped Classical in
/-- In `mixedSpace K`, the closed ball of radius `r` around `0` is the uniform closed-ball box
`{x | ∀ w, normAtPlace w x ≤ r}`. -/
theorem closedBall_zero_eq_setOf_forall_normAtPlace_le {K : Type*} [Field K] [NumberField K]
    (r : ℝ) :
    closedBall (0 : mixedSpace K) r =
      {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ r} := by
  ext x
  simp [norm_eq_sup'_normAtPlace]

open scoped Classical in
/-- The real volume of the closed unit ball of `mixedSpace K` is at least `2 ^ r₁ * 2 ^ r₂`,
where `(r₁, r₂)` is the signature of `K`. -/
theorem two_pow_mul_two_pow_le_volume_real_closedBall (K : Type*) [Field K] [NumberField K] :
    (2 : ℝ) ^ nrRealPlaces K * 2 ^ nrComplexPlaces K ≤
      volume.real (closedBall (0 : mixedSpace K) 1) := by
  rw [closedBall_zero_eq_setOf_forall_normAtPlace_le,
    volume_real_setOf_forall_normAtPlace_le fun _ ↦ zero_le_one]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  gcongr
  exact Real.two_le_pi

/-- **The norm and the weighted sum of the absolute values**: the norm of a point `x` of the mixed
space is at most `((∑ w, mult w * normAtPlace w x) / n) ^ n` for `n = [K : ℚ]`, by the inequality of
arithmetic and geometric means. -/
theorem norm_le_convexBodySumFun_div_pow {K : Type*} [Field K] [NumberField K]
    (x : mixedSpace K) :
    mixedEmbedding.norm x ≤ (convexBodySumFun x / Module.finrank ℚ K) ^ Module.finrank ℚ K := by
  have hn : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ w : InfinitePlace K, (mult w : ℝ) = Module.finrank ℚ K := by
    exact_mod_cast sum_mult_eq
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun w ↦ (mult w : ℝ))
    (fun w ↦ normAtPlace w x) (fun _ _ ↦ Nat.cast_nonneg _) (by rwa [hsum])
    fun w _ ↦ normAtPlace_nonneg w x
  simp_rw [hsum, Real.rpow_natCast, ← mixedEmbedding.norm_apply] at h
  exact ((Real.rpow_inv_le_iff_of_pos (mixedEmbedding.norm_nonneg x)
    (div_nonneg (convexBodySumFun_nonneg x) hn.le) hn).1 h).trans_eq (Real.rpow_natCast _ _)

end TauCeti.NumberField.mixedEmbedding
