/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic

/-!
# Stretched Euclidean balls in the mixed space, and their Minkowski threshold

Let `K` be a number field of degree `n` with `r₂` complex places. For `t : ℝ` the points `x` of
the mixed space `ℝ ^ r₁ × ℂ ^ r₂` with

```text
((∑ w, [K_w : ℝ] * |x_w| ^ 2) / n) ^ (n / 2) ≤ t
```

form a Euclidean ball `B_t`, for the Euclidean structure in which a complex coordinate counts
twice. It is normalised by the norm: by the inequality of arithmetic and geometric means,
`|N(x)| ≤ t` on `B_t`. A family `ξ` of nonzero real numbers indexed by the infinite places
stretches it to `ξ B_t`, on which `|N(x)| ≤ t * |∏ w, ξ w ^ [K_w : ℝ]|`. This is the convex body
`NumberField.mixedEmbedding.convexBodySumSq ξ t`, a companion of Mathlib's `convexBodyLT` (the
absolute values are bounded one by one) and `convexBodySum` (their sum is bounded).

Minkowski's theorem for these bodies has the threshold

```text
d_K = 2 ^ n * Γ(n / 2 + 1) * √|Δ_K| / (π * n) ^ (n / 2),
```

the constant `NumberField.mixedEmbedding.convexBodySumSqConst K`: the volume of `ξ B_t` is
`2 ^ n` times the covolume of `𝓞 K` times `t * |∏ w, ξ w ^ [K_w : ℝ]| / d_K`. So a fractional
ideal `I` with `N(I) * d_K ≤ t` has a nonzero element in each `ξ B_t` with
`|∏ w, ξ w ^ [K_w : ℝ]| = 1`. For `I = 𝓞 K` such an element has norm at least one, and therefore
`1 ≤ d_K`.

The volume is Mathlib's volume on the mixed space, which is Lebesgue measure `dx dy` on a complex
coordinate. For the measure `2 dx dy`, also common in this context, the volume of the body and the
covolume of `𝓞 K` are both multiplied by `2 ^ r₂`, and `d_K` is the same.

## Main definitions

* `NumberField.mixedEmbedding.convexBodySumSq ξ t`: the stretched ball `ξ B_t`.
* `NumberField.mixedEmbedding.convexBodySumSqConst K`: the constant `d_K`.

## Main results

* `NumberField.mixedEmbedding.mul_mem_convexBodySumSq_iff` and
  `NumberField.mixedEmbedding.convexBodySumSq_eq_image_mul`: multiplication by a point of nonzero
  norm stretches these bodies, and `ξ B_t` is the image of `B_t` under multiplication by `ξ`.
* `NumberField.mixedEmbedding.convex_convexBodySumSq`,
  `NumberField.mixedEmbedding.isCompact_convexBodySumSq`,
  `NumberField.mixedEmbedding.neg_mem_convexBodySumSq`: they are convex, compact and symmetric.
* `NumberField.mixedEmbedding.norm_le_of_mem_convexBodySumSq`: the bound for the norm on `ξ B_t`.
* `NumberField.mixedEmbedding.volume_real_convexBodySumSq` and
  `NumberField.mixedEmbedding.volume_real_convexBodySumSq_eq_covolume`: the volume of `ξ B_t`.
* `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_mem_convexBodySumSq`: Minkowski's theorem
  for a fractional ideal and `ξ B_t`.
* `NumberField.mixedEmbedding.one_le_convexBodySumSqConst`: `1 ≤ d_K`.

## References

* R. P. Groenewegen, *Bounds for computing the tame kernel*, Math. Comp. **73** (2004),
  1443–1458, Lemma 6 (these balls, their stretches and the constant `d_K`).
-/

public section

open MeasureTheory Module Metric NumberField NumberField.InfinitePlace
open TauCeti.NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ξ : InfinitePlace K → ℝ} {t : ℝ}

/-! ### The stretched balls -/

/-- The **stretched Euclidean ball** `ξ B_t` of the mixed space of a number field `K` of degree `n`:
the points `x` with `((∑ w, mult w * (|x_w| / ξ w) ^ 2) / n) ^ (n / 2) ≤ t`. The exponent `n / 2`
makes `t` a bound for the norm of `x` when `|∏ w, ξ w ^ mult w| = 1`
(`NumberField.mixedEmbedding.norm_le_of_mem_convexBodySumSq`). -/
noncomputable def convexBodySumSq (ξ : InfinitePlace K → ℝ) (t : ℝ) : Set (mixedSpace K) :=
  {x | ((∑ w, mult w * (normAtPlace w x / ξ w) ^ 2) / finrank ℚ K) ^ ((finrank ℚ K : ℝ) / 2) ≤ t}

theorem mem_convexBodySumSq {x : mixedSpace K} :
    x ∈ convexBodySumSq ξ t ↔
      ((∑ w, mult w * (normAtPlace w x / ξ w) ^ 2) / finrank ℚ K) ^ ((finrank ℚ K : ℝ) / 2) ≤ t :=
  Iff.rfl

/-- For `0 ≤ t` the stretched ball is cut out by the quadratic inequality
`∑ w, mult w * (|x_w| / ξ w) ^ 2 ≤ n * t ^ (2 / n)`, where `n = [K : ℚ]`. -/
theorem mem_convexBodySumSq_iff_sum_le (ht : 0 ≤ t) {x : mixedSpace K} :
    x ∈ convexBodySumSq ξ t ↔
      ∑ w, mult w * (normAtPlace w x / ξ w) ^ 2 ≤ finrank ℚ K * t ^ (2 / (finrank ℚ K : ℝ)) := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [mem_convexBodySumSq, ← Real.le_rpow_inv_iff_of_pos (by positivity) ht (by positivity),
    inv_div, div_le_iff₀' hn]

theorem convexBodySumSq_eq_empty_of_neg (ht : t < 0) : convexBodySumSq ξ t = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ (ht.trans_le (by positivity)).not_ge hx

/-- The stretched balls are symmetric about the origin. -/
theorem neg_mem_convexBodySumSq {x : mixedSpace K} (hx : x ∈ convexBodySumSq ξ t) :
    -x ∈ convexBodySumSq ξ t := by
  simpa only [mem_convexBodySumSq, normAtPlace_neg] using hx

/-- Multiplication by a point `c` of nonzero norm carries `ξ B_t` to `(|c| ξ) B_t`. -/
theorem mul_mem_convexBodySumSq_iff {c : mixedSpace K} (hc : mixedEmbedding.norm c ≠ 0)
    {x : mixedSpace K} :
    c * x ∈ convexBodySumSq (fun w ↦ normAtPlace w c * ξ w) t ↔ x ∈ convexBodySumSq ξ t := by
  rw [mixedEmbedding.norm_ne_zero_iff] at hc
  simp [mem_convexBodySumSq, mul_div_mul_left _ _ (hc _)]

/-- Only the absolute values of the stretching factors matter. -/
@[simp]
theorem convexBodySumSq_abs (ξ : InfinitePlace K → ℝ) (t : ℝ) :
    convexBodySumSq (fun w ↦ |ξ w|) t = convexBodySumSq ξ t := by
  ext x
  simp [mem_convexBodySumSq, div_pow]

/-- **The stretched ball is a stretch of the ball**: `ξ B_t` is the image of `B_t` under
multiplication by the point of the mixed space with real coordinates `ξ`. -/
theorem convexBodySumSq_eq_image_mul (hξ : ∀ w, ξ w ≠ 0) :
    convexBodySumSq ξ t = (mixedSpaceOfRealSpace ξ * ·) '' convexBodySumSq 1 t := by
  have h : mixedSpaceOfRealSpace (fun w ↦ (ξ w)⁻¹) * mixedSpaceOfRealSpace ξ =
      (1 : mixedSpace K) := by
    ext w <;> simp [mixedSpaceOfRealSpace_apply, hξ]
  rw [Set.image_eq_preimage_of_inverse (g := (mixedSpaceOfRealSpace (fun w ↦ (ξ w)⁻¹) * ·))
    (fun x ↦ by dsimp only; rw [← mul_assoc, h, one_mul])
    fun x ↦ by dsimp only; rw [← mul_assoc, mul_comm (mixedSpaceOfRealSpace ξ), h, one_mul]]
  ext x
  simp [mem_convexBodySumSq, div_eq_inv_mul, mul_pow, abs_inv]

/-- The quadratic form of the stretched ball is the Euclidean length after multiplication by
`√(mult w) / ξ w` at every place. -/
private theorem mixedInner_stretch_self (ξ : InfinitePlace K → ℝ) (x : mixedSpace K) :
    mixedInner K (mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) * x)
      (mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) * x) =
      ∑ w, mult w * (normAtPlace w x / ξ w) ^ 2 := by
  rw [mixedInner_self_eq_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_mul, normAtPlace_mixedSpaceOfRealSpace_eq_abs, mul_pow, sq_abs, div_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

variable (K) in
private theorem prod_sqrt_mult_pow_mult :
    ∏ w : InfinitePlace K, √(mult w) ^ mult w = 2 ^ nrComplexPlaces K := by
  classical
  simp [prod_eq_prod_mul_prod, mult_isReal, mult_isComplex]

/-- **The norm on a stretched ball**: `|N(x)| ≤ t * |∏ w, ξ w ^ mult w|` on `ξ B_t`, by the
inequality of arithmetic and geometric means. -/
theorem norm_le_of_mem_convexBodySumSq (hξ : ∀ w, ξ w ≠ 0) {x : mixedSpace K}
    (hx : x ∈ convexBodySumSq ξ t) :
    mixedEmbedding.norm x ≤ t * |∏ w, ξ w ^ mult w| := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hP : 0 < |∏ w, ξ w ^ mult w| :=
    abs_pos.2 (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hξ w))
  have hN : 0 ≤ mixedEmbedding.norm x / |∏ w, ξ w ^ mult w| :=
    div_nonneg (mixedEmbedding.norm_nonneg x) hP.le
  have h4 : (4 : ℝ) ^ nrComplexPlaces K = (2 ^ nrComplexPlaces K) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h := finrank_mul_rpow_le_mixedInner_self K
    (mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) * x)
  rw [mixedInner_stretch_self, ← le_div_iff₀' hn, map_mul, norm_mixedSpaceOfRealSpace] at h
  simp_rw [div_pow _ _ (mult _), Finset.prod_div_distrib, prod_sqrt_mult_pow_mult] at h
  rw [abs_div, abs_of_pos (by positivity), h4, ← div_pow, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_left₀ _ (by positivity)] at h
  rw [← div_le_iff₀ hP]
  refine le_trans ?_ (mem_convexBodySumSq.1 hx)
  calc mixedEmbedding.norm x / |∏ w, ξ w ^ mult w|
      = (((mixedEmbedding.norm x / |∏ w, ξ w ^ mult w|) ^ 2) ^ (finrank ℚ K : ℝ)⁻¹) ^
          ((finrank ℚ K : ℝ) / 2) := by
        rw [← Real.rpow_mul (sq_nonneg _), inv_mul_eq_div, div_div_cancel_left₀ hn.ne',
          ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq hN]
    _ ≤ _ := by gcongr

open scoped Classical in
/-- For `0 ≤ t` the stretched ball is the preimage of a ball of Mathlib's Euclidean model of the
mixed space under multiplication by `√(mult w) / ξ w` at every place. -/
private theorem convexBodySumSq_eq_preimage (ht : 0 ≤ t) :
    convexBodySumSq ξ t = (mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) * ·) ⁻¹'
      ((euclidean.toMixed K).symm ⁻¹'
        closedBall 0 √(finrank ℚ K * t ^ (2 / (finrank ℚ K : ℝ)))) := by
  ext x
  rw [mem_convexBodySumSq_iff_sum_le ht, Set.mem_preimage, Set.mem_preimage,
    mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) (by positivity),
    ← real_inner_self_eq_norm_sq, ← mixedInner_toMixed, ContinuousLinearEquiv.apply_symm_apply,
    mixedInner_stretch_self]

open scoped Classical in
/-- For `0 ≤ t` and nonzero stretching factors, the stretched ball is the image of a ball of
Mathlib's Euclidean model under multiplication by `ξ w / √(mult w)` at every place. -/
private theorem convexBodySumSq_eq_image (hξ : ∀ w, ξ w ≠ 0) (ht : 0 ≤ t) :
    convexBodySumSq ξ t = (mixedSpaceOfRealSpace (fun w ↦ ξ w / √(mult w)) * ·) ''
      ((euclidean.toMixed K).symm ⁻¹'
        closedBall 0 √(finrank ℚ K * t ^ (2 / (finrank ℚ K : ℝ)))) := by
  have h : mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) *
      mixedSpaceOfRealSpace (fun w ↦ ξ w / √(mult w)) = (1 : mixedSpace K) := by
    ext w <;> simp [mixedSpaceOfRealSpace_apply, hξ]
  rw [convexBodySumSq_eq_preimage ht, Set.image_eq_preimage_of_inverse
    (g := (mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) * ·))
    (fun x ↦ by dsimp only; rw [← mul_assoc, h, one_mul])
    fun x ↦ by dsimp only; rw [← mul_assoc, mul_comm (mixedSpaceOfRealSpace _), h, one_mul]]

/-- The stretched balls are convex. -/
theorem convex_convexBodySumSq (ξ : InfinitePlace K → ℝ) (t : ℝ) :
    Convex ℝ (convexBodySumSq ξ t) := by
  classical
  rcases lt_or_ge t 0 with ht | ht
  · rw [convexBodySumSq_eq_empty_of_neg ht]
    exact convex_empty
  · rw [convexBodySumSq_eq_preimage ht]
    exact ((convex_closedBall _ _).linear_preimage
      (euclidean.toMixed K).symm.toLinearMap).linear_preimage (LinearMap.mulLeft ℝ _)

/-- The stretched balls are compact. -/
theorem isCompact_convexBodySumSq (hξ : ∀ w, ξ w ≠ 0) (t : ℝ) :
    IsCompact (convexBodySumSq ξ t) := by
  classical
  rcases lt_or_ge t 0 with ht | ht
  · rw [convexBodySumSq_eq_empty_of_neg ht]
    exact isCompact_empty
  · rw [convexBodySumSq_eq_image hξ ht]
    exact ((euclidean.toMixed K).symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall _ _)).image (continuous_const_mul _)

open scoped Classical in
/-- **The volume of a stretched ball**: for `n = [K : ℚ]` the volume of `ξ B_t` is
`2 ^ (-r₂) * ((π * n) ^ (n / 2) / Γ(n / 2 + 1)) * (t * |∏ w, ξ w ^ mult w|)`. -/
theorem volume_real_convexBodySumSq (hξ : ∀ w, ξ w ≠ 0) (ht : 0 ≤ t) :
    volume.real (convexBodySumSq ξ t) =
      2⁻¹ ^ nrComplexPlaces K * ((Real.pi * finrank ℚ K) ^ ((finrank ℚ K : ℝ) / 2) /
        Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1)) * (t * |∏ w, ξ w ^ mult w|) := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [convexBodySumSq_eq_image hξ ht, measureReal_def, volume_image_mul_left,
    (euclidean.volumePreserving_toMixed_symm K).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, InnerProductSpace.volume_closedBall,
    euclidean.finrank, norm_mixedSpaceOfRealSpace]
  simp_rw [div_pow, Finset.prod_div_distrib, prod_sqrt_mult_pow_mult, abs_div]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),
    Real.pow_sqrt_eq_rpow (by positivity), Real.pow_sqrt_eq_rpow Real.pi_pos.le,
    Real.mul_rpow hn.le (by positivity),
    Real.mul_rpow Real.pi_pos.le hn.le, ← Real.rpow_mul ht, div_mul_div_cancel₀ hn.ne',
    div_self two_ne_zero, Real.rpow_one, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _), inv_pow]
  ring

/-! ### The Minkowski threshold -/

variable (K) in
/-- The **Minkowski threshold of the stretched balls** of a number field `K` of degree `n`:
`d_K = 2 ^ n * Γ(n / 2 + 1) * √|Δ_K| / (π * n) ^ (n / 2)`. A fractional ideal `I` has a nonzero
element in the ball `B_t` as soon as `N(I) * d_K ≤ t`
(`NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_mem_convexBodySumSq`). -/
noncomputable def convexBodySumSqConst : ℝ :=
  2 ^ finrank ℚ K * Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1) * √|(discr K : ℝ)| /
    (Real.pi * finrank ℚ K) ^ ((finrank ℚ K : ℝ) / 2)

variable (K) in
theorem convexBodySumSqConst_def :
    convexBodySumSqConst K = 2 ^ finrank ℚ K * Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1) *
      √|(discr K : ℝ)| / (Real.pi * finrank ℚ K) ^ ((finrank ℚ K : ℝ) / 2) :=
  (rfl)

variable (K) in
theorem convexBodySumSqConst_pos : 0 < convexBodySumSqConst K := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  rw [convexBodySumSqConst_def]
  positivity

open scoped Classical in
/-- **The volume of a stretched ball in units of the lattice `𝓞 K`**: it is `2 ^ n` times the
covolume of `𝓞 K` times `t * |∏ w, ξ w ^ mult w| / d_K`, where `n = [K : ℚ]`. -/
theorem volume_real_convexBodySumSq_eq_covolume (hξ : ∀ w, ξ w ≠ 0) (ht : 0 ≤ t) :
    volume.real (convexBodySumSq ξ t) =
      2 ^ finrank ℚ K * ZLattice.covolume (mixedEmbedding.integerLattice K) *
        (t * |∏ w, ξ w ^ mult w| / convexBodySumSqConst K) := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  rw [volume_real_convexBodySumSq hξ ht, covolume_integerLattice, convexBodySumSqConst_def]
  field_simp

open scoped nonZeroDivisors in
/-- **Minkowski's theorem for a fractional ideal and a stretched ball.** If
`N(I) * d_K ≤ t * |∏ w, ξ w ^ mult w|`, then the fractional ideal `I` has a nonzero element whose
image in the mixed space lies in `ξ B_t`. -/
theorem exists_ne_zero_mem_ideal_mem_convexBodySumSq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) * convexBodySumSqConst K ≤
      t * |∏ w, ξ w ^ mult w|) :
    ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧ mixedEmbedding K a ∈ convexBodySumSq ξ t := by
  classical
  have hI : (0 : ℝ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg _).lt_of_ne'
      (FractionalIdeal.absNorm_eq_zero_iff.not.2 I.ne_zero)
  have hd := convexBodySumSqConst_pos K
  have hpos : 0 < t * |∏ w, ξ w ^ mult w| := (mul_pos hI hd).trans_le h
  have ht : 0 ≤ t := (pos_of_mul_pos_left hpos (abs_nonneg _)).le
  have hξ := (by simpa [Finset.prod_ne_zero_iff] using hpos.ne' : t ≠ 0 ∧ ∀ w, ξ w ≠ 0).2
  obtain ⟨x, hx, hx0, hxB⟩ := ZLattice.exists_ne_zero_mem_of_two_pow_mul_covolume_le
    (mixedEmbedding.idealLattice K I) (μ := volume) (fun _ ↦ neg_mem_convexBodySumSq)
    (convex_convexBodySumSq ξ t) (isCompact_convexBodySumSq hξ t) (by
      rw [volume_real_convexBodySumSq_eq_covolume hξ ht, covolume_idealLattice,
        covolume_integerLattice, mixedEmbedding.finrank, mul_assoc (_ : ℝ) (2⁻¹ ^ _),
        mul_comm (_ : ℝ) (2⁻¹ ^ _ * _), ← mul_assoc]
      gcongr
      exact (le_div_iff₀ hd).2 h)
  obtain ⟨a, ha, rfl⟩ := (mem_idealLattice K I).1 hx
  exact ⟨a, ha, by simpa using hx0, hxB⟩

variable (K) in
/-- **The Minkowski threshold is at least one.** By Minkowski's theorem `𝓞 K` has a nonzero element
of norm at most `d_K` in absolute value, and this norm is a nonzero integer. -/
theorem one_le_convexBodySumSqConst : 1 ≤ convexBodySumSqConst K := by
  obtain ⟨a, ha, ha0, haB⟩ := exists_ne_zero_mem_ideal_mem_convexBodySumSq (K := K) (ξ := 1)
    (t := convexBodySumSqConst K) 1 (by simp)
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  have hb : 1 ≤ |Algebra.norm ℤ b| :=
    Int.one_le_abs (Algebra.norm_ne_zero_iff.2 (by simpa using ha0))
  calc (1 : ℝ) ≤ mixedEmbedding.norm (mixedEmbedding K (algebraMap (𝓞 K) K b)) := by
        rw [norm_eq_norm, ← Algebra.coe_norm_int]
        exact_mod_cast hb
    _ ≤ convexBodySumSqConst K := by
        simpa using norm_le_of_mem_convexBodySumSq (fun _ ↦ one_ne_zero) haB

/-- The Minkowski threshold of `ℚ` is `1`: the ball `B_t` is the interval `[-t, t]`. -/
@[simp]
theorem convexBodySumSqConst_rat : convexBodySumSqConst ℚ = 1 := by
  have h : Real.Gamma (1 / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [convexBodySumSqConst_def, finrank_self, Rat.numberField_discr, Nat.cast_one, h, mul_one,
    ← Real.sqrt_eq_rpow, pow_one, Int.cast_one, abs_one, Real.sqrt_one]
  field_simp

end NumberField.mixedEmbedding
