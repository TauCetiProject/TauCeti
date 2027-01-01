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
public import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult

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
`TauCeti.NumberField.mixedEmbedding.convexBodySumSq ξ t`, a companion of Mathlib's
`convexBodyLT` (the absolute values are bounded one by one) and `convexBodySum` (their sum is
bounded).

Minkowski's theorem for these bodies has the threshold

```text
d_K = 2 ^ n * Γ(n / 2 + 1) * √|Δ_K| / (π * n) ^ (n / 2),
```

the constant `TauCeti.NumberField.mixedEmbedding.convexBodySumSqConst K`: the volume of `ξ B_t` is
`2 ^ n` times the covolume of `𝓞 K` times `t * |∏ w, ξ w ^ [K_w : ℝ]| / d_K`. So a fractional
ideal `I` with `N(I) * d_K ≤ t` has a nonzero element in each `ξ B_t` with
`|∏ w, ξ w ^ [K_w : ℝ]| = 1`. The constant `d_K` is at least the classical bound
`(4 / π) ^ r₂ * (n! / n ^ n) * √|Δ_K|`, and so at least one.

The volume is Mathlib's volume on the mixed space, which is Lebesgue measure `dx dy` on a complex
coordinate. For the measure `2 dx dy`, also common in this context, the volume of the body and the
covolume of `𝓞 K` are both multiplied by `2 ^ r₂`, and `d_K` is the same.

## Main definitions

* `TauCeti.NumberField.mixedEmbedding.convexBodySumSq ξ t`: the stretched ball `ξ B_t`.
* `TauCeti.NumberField.mixedEmbedding.convexBodySumSqConst K`: the constant `d_K`.

## Main results

In the namespace `TauCeti.NumberField.mixedEmbedding`:

* `convexBodySumSq_mono_right`, `convexBodySumSq_mono_left`: the bodies grow with `t` and with
  `|ξ|`.
* `mul_mem_convexBodySumSq_iff` and `convexBodySumSq_eq_image_mul`: multiplication by a point of
  nonzero norm stretches these bodies, and `ξ B_t` is the image of `B_t` under multiplication by
  `ξ`.
* `convex_convexBodySumSq`, `isCompact_convexBodySumSq`, `neg_mem_convexBodySumSq`: they are
  convex, compact and symmetric.
* `norm_le_of_mem_convexBodySumSq`: the bound for the norm on `ξ B_t`.
* `norm_mul_sub_mul_le_of_mem_convexBodySumSq`: the norm of a difference of two products of points
  of `ξ B_t` and `ξ' B_t'` is at most `2 ^ n * (T * T')`, where `T = t * |∏ w, ξ w ^ [K_w : ℝ]|` and
  `T' = t' * |∏ w, ξ' w ^ [K_w : ℝ]|`.
* `volume_real_convexBodySumSq` and
  `volume_real_convexBodySumSq_eq_two_pow_mul_covolume_mul`: the volume of `ξ B_t`.
* `exists_ne_zero_mem_ideal_mem_convexBodySumSq`: Minkowski's theorem for a fractional ideal and
  `ξ B_t`.
* `minkowskiClassBound_le_convexBodySumSqConst` and `one_le_convexBodySumSqConst`: `d_K` is at least
  Minkowski's bound for the norms of ideals in the ideal classes, and so at least one.

## References

* R. P. Groenewegen, *Bounds for computing the tame kernel*, Math. Comp. **73** (2004),
  1443–1458, Lemma 6 (these balls, their stretches and the constant `d_K`) and Proposition 10 (the
  cross-difference).
-/

public section

open MeasureTheory Module Metric NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding

namespace TauCeti.NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ξ ξ' : InfinitePlace K → ℝ} {t t' : ℝ}

/-! ### The stretched balls -/

/-- The **stretched Euclidean ball** `ξ B_t` of the mixed space of a number field `K` of degree `n`:
the points `x` with `((∑ w, mult w * (|x_w| / ξ w) ^ 2) / n) ^ (n / 2) ≤ t`. The exponent `n / 2`
makes `t` a bound for the norm of `x` when `|∏ w, ξ w ^ mult w| = 1`
(`TauCeti.NumberField.mixedEmbedding.norm_le_of_mem_convexBodySumSq`). -/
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

/-- Only the stretched balls with `0 ≤ t` have points. -/
theorem nonneg_of_mem_convexBodySumSq {x : mixedSpace K} (hx : x ∈ convexBodySumSq ξ t) :
    0 ≤ t := by
  by_contra! ht
  simp [convexBodySumSq_eq_empty_of_neg ht] at hx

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

/-- For `0 ≤ t` the stretched ball contains the origin. -/
theorem zero_mem_convexBodySumSq (ht : 0 ≤ t) : (0 : mixedSpace K) ∈ convexBodySumSq ξ t := by
  have hn : (finrank ℚ K : ℝ) / 2 ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne') two_ne_zero
  simpa [mem_convexBodySumSq, Real.zero_rpow hn] using ht

/-- The unit ball `B_t`, without a stretch, contains `1` exactly when `1 ≤ t`. -/
@[simp]
theorem one_mem_convexBodySumSq_one_iff : (1 : mixedSpace K) ∈ convexBodySumSq 1 t ↔ 1 ≤ t := by
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  have hsum : ∑ w : InfinitePlace K, (mult w : ℝ) = finrank ℚ K := by exact_mod_cast sum_mult_eq
  simp [mem_convexBodySumSq, hsum, hn]

/-- The stretched balls grow with `t`. -/
theorem convexBodySumSq_mono_right (h : t ≤ t') :
    convexBodySumSq ξ t ⊆ convexBodySumSq ξ t' :=
  fun _ hx ↦ mem_convexBodySumSq.2 ((mem_convexBodySumSq.1 hx).trans h)

/-- The stretched balls grow with the absolute values of the nonzero stretching factors. -/
theorem convexBodySumSq_mono_left (hξ : ∀ w, ξ w ≠ 0)
    (h : ∀ w, |ξ w| ≤ |ξ' w|) : convexBodySumSq ξ t ⊆ convexBodySumSq ξ' t := by
  rw [← convexBodySumSq_abs ξ, ← convexBodySumSq_abs ξ']
  intro x hx
  rw [mem_convexBodySumSq] at hx ⊢
  refine le_trans ?_ hx
  gcongr ((∑ w, _ * (_ / ?_) ^ 2) / _) ^ _ with w
  · exact div_nonneg (normAtPlace_nonneg w x) (abs_nonneg _)
  · exact normAtPlace_nonneg w x
  · exact abs_pos.2 (hξ w)
  · exact h w

/-- **The stretched ball is a stretch of the ball**: `ξ B_t` is the image of `B_t` under
multiplication by the point of the mixed space with real coordinates `ξ`. -/
theorem convexBodySumSq_eq_image_mul (hξ : ∀ w, ξ w ≠ 0) :
    convexBodySumSq ξ t = (mixedSpaceOfRealSpace ξ * ·) '' convexBodySumSq 1 t := by
  have hc : mixedEmbedding.norm (mixedSpaceOfRealSpace ξ : mixedSpace K) ≠ 0 := by
    rwa [norm_mixedSpaceOfRealSpace, abs_ne_zero, prod_pow_mult_ne_zero_iff]
  have h : (mixedSpaceOfRealSpace ξ * ·) ⁻¹' convexBodySumSq ξ t = convexBodySumSq 1 t := by
    ext x
    simpa using mul_mem_convexBodySumSq_iff hc (ξ := 1) (t := t) (x := x)
  rw [← h, Set.image_preimage_eq _
    (IsUnit.isUnit_iff_mulLeft_bijective.1 (isUnit_iff_norm_ne_zero.2 hc)).surjective]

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

/-- The point of the mixed space with coordinates `√(mult w) / ξ w` has norm
`2 ^ r₂ / |∏ w, ξ w ^ mult w|`. -/
private theorem norm_stretch (ξ : InfinitePlace K → ℝ) :
    mixedEmbedding.norm (mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) : mixedSpace K) =
      2 ^ nrComplexPlaces K / |∏ w, ξ w ^ mult w| := by
  simp_rw [norm_mixedSpaceOfRealSpace, div_pow, Finset.prod_div_distrib, prod_sqrt_mult_pow_mult]
  rw [abs_div, abs_of_pos (by positivity)]

/-- **The norm on a stretched ball**: `|N(x)| ≤ t * |∏ w, ξ w ^ mult w|` on `ξ B_t`, by the
inequality of arithmetic and geometric means. -/
theorem norm_le_of_mem_convexBodySumSq (hξ : ∀ w, ξ w ≠ 0) {x : mixedSpace K}
    (hx : x ∈ convexBodySumSq ξ t) :
    mixedEmbedding.norm x ≤ t * |∏ w, ξ w ^ mult w| := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hP : 0 < |∏ w, ξ w ^ mult w| := abs_pos.2 (prod_pow_mult_ne_zero_iff.2 hξ)
  set N := mixedEmbedding.norm x / |∏ w, ξ w ^ mult w| with hN
  have hN0 : 0 ≤ N := div_nonneg (mixedEmbedding.norm_nonneg x) hP.le
  -- the arithmetic-geometric mean inequality for the stretched point
  have h := finrank_mul_rpow_le_mixedInner_self K
    (mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) * x)
  have hsq : (2 ^ nrComplexPlaces K / |∏ w, ξ w ^ mult w| * mixedEmbedding.norm x) ^ 2 /
      4 ^ nrComplexPlaces K = N ^ 2 := by
    rw [hN, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    field_simp
    ring
  rw [mixedInner_stretch_self, map_mul, norm_stretch, hsq, ← le_div_iff₀' hn] at h
  rw [← div_le_iff₀ hP]
  calc N = ((N ^ 2) ^ (finrank ℚ K : ℝ)⁻¹) ^ ((finrank ℚ K : ℝ) / 2) := by
        rw [← Real.rpow_mul (sq_nonneg _), ← Real.rpow_natCast_mul hN0,
          show ((2 : ℕ) : ℝ) * ((finrank ℚ K : ℝ)⁻¹ * (finrank ℚ K / 2)) = 1 by
            push_cast; field_simp, Real.rpow_one]
    _ ≤ ((∑ w, mult w * (normAtPlace w x / ξ w) ^ 2) / finrank ℚ K) ^
          ((finrank ℚ K : ℝ) / 2) := by gcongr
    _ ≤ t := mem_convexBodySumSq.1 hx

/-- The product of a point of `ξ B_t` and a point of `ξ' B_t'`, scaled back by `ξ ξ'`, has weighted
sum of absolute values at most `n * (t * t') ^ (1 / n)`, by the Cauchy–Schwarz inequality. -/
private theorem convexBodySumFun_scale_mul_le {x y : mixedSpace K}
    (hx : x ∈ convexBodySumSq ξ t) (hy : y ∈ convexBodySumSq ξ' t') :
    convexBodySumFun (mixedSpaceOfRealSpace (fun w ↦ (ξ w * ξ' w)⁻¹) * (x * y)) ≤
      finrank ℚ K * (t * t') ^ (finrank ℚ K : ℝ)⁻¹ := by
  have ht := nonneg_of_mem_convexBodySumSq hx
  have ht' := nonneg_of_mem_convexBodySumSq hy
  rw [mem_convexBodySumSq_iff_sum_le ht] at hx
  rw [mem_convexBodySumSq_iff_sum_le ht'] at hy
  have hpow {s : ℝ} (hs : 0 ≤ s) :
      s ^ (2 / (finrank ℚ K : ℝ)) = (s ^ (finrank ℚ K : ℝ)⁻¹) ^ 2 := by
    rw [← Real.rpow_mul_natCast hs]
    congr 1
    push_cast
    ring
  calc convexBodySumFun (mixedSpaceOfRealSpace (fun w ↦ (ξ w * ξ' w)⁻¹) * (x * y))
      = ∑ w, (√(mult w) * (normAtPlace w x / |ξ w|)) *
          (√(mult w) * (normAtPlace w y / |ξ' w|)) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_mul, map_mul, normAtPlace_mixedSpaceOfRealSpace_eq_abs, abs_inv, abs_mul,
          mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_inv]
        ring
    _ ≤ √(∑ w, (√(mult w) * (normAtPlace w x / |ξ w|)) ^ 2) *
          √(∑ w, (√(mult w) * (normAtPlace w y / |ξ' w|)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(finrank ℚ K * (t ^ (finrank ℚ K : ℝ)⁻¹) ^ 2) *
          √(finrank ℚ K * (t' ^ (finrank ℚ K : ℝ)⁻¹) ^ 2) := by
        simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_pow, sq_abs, ← div_pow]
        rw [← hpow ht, ← hpow ht']
        gcongr
    _ = finrank ℚ K * (t * t') ^ (finrank ℚ K : ℝ)⁻¹ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), mul_mul_mul_comm,
          Real.mul_self_sqrt (Nat.cast_nonneg _), Real.mul_rpow ht ht']

/-- **The norm of a cross-difference.** For `x₁, x₂ ∈ ξ B_t` and `y₁, y₂ ∈ ξ' B_t'` the norm of
`x₁ * y₁ - x₂ * y₂` is at most `2 ^ n * (t * |∏ w, ξ w ^ mult w|) * (t' * |∏ w, ξ' w ^ mult w|)`,
where `n = [K : ℚ]`. So if two fractions `x₁ / x₂` and `y₂ / y₁` of small numbers are congruent
modulo an ideal of large norm, they are equal or their cross-difference has few prime factors. -/
theorem norm_mul_sub_mul_le_of_mem_convexBodySumSq (hξ : ∀ w, ξ w ≠ 0) (hξ' : ∀ w, ξ' w ≠ 0)
    {x₁ x₂ y₁ y₂ : mixedSpace K} (hx₁ : x₁ ∈ convexBodySumSq ξ t) (hx₂ : x₂ ∈ convexBodySumSq ξ t)
    (hy₁ : y₁ ∈ convexBodySumSq ξ' t') (hy₂ : y₂ ∈ convexBodySumSq ξ' t') :
    mixedEmbedding.norm (x₁ * y₁ - x₂ * y₂) ≤
      2 ^ finrank ℚ K * ((t * |∏ w, ξ w ^ mult w|) * (t' * |∏ w, ξ' w ^ mult w|)) := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have htt := mul_nonneg (nonneg_of_mem_convexBodySumSq hx₁) (nonneg_of_mem_convexBodySumSq hy₁)
  have hP : 0 < |∏ w, ξ w ^ mult w| := abs_pos.2 (prod_pow_mult_ne_zero_iff.2 hξ)
  have hP' : 0 < |∏ w, ξ' w ^ mult w| := abs_pos.2 (prod_pow_mult_ne_zero_iff.2 hξ')
  set c : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ (ξ w * ξ' w)⁻¹ with hc
  have hcN : mixedEmbedding.norm c = (|∏ w, ξ w ^ mult w| * |∏ w, ξ' w ^ mult w|)⁻¹ := by
    simp_rw [hc, norm_mixedSpaceOfRealSpace, inv_pow, mul_pow, Finset.prod_inv_distrib,
      Finset.prod_mul_distrib, abs_inv, abs_mul]
  have h : convexBodySumFun (c * (x₁ * y₁ - x₂ * y₂)) ≤
      2 * (finrank ℚ K * (t * t') ^ (finrank ℚ K : ℝ)⁻¹) := by
    rw [mul_sub, sub_eq_add_neg, two_mul]
    refine (convexBodySumFun_add_le _ _).trans (add_le_add
      (convexBodySumFun_scale_mul_le hx₁ hy₁) ?_)
    rw [convexBodySumFun_neg]
    exact convexBodySumFun_scale_mul_le hx₂ hy₂
  have h' := (norm_le_convexBodySumFun_div_pow _).trans (pow_le_pow_left₀
    (div_nonneg (convexBodySumFun_nonneg _) hn.le) ((div_le_iff₀ hn).2
      (h.trans_eq (by ring : _ = (2 * (t * t') ^ (finrank ℚ K : ℝ)⁻¹) * finrank ℚ K))) _)
  rw [map_mul, hcN, mul_pow, Real.rpow_inv_natCast_pow htt finrank_pos.ne',
    inv_mul_le_iff₀ (by positivity)] at h'
  exact h'.trans_eq (by ring)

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

/-- The stretched balls are convex. -/
theorem convex_convexBodySumSq (ξ : InfinitePlace K → ℝ) (t : ℝ) :
    Convex ℝ (convexBodySumSq ξ t) := by
  classical
  rcases lt_or_ge t 0 with ht | ht
  · rw [convexBodySumSq_eq_empty_of_neg ht]
    exact convex_empty
  · -- both maps of `convexBodySumSq_eq_preimage` are linear
    have hmul (c : mixedSpace K) : (c * ·) = ⇑(LinearMap.mulLeft ℝ c) :=
      funext fun x ↦ (LinearMap.mulLeft_apply (R := ℝ) c x).symm
    rw [convexBodySumSq_eq_preimage ht, hmul, ← (euclidean.toMixed K).symm.coe_toLinearEquiv,
      ← LinearEquiv.coe_toLinearMap]
    exact ((convex_closedBall _ _).linear_preimage _).linear_preimage _

/-- The stretched balls are compact. -/
theorem isCompact_convexBodySumSq (hξ : ∀ w, ξ w ≠ 0) (t : ℝ) :
    IsCompact (convexBodySumSq ξ t) := by
  classical
  rcases lt_or_ge t 0 with ht | ht
  · rw [convexBodySumSq_eq_empty_of_neg ht]
    exact isCompact_empty
  · have hc : mixedEmbedding.norm
        (mixedSpaceOfRealSpace (fun w ↦ √(mult w) / ξ w) : mixedSpace K) ≠ 0 := by
      rw [norm_stretch]
      have := prod_pow_mult_ne_zero_iff.2 hξ
      positivity
    obtain ⟨u, hu⟩ := isUnit_iff_norm_ne_zero.2 hc
    -- multiplication by `u` is the action of the unit `u`, a homeomorphism
    have hmul : ((u : mixedSpace K) * ·) = ⇑(Homeomorph.smul u : mixedSpace K ≃ₜ mixedSpace K) :=
      funext fun x ↦ by rw [Homeomorph.smul_apply, Units.smul_def, smul_eq_mul]
    rw [convexBodySumSq_eq_preimage ht, ← hu, hmul,
      ← (euclidean.toMixed K).symm.coe_toHomeomorph]
    exact (Homeomorph.smul u).isCompact_preimage.2
      ((euclidean.toMixed K).symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))

open scoped Classical in
/-- If a stretching factor vanishes, the corresponding coordinate is unrestricted: doubling it
preserves the stretched ball and multiplies its volume by `2 ^ mult w₀`, so the volume is `0` or
infinite, and its real value is `0`. -/
private theorem volume_real_convexBodySumSq_eq_zero {w₀ : InfinitePlace K} (h₀ : ξ w₀ = 0) :
    volume.real (convexBodySumSq ξ t) = 0 := by
  set c : mixedSpace K := mixedSpaceOfRealSpace (Function.update 1 w₀ 2) with hc
  have hcw (w : InfinitePlace K) : normAtPlace w c * ξ w = ξ w := by
    rcases eq_or_ne w w₀ with rfl | hw
    · simp [h₀]
    · simp [hc, hw]
  have hcN : mixedEmbedding.norm c = 2 ^ mult w₀ := by
    rw [hc, norm_mixedSpaceOfRealSpace, Finset.prod_eq_single w₀] <;> simp +contextual
  have hB : (c * ·) ⁻¹' convexBodySumSq ξ t = convexBodySumSq ξ t := by
    ext x
    simpa only [hcw, Set.mem_preimage] using
      mul_mem_convexBodySumSq_iff (ξ := ξ) (t := t) (c := c) (x := x)
        (by rw [hcN]; positivity)
  have h := congrArg ENNReal.toReal
    (volume_preimage_mul_left (c := c) (by rw [hcN]; positivity) (convexBodySumSq ξ t))
  rw [hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by rw [hcN]; positivity), hcN,
    ← measureReal_def] at h
  have h2 : ((2 : ℝ) ^ mult w₀)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two mult_ne_zero)
  by_contra hV
  exact h2.ne (mul_right_cancel₀ hV (h.symm.trans (one_mul _).symm))

open scoped Classical in
/-- **The volume of a stretched ball**: for `n = [K : ℚ]` the volume of `ξ B_t` is
`2 ^ (-r₂) * ((π * n) ^ (n / 2) / Γ(n / 2 + 1)) * (t * |∏ w, ξ w ^ mult w|)`. If some `ξ w`
vanishes, both sides are `0`: Mathlib's real-valued volume of a set of infinite volume is `0`. -/
theorem volume_real_convexBodySumSq (ξ : InfinitePlace K → ℝ) (ht : 0 ≤ t) :
    volume.real (convexBodySumSq ξ t) =
      2⁻¹ ^ nrComplexPlaces K * ((Real.pi * finrank ℚ K) ^ ((finrank ℚ K : ℝ) / 2) /
        Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1)) * (t * |∏ w, ξ w ^ mult w|) := by
  by_cases hξ : ∀ w, ξ w ≠ 0
  swap
  · obtain ⟨w₀, h₀⟩ : ∃ w, ξ w = 0 := by simpa using hξ
    rw [volume_real_convexBodySumSq_eq_zero h₀,
      not_ne_iff.1 (prod_pow_mult_ne_zero_iff.not.2 hξ)]
    simp
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hP := prod_pow_mult_ne_zero_iff.2 hξ
  -- the power of the radius of the Euclidean ball
  have hr : √(finrank ℚ K * t ^ (2 / (finrank ℚ K : ℝ))) ^ finrank ℚ K =
      (finrank ℚ K : ℝ) ^ ((finrank ℚ K : ℝ) / 2) * t := by
    have h : 2 / (finrank ℚ K : ℝ) * (finrank ℚ K / 2) = 1 := by field_simp
    rw [Real.pow_sqrt_eq_rpow (by positivity), Real.mul_rpow hn.le (by positivity),
      ← Real.rpow_mul ht, h, Real.rpow_one]
  rw [convexBodySumSq_eq_preimage ht, measureReal_def,
    volume_preimage_mul_left (by rw [norm_stretch]; positivity),
    (euclidean.volumePreserving_toMixed_symm K).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, InnerProductSpace.volume_closedBall,
    euclidean.finrank, norm_stretch]
  simp (disch := positivity) only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal]
  rw [hr, Real.pow_sqrt_eq_rpow Real.pi_pos.le, Real.mul_rpow Real.pi_pos.le hn.le, inv_pow]
  field_simp

/-! ### The Minkowski threshold -/

variable (K) in
/-- The **Minkowski threshold of the stretched balls** of a number field `K` of degree `n`:
`d_K = 2 ^ n * Γ(n / 2 + 1) * √|Δ_K| / (π * n) ^ (n / 2)`. A fractional ideal `I` has a nonzero
element in the ball `B_t` as soon as `N(I) * d_K ≤ t`
(`TauCeti.NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_mem_convexBodySumSq`). -/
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
theorem volume_real_convexBodySumSq_eq_two_pow_mul_covolume_mul (ξ : InfinitePlace K → ℝ)
    (ht : 0 ≤ t) :
    volume.real (convexBodySumSq ξ t) =
      2 ^ finrank ℚ K * ZLattice.covolume (mixedEmbedding.integerLattice K) *
        (t * |∏ w, ξ w ^ mult w| / convexBodySumSqConst K) := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  rw [volume_real_convexBodySumSq ξ ht, covolume_integerLattice, convexBodySumSqConst_def]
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
  have hξ := prod_pow_mult_ne_zero_iff.1 (abs_ne_zero.1 (right_ne_zero_of_mul hpos.ne'))
  obtain ⟨x, hx, hx0, hxB⟩ := ZLattice.exists_ne_zero_mem_of_two_pow_mul_covolume_le
    (mixedEmbedding.idealLattice K I) (μ := volume) (fun _ ↦ neg_mem_convexBodySumSq)
    (convex_convexBodySumSq ξ t) (isCompact_convexBodySumSq hξ t) (by
      rw [volume_real_convexBodySumSq_eq_two_pow_mul_covolume_mul ξ ht, covolume_idealLattice,
        covolume_integerLattice, mixedEmbedding.finrank]
      have hle := (le_div_iff₀ hd).2 h
      calc _ = 2 ^ finrank ℚ K * (2⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)|) *
            FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by ring
        _ ≤ _ := by gcongr)
  obtain ⟨a, ha, rfl⟩ := (mem_idealLattice K I).1 hx
  exact ⟨a, ha, by simpa using hx0, hxB⟩

variable (K) in
open scoped Classical in
/-- **Comparison of the two Minkowski bounds.** The bound for the norm of an ideal in a given ideal
class that Minkowski's theorem gives for the convex bodies
`NumberField.mixedEmbedding.convexBodySum` is at most the threshold `d_K` of the stretched balls:
`B_1` is contained in the body of the points with `∑ w, mult w * |x_w| ≤ n`. -/
theorem minkowskiClassBound_le_convexBodySumSqConst :
    minkowskiClassBound K ≤ convexBodySumSqConst K := by
  have hd := convexBodySumSqConst_pos K
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < convexBodySumFactor K * finrank ℚ K ^ finrank ℚ K :=
    mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (convexBodySumFactor_ne_zero K))) (pow_pos hn _)
  have hsub : convexBodySumSq (1 : InfinitePlace K → ℝ) 1 ⊆ convexBodySum K (finrank ℚ K) :=
    fun x hx ↦ by
      have h := convexBodySumFun_scale_mul_le hx (one_mem_convexBodySumSq_one_iff.2 le_rfl)
      simpa [convexBodySumFun_apply, normAtPlace_mixedSpaceOfRealSpace_eq_abs] using h
  have hV : volume.real (convexBodySum K (finrank ℚ K)) =
      convexBodySumFactor K * finrank ℚ K ^ finrank ℚ K := by
    simp [measureReal_def, convexBodySum_volume]
  -- the comparison of the volumes of `B_1` and of the larger body
  have hvol : 2 ^ (nrRealPlaces K + nrComplexPlaces K) * √|(discr K : ℝ)| / convexBodySumSqConst K ≤
      convexBodySumFactor K * finrank ℚ K ^ finrank ℚ K := by
    have hr : (2 : ℝ) ^ finrank ℚ K * (2 ^ nrComplexPlaces K)⁻¹ =
        2 ^ (nrRealPlaces K + nrComplexPlaces K) := by
      rw [← card_add_two_mul_card_eq_rank K, two_mul, ← add_assoc, pow_add _ (_ + _),
        mul_inv_cancel_right₀ (by positivity)]
    have h := measureReal_mono (μ := volume) hsub (by
      rw [convexBodySum_volume]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))
    rw [hV, volume_real_convexBodySumSq_eq_two_pow_mul_covolume_mul _ zero_le_one,
      covolume_integerLattice, inv_pow, ← mul_assoc, hr] at h
    simpa [div_eq_mul_inv] using h
  -- the classical bound is the threshold of the larger body
  have hclass : minkowskiClassBound K * (convexBodySumFactor K * finrank ℚ K ^ finrank ℚ K) =
      2 ^ (nrRealPlaces K + nrComplexPlaces K) * √|(discr K : ℝ)| := by
    have h2 : (2 : ℝ) ^ nrComplexPlaces K =
        (4 / Real.pi) ^ nrComplexPlaces K * (Real.pi / 2) ^ nrComplexPlaces K := by
      rw [← mul_pow, div_mul_div_cancel₀ Real.pi_ne_zero]
      norm_num
    rw [minkowskiClassBound_def, minkowskiConstant_def, pow_add, h2]
    push_cast [NNReal.coe_real_pi]
    field_simp
  exact le_of_mul_le_mul_right (hclass.trans_le ((div_le_iff₀' hd).1 hvol)) hF

variable (K) in
/-- **The Minkowski threshold is at least one.** -/
theorem one_le_convexBodySumSqConst : 1 ≤ convexBodySumSqConst K :=
  (one_le_minkowskiClassBound K).trans (minkowskiClassBound_le_convexBodySumSqConst K)

/-- If `2 ^ n * d_K ^ 2 < q`, then `d_K ^ 2 < q`. -/
theorem sq_convexBodySumSqConst_lt_of_two_pow_mul_lt {q : ℝ}
    (h : 2 ^ finrank ℚ K * convexBodySumSqConst K ^ 2 < q) : convexBodySumSqConst K ^ 2 < q :=
  (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two)).trans_lt h

/-- If `(2 ^ n * d_K ^ 2) ^ 6 < q ^ 5`, then `d_K ^ 2 < q`. -/
theorem sq_convexBodySumSqConst_lt_of_pow_lt {q : ℝ}
    (h : (2 ^ finrank ℚ K * convexBodySumSqConst K ^ 2) ^ 6 < q ^ 5) :
    convexBodySumSqConst K ^ 2 < q := by
  have hq : 0 < q := (Odd.pow_pos_iff (by decide)).1 ((by positivity : (0 : ℝ) ≤ _).trans_lt h)
  have h1 : 1 ≤ 2 ^ finrank ℚ K * convexBodySumSqConst K ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (one_le_convexBodySumSqConst K))
  exact sq_convexBodySumSqConst_lt_of_two_pow_mul_lt <|
    lt_of_pow_lt_pow_left₀ 5 hq.le ((pow_le_pow_right₀ h1 (by simp)).trans_lt h)

/-- The Minkowski threshold of `ℚ` is `1`: the ball `B_t` is the interval `[-t, t]`. -/
@[simp]
theorem convexBodySumSqConst_rat : convexBodySumSqConst ℚ = 1 := by
  have h : Real.Gamma (2⁻¹ + 1) = √Real.pi / 2 := by
    rw [← one_div, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs : Real.pi ^ (2⁻¹ : ℝ) = √Real.pi := by rw [← one_div, Real.sqrt_eq_rpow]
  simp [convexBodySumSqConst_def, h, hs, mul_div_cancel₀, hπ]

end TauCeti.NumberField.mixedEmbedding
