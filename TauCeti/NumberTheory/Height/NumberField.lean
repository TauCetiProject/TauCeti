/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.FractionalIdeal.SpanFinset

/-!
# Relative and absolute heights in extensions of number fields

The multiplicative height `Height.mulHeight x` of a tuple `x` over a number field `K` is relative
to `K`: it is computed from the places of `K`. This file compares it across fields.

For an extension of number fields `L / K` and a finite tuple `x` over `K`,
`H_L(x) = H_K(x) ^ [L : K]`, including the zero tuple, where both sides are `1`. Consequently a
ring isomorphism of number fields preserves relative heights, and the absolute height
`NumberField.absMulHeight₁ x`, which Mathlib defines through the number field `ℚ(x)`, may be
computed in any number field `K` containing `x` as `H_K(x) ^ (1 / [K : ℚ])`. Elements of possibly
different characteristic-zero fields with the same rational minimal polynomial have the same
absolute height; in particular the absolute height is invariant under field embeddings.

For a nonzero tuple over `K` the finite places contribute the inverse norm `N(𝔟)⁻¹` of the
fractional ideal `𝔟` spanned by its coordinates. For a nonzero tuple of algebraic integers they
contribute at most one to the height, so archimedean bounds on the coordinates bound the height.
More generally, for a nonzero tuple integral outside a finite set of finite places, only those
places and the infinite places contribute more than one.

## Main results

* `NumberField.mulHeight_algebraMap`: `H_L(x) = H_K(x) ^ [L : K]`, together with the scalar and
  logarithmic versions.
* `NumberField.mulHeight₁_natCast`: a positive natural number `n` has height `n ^ [K : ℚ]` over
  `K`.
* `NumberField.mulHeight_ringEquiv`: a ring isomorphism of number fields preserves relative height,
  together with the scalar and logarithmic versions.
* `NumberField.prod_mulHeight₁_pow_eq`: a product of powers of relative heights as a product of
  local factors over the places of `K`.
* `NumberField.absMulHeight₁_eq_rpow`: for `x` in a number field `K`, the absolute height of `x` is
  `H_K(x) ^ (1 / [K : ℚ])`, and `NumberField.absMulHeight₁_pow_finrank`: `H(x) ^ [K : ℚ] = H_K(x)`.
* `NumberField.logHeight₁_algebraMap_eq_finrank_mul_absLogHeight₁`: for `x ∈ F` and a number
  field `L / F`, `h_L(x) = [L : ℚ] h(x)`.
* `NumberField.one_le_absMulHeight₁`: the absolute height is at least one.
* `NumberField.absMulHeight₁_eq_of_minpoly_eq`: equal rational minimal polynomials give equal
  absolute heights.
* `NumberField.absMulHeight₁_ratCast`: the absolute height of a rational number is its height
  over `ℚ`.
* `NumberField.absMulHeight₁_pow`: `H(x ^ n) = H(x) ^ n`.
* `NumberField.absMulHeight₁_inv`: `H(x⁻¹) = H(x)`, and `NumberField.absMulHeight₁_neg`:
  `H(-x) = H(x)`.
* `NumberField.absLogHeight₁_sum_le` and `NumberField.absLogHeight₁_prod_le`: for algebraic
  numbers, `h(∑ xᵢ) ≤ log n + ∑ h(xᵢ)` and `h(∏ xᵢ) ≤ ∑ h(xᵢ)`, with the two-term forms
  `NumberField.absLogHeight₁_add_le`, `NumberField.absLogHeight₁_sub_le` and
  `NumberField.absLogHeight₁_mul_le`.
* `NumberField.absNorm_spanFinset_mul_finprod_finitePlace_eq_one`: for a nonzero tuple `x`, the
  finite places contribute the inverse norm `N(𝔟)⁻¹` of the fractional ideal `𝔟` spanned by its
  coordinates.
* `NumberField.FinitePlace.finprod_iSup_ne_zero`: for a nonzero tuple, the finite part of the
  height is nonzero.
* `NumberField.mulHeight_le_pow_finrank_of_forall_le`: a nonzero tuple of algebraic integers
  whose coordinates are at most `c` at every infinite place has height at most `c ^ [K : ℚ]`, and
  `NumberField.mulHeight₁_le_pow_finrank_of_isIntegral`: the case of one algebraic integer, `1 ≤ c`.
* `NumberField.mulHeight_le_prod_of_forall_le_one`: the height of a nonzero tuple with absolute
  value at most `1` at every finite place outside a finite set `S₀` is at most the product of its
  local sup norms over the infinite places and `S₀`.
* `NumberField.one_le_mulHeight_mul_prod_of_apply_le`: the product formula for a nonzero `a`
  bounded at every place by a multiple of the sup norm of a tuple `x`, the multiple being `1`
  outside the infinite places and a finite set `S₀`.

## References

* X. Wu, *Diophantine geometry, week 08: arithmetic heights* (2023), §2, Lemma 2.5 and
  Definition 2.7.
* C. Smyth, *The Mahler measure of algebraic numbers: a survey* (2008), §1.
-/

public section

open Height Ideal IntermediateField Module
open scoped nonZeroDivisors

namespace NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
variable {ι : Type*}

variable [Finite ι] in
/-- For a tuple `y` of algebraic integers, the multiplicative height times the absolute
norm of the ideal generated by the coordinates is the archimedean part of the height. For the zero
tuple both sides are `0`. -/
theorem mulHeight_mul_absNorm_span_range (y : ι → 𝓞 K) :
    mulHeight (fun i ↦ (y i : K)) * (span (Set.range y)).absNorm =
      ∏ v : InfinitePlace K, (⨆ i, v (y i)) ^ v.mult := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hbot : span (Set.range (0 : ι → 𝓞 K)) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      rfl
    obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
    rw [hbot, absNorm_bot, Nat.cast_zero, mul_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have h0 : (⨆ i, v (((0 : ι → 𝓞 K) i : 𝓞 K) : K)) = 0 := by
      rcases isEmpty_or_nonempty ι with hι | hι <;> simp
    rw [h0, zero_pow v.mult_ne_zero]
  have hy' : (fun i ↦ (y i : K)) ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mp hy
  rw [mulHeight_eq hy', mul_assoc, mul_comm (∏ᶠ _, _), absNorm_mul_finprod_finitePlace_eq_one hy,
    mul_one]

/-- For a tuple of algebraic integers, the finite part of the multiplicative height is at
most one. -/
theorem finprod_iSup_finitePlace_le_one (y : ι → 𝓞 K) :
    ∏ᶠ v : FinitePlace K, ⨆ i, v (y i) ≤ 1 := by
  have hv (v : FinitePlace K) : ⨆ i, v (y i) ≤ 1 :=
    Real.iSup_le (fun i ↦ by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal (y i)) zero_le_one
  by_cases hs : (Function.mulSupport fun v : FinitePlace K ↦ ⨆ i, v (y i)).Finite
  · rw [finprod_eq_prod _ hs]
    exact Finset.prod_le_one₀ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ hv v
  · rw [finprod_of_infinite_mulSupport hs]

/-- **The finite part of the height of a tuple is the inverse norm of its coordinate ideal.** For
a nonzero tuple `x` over `K`, with `𝔟` the fractional ideal of `𝓞 K` spanned by its coordinates,
`N(𝔟) · ∏_{v finite} max_i |x_i|_v = 1`. This extends
`NumberField.absNorm_mul_finprod_finitePlace_eq_one` from tuples of algebraic integers to tuples
over `K`. -/
theorem absNorm_spanFinset_mul_finprod_finitePlace_eq_one [Fintype ι] {x : ι → K}
    (hx : x ≠ 0) :
    (FractionalIdeal.absNorm (FractionalIdeal.spanFinset (𝓞 K) Finset.univ x) : ℝ) *
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) = 1 := by
  -- Clear denominators: `y = c • x` is a tuple of integers for some nonzero `c ∈ 𝓞 K`. Scaling by
  -- `c` multiplies the norm by `|N(c)|` and the finite part by `∏ᶠ v, v c = |N(c)|⁻¹`, so the
  -- statement reduces to the integral case `NumberField.absNorm_mul_finprod_finitePlace_eq_one`.
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ Finset.univ x
  choose y hy using fun i ↦ hb i (Finset.mem_univ i)
  set c : K := algebraMap (𝓞 K) K b
  have hc : c ≠ 0 := by simp [c]
  have hyx (i : ι) : (y i : K) = c * x i := by simpa [Algebra.smul_def, c] using hy i
  have hy0 : y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h ↦ mul_ne_zero hc hi (by simpa [h] using (hyx i).symm)⟩
  have hspan : FractionalIdeal.spanFinset (𝓞 K) Finset.univ (c • x) =
      ((span (Set.range y) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    simp only [← FractionalIdeal.coeToSubmodule_inj, FractionalIdeal.coeToSubmodule_spanFinset,
      FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule_span, Finset.coe_univ,
      Set.image_univ, ← Set.range_comp]
    congr 2
    exact funext fun i ↦ (hyx i).symm
  have hnorm : ((absNorm (span (Set.range y)) : ℕ) : ℝ) =
      ((|Algebra.norm ℚ c| : ℚ) : ℝ) *
        (FractionalIdeal.absNorm (FractionalIdeal.spanFinset (𝓞 K) Finset.univ x) : ℝ) := by
    rw [← Rat.cast_natCast, ← FractionalIdeal.coeIdeal_absNorm (K := K), ← hspan,
      FractionalIdeal.spanFinset_smul]
    simp [FractionalIdeal.absNorm_span_singleton]
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v (y i : K) =
      ((|Algebra.norm ℚ c|⁻¹ : ℚ) : ℝ) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
    simp_rw [hyx, map_mul, ← Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
    rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hc)
      (FinitePlace.hasFiniteMulSupport_iSup hx), FinitePlace.prod_eq_inv_abs_norm hc]
  have hN : ((|Algebra.norm ℚ c| : ℚ) : ℝ) ≠ 0 := by simp [hc]
  have key := absNorm_mul_finprod_finitePlace_eq_one hy0
  rw [hnorm, hfin, Rat.cast_inv] at key
  rw [← key]
  field_simp

variable [Finite ι] in
/-- The finite part `∏_{v finite} max_i |x_i|_v` of the height of a nonzero tuple over `K` is
nonzero: it is the inverse norm of the fractional ideal spanned by the coordinates. -/
theorem FinitePlace.finprod_iSup_ne_zero {x : ι → K} (hx : x ≠ 0) :
    ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) ≠ 0 :=
  have := Fintype.ofFinite ι
  right_ne_zero_of_mul_eq_one (absNorm_spanFinset_mul_finprod_finitePlace_eq_one hx)

/-- A nonzero tuple of algebraic integers whose coordinates have absolute value at most `c` at
every infinite place has multiplicative height at most `c ^ [K : ℚ]`. -/
theorem mulHeight_le_pow_finrank_of_forall_le {y : ι → 𝓞 K} (hy : y ≠ 0) {c : ℝ}
    (hc : ∀ i (w : InfinitePlace K), w (y i) ≤ c) :
    mulHeight (fun i ↦ (y i : K)) ≤ c ^ finrank ℚ K := by
  have hy' : (fun i ↦ (y i : K)) ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mp hy
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hy
  have : Nonempty ι := ⟨i₀⟩
  rw [mulHeight_eq hy', ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have hM (w : InfinitePlace K) : 0 ≤ ⨆ i, w (y i) := Real.iSup_nonneg_of_nonnegHomClass w _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun w _ ↦ pow_nonneg (hM w) _)
    (finprod_iSup_finitePlace_le_one y)).trans ?_
  exact Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hM w) _)
    fun w _ ↦ pow_le_pow_left₀ (hM w) (ciSup_le fun i ↦ hc i w) _

/-- An algebraic integer `x` of a number field `K` with absolute value at most `c` at every infinite
place, where `1 ≤ c`, has multiplicative height at most `c ^ [K : ℚ]`. The logarithmic form, with
the house of `x` in place of `c`, is `NumberField.logHeight₁_le_finrank_mul_posLog_house`. -/
theorem mulHeight₁_le_pow_finrank_of_isIntegral {x : K} (hx : IsIntegral ℤ x) {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ w : InfinitePlace K, w x ≤ c) : mulHeight₁ x ≤ c ^ finrank ℚ K := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 hx
  have hy : (fun i ↦ (![y, 1] i : K)) = ![(y : K), 1] := by
    ext i
    fin_cases i <;> simp
  rw [mulHeight₁_eq_mulHeight, ← hy]
  refine mulHeight_le_pow_finrank_of_forall_le (fun h0 ↦ by simpa using congrFun h0 1) fun i w ↦ ?_
  fin_cases i
  exacts [h w, by simpa using hc]

variable [Finite ι]

/-- **The height of a nonzero tuple integral outside a finite set `S₀` of finite places is at most
the product of its local sup norms over the infinite places and the places of `S₀`.** It is
stated with `S₀` given as finite places, and integrality through their absolute values;
`NumberField.mulHeight_le_prod` is the form for height one primes and `S`-integers. -/
theorem mulHeight_le_prod_of_forall_le_one {x : ι → K} (S₀ : Finset (FinitePlace K))
    (hx : x ≠ 0) (hxS₀ : ∀ v : FinitePlace K, v ∉ S₀ → ∀ i, v (x i) ≤ 1) :
    mulHeight x ≤ (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ v ∈ S₀, ⨆ i, v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  gcongr
  · exact Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _
  · exact Finset.finprod_le_prod_of_le_one₀ S₀ (FinitePlace.hasFiniteMulSupport_iSup hx)
      (fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
      fun v hv ↦ Real.iSup_le (hxS₀ v hv) zero_le_one

/-- **The product formula against a tuple.** Let `a ≠ 0` and let `x` be a tuple. If `a` is at
most `Binf v` times the sup norm of `x` at every infinite place, at most `Bfin v` times that norm
at every place of a finite set `S₀` of finite places, and at most that norm at every other finite
place, then
`1 ≤ H(x) · ∏_w Binf w ^ mult w · ∏_{v ∈ S₀} Bfin v`. -/
theorem one_le_mulHeight_mul_prod_of_apply_le {x : ι → K} {a : K} (ha : a ≠ 0)
    (S₀ : Finset (FinitePlace K)) (Binf : InfinitePlace K → ℝ) (Bfin : FinitePlace K → ℝ)
    (hinf : ∀ v : InfinitePlace K, v a ≤ Binf v * ⨆ i, v (x i))
    (hfin : ∀ v ∈ S₀, v a ≤ Bfin v * ⨆ i, v (x i))
    (hout : ∀ v : FinitePlace K, v ∉ S₀ → v a ≤ ⨆ i, v (x i)) :
    1 ≤ mulHeight x * ((∏ v : InfinitePlace K, Binf v ^ v.mult) * ∏ v ∈ S₀, Bfin v) := by
  classical
  -- A zero tuple has sup norm `0`, which the bound at an infinite place excludes.
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    have h := hinf w
    simp only [Pi.zero_apply, map_zero, Real.iSup_const_zero, mul_zero] at h
    exact (h.trans_lt (w.pos_iff.2 ha)).false
  set B' : FinitePlace K → ℝ := fun v ↦ if v ∈ S₀ then Bfin v else 1 with hB'_def
  have hsupp : Function.mulSupport B' ⊆ S₀ := fun v hv ↦ by
    by_contra h
    exact hv (ite_eq_right h)
  have hB' : B'.HasFiniteMulSupport := S₀.finite_toSet.subset hsupp
  have hX := FinitePlace.hasFiniteMulSupport_iSup hx
  have hfin' : ∏ᶠ v : FinitePlace K, v a ≤
      (∏ v ∈ S₀, Bfin v) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
    rw [← Finset.prod_congr rfl fun v hv ↦ ite_eq_left hv, ← finprod_eq_prod_of_mulSupport_subset B'
      hsupp, ← finprod_mul_distrib hB' hX]
    refine finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport ha) (fun v ↦ apply_nonneg _ _)
      (hB'.mul hX) fun v ↦ ?_
    by_cases hv : v ∈ S₀
    · simpa only [hB'_def, ite_eq_left hv] using hfin v hv
    · simpa only [hB'_def, ite_eq_right hv, one_mul] using hout v hv
  have hinf' : ∏ v : InfinitePlace K, v a ^ v.mult ≤
      (∏ v : InfinitePlace K, Binf v ^ v.mult) *
        ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg _ _) _) fun v _ ↦
      (mul_pow (Binf v) _ v.mult).symm ▸ pow_le_pow_left₀ (apply_nonneg _ _) (hinf v) _
  rw [mulHeight_eq hx, ← prod_abs_eq_one ha]
  calc (∏ v : InfinitePlace K, v a ^ v.mult) * ∏ᶠ v : FinitePlace K, v a
      ≤ ((∏ v : InfinitePlace K, Binf v ^ v.mult) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) *
        ((∏ v ∈ S₀, Bfin v) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) :=
        mul_le_mul hinf' hfin' (finprod_nonneg fun v ↦ apply_nonneg _ _)
          ((Finset.prod_nonneg fun v _ ↦ pow_nonneg (apply_nonneg _ _) _).trans hinf')
    _ = _ := by ring

/-- The degree formula for a tuple of algebraic integers. -/
private theorem mulHeight_algebraMap_coe (y : ι → 𝓞 K) :
    mulHeight (fun i ↦ algebraMap K L (y i)) = mulHeight (fun i ↦ (y i : K)) ^ finrank K L := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [← Pi.zero_def]
  set z : ι → 𝓞 L := fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)
  have hz : z ≠ 0 := by
    contrapose hy
    funext i
    exact (map_eq_zero_iff _ (RingOfIntegers.algebraMap.injective K L)).mp (congrFun hy i)
  -- `z` is a local definition, so `rw [Set.range_comp]` cannot see the composition in it.
  have hrange : Set.range z = algebraMap (𝓞 K) (𝓞 L) '' Set.range y := Set.range_comp ..
  have hN : (span (Set.range z)).absNorm = (span (Set.range y)).absNorm ^ finrank K L := by
    rw [hrange, ← Ideal.map_span, Ideal.absNorm_algebraMap,
      ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  have hN₀ : ((span (Set.range z)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, absNorm_eq_zero_iff, span_eq_bot]
    simpa [funext_iff] using hz
  refine mul_right_cancel₀ hN₀ ?_
  have hyz (i : ι) : (z i : L) = algebraMap K L (y i) := by
    simp [z, ← IsScalarTower.algebraMap_apply]
  rw [← funext hyz, mulHeight_mul_absNorm_span_range z, hN, Nat.cast_pow, ← mul_pow,
    mulHeight_mul_absNorm_span_range y]
  simp_rw [hyz, ← InfinitePlace.comap_apply, InfinitePlace.prod_comap_pow_mult
    (fun v : InfinitePlace K ↦ ⨆ i, v (y i)), pow_mul, Finset.prod_pow]

/-- **Relative heights in an extension.** For an extension of number fields `L / K` and a finite
tuple `x` over `K`, the multiplicative height of `x` over `L` is its height over `K` raised to
the degree `[L : K]`. -/
@[simp]
theorem mulHeight_algebraMap (x : ι → K) :
    mulHeight (algebraMap K L ∘ x) = mulHeight x ^ finrank K L := by
  obtain ⟨⟨b, hb⟩, hbx⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hbx
  have hb₀ : (b : K) ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hb
  have hxy : (b : K) • x = fun i ↦ (y i : K) := by
    ext i
    simpa [Algebra.smul_def] using (hy i).symm
  rw [← mulHeight_smul_eq_mulHeight x hb₀, ← mulHeight_smul_eq_mulHeight _
    ((map_ne_zero (algebraMap K L)).mpr hb₀), hxy, ← mulHeight_algebraMap_coe]
  congr 1
  ext i
  simp [← congrFun hxy i]

/-- The logarithmic height of a tuple over `L / K` is `[L : K]` times its height over `K`. -/
@[simp]
theorem logHeight_algebraMap (x : ι → K) :
    logHeight (algebraMap K L ∘ x) = finrank K L * logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_algebraMap, Real.log_pow, logHeight_eq_log_mulHeight]

/-- The multiplicative height of `x ∈ K` over `L / K` is its height over `K` raised to the degree
`[L : K]`. -/
@[simp]
theorem mulHeight₁_algebraMap (x : K) :
    mulHeight₁ (algebraMap K L x) = mulHeight₁ x ^ finrank K L := by
  rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← mulHeight_algebraMap]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The logarithmic height of `x ∈ K` over `L / K` is `[L : K]` times its height over `K`. -/
@[simp]
theorem logHeight₁_algebraMap (x : K) :
    logHeight₁ (algebraMap K L x) = finrank K L * logHeight₁ x := by
  rw [logHeight₁_eq_log_mulHeight₁, mulHeight₁_algebraMap, Real.log_pow,
    logHeight₁_eq_log_mulHeight₁]

/-- The multiplicative height of a positive natural number `n` over a number field `K` is
`n ^ [K : ℚ]`. Relative heights are not invariant under extension: over `ℚ(i)` the height of `2`
is `4`. -/
theorem mulHeight₁_natCast (n : ℕ) [NeZero n] : mulHeight₁ (n : K) = n ^ finrank ℚ K := by
  rw [← map_natCast (algebraMap ℚ K), mulHeight₁_algebraMap, Rat.mulHeight₁_natCast]

/-- The logarithmic height of a natural number `n` over a number field `K` is
`[K : ℚ] * log n`; both sides are `0` for `n = 0`. -/
theorem logHeight₁_natCast (n : ℕ) :
    logHeight₁ (n : K) = finrank ℚ K * Real.log n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    rw [logHeight₁_eq_log_mulHeight₁, mulHeight₁_natCast, Real.log_pow]

/-- A product of powers of relative heights over a number field, written as a product of local
factors: `∏ k, H_K(x_k) ^ N_k` is the product over the infinite places `w` of
`(∏ k, max(w(x_k), 1) ^ N_k) ^ m_w`, with `m_w` the multiplicity of `w`, times the product over the
finite places `v` of `∏ k, max(v(x_k), 1) ^ N_k`. -/
theorem prod_mulHeight₁_pow_eq {κ : Type*} [Fintype κ] (x : κ → K) (N : κ → ℕ) :
    ∏ k, mulHeight₁ (x k) ^ N k =
      (∏ w : InfinitePlace K, (∏ k, max (w (x k)) 1 ^ N k) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, ∏ k, max (v (x k)) 1 ^ N k := by
  simp only [NumberField.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
  congr 1
  · simp only [← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun w _ ↦ Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm]
  · calc ∏ k, (∏ᶠ v : FinitePlace K, max (v (x k)) 1) ^ N k
        = ∏ k, ∏ᶠ v : FinitePlace K, max (v (x k)) 1 ^ N k :=
          Finset.prod_congr rfl fun k _ ↦
            finprod_pow (FinitePlace.hasFiniteMulSupport_max_one (x k)) (N k)
      _ = ∏ᶠ v : FinitePlace K, ∏ k, max (v (x k)) 1 ^ N k :=
          (finprod_prod_comm Finset.univ (fun (v : FinitePlace K) k ↦ max (v (x k)) 1 ^ N k)
            fun k _ ↦ (FinitePlace.hasFiniteMulSupport_max_one (x k)).pow (N k)).symm

section RingEquiv

variable {K' : Type*} [Field K'] [NumberField K']

/-- A ring isomorphism of number fields preserves the multiplicative height of tuples. -/
@[simp]
theorem mulHeight_ringEquiv (e : K ≃+* K') (x : ι → K) : mulHeight (e ∘ x) = mulHeight x := by
  let _ : Algebra K K' := e.toRingHom.toAlgebra
  have h := mulHeight_algebraMap (L := K') x
  -- `algebraMap K K'` is `e` by `RingHom.algebraMap_toAlgebra`, so `rwa` closes `h` up to `rfl`.
  rwa [← (AlgEquiv.ofCommutes (e := e) fun _ ↦ rfl).toLinearEquiv.finrank_eq, finrank_self,
    pow_one] at h

/-- A ring isomorphism of number fields preserves the multiplicative height of elements. -/
@[simp]
theorem mulHeight₁_ringEquiv (e : K ≃+* K') (x : K) : mulHeight₁ (e x) = mulHeight₁ x := by
  rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← mulHeight_ringEquiv e]
  congr 1
  ext i
  fin_cases i <;> simp

/-- A ring isomorphism of number fields preserves the logarithmic height of tuples. -/
@[simp]
theorem logHeight_ringEquiv (e : K ≃+* K') (x : ι → K) : logHeight (e ∘ x) = logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_ringEquiv, logHeight_eq_log_mulHeight]

/-- A ring isomorphism of number fields preserves the logarithmic height of elements. -/
@[simp]
theorem logHeight₁_ringEquiv (e : K ≃+* K') (x : K) : logHeight₁ (e x) = logHeight₁ x := by
  rw [logHeight₁_eq_log_mulHeight₁, mulHeight₁_ringEquiv, logHeight₁_eq_log_mulHeight₁]

end RingEquiv

/-- The absolute height of an element `x` of a number field `K` is its height relative to `K`
raised to the power `1 / [K : ℚ]`. -/
theorem absMulHeight₁_eq_rpow (x : K) :
    absMulHeight₁ x = mulHeight₁ x ^ (finrank ℚ K : ℝ)⁻¹ := by
  have hx : IsIntegral ℚ x := .of_finite ℚ x
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
  have : NumberField ℚ⟮x⟯ := {}
  have h := mulHeight₁_algebraMap (L := K) (AdjoinSimple.gen ℚ x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [absMulHeight₁, dite_eq_left hx, h, ← finrank_mul_finrank ℚ ℚ⟮x⟯ K, ← Real.rpow_natCast,
    ← Real.rpow_mul (mulHeight₁_nonneg _)]
  congr 1
  have : (finrank ℚ⟮x⟯ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  push_cast
  field_simp

/-- The `[K : ℚ]`-th power of the absolute height of an element `x` of a number field `K` is its
height relative to `K`. -/
theorem absMulHeight₁_pow_finrank (x : K) : absMulHeight₁ x ^ finrank ℚ K = mulHeight₁ x := by
  rw [absMulHeight₁_eq_rpow, Real.rpow_inv_natCast_pow (mulHeight₁_nonneg _) finrank_pos.ne']

/-- The absolute logarithmic height of an element `x` of a number field `K` is its logarithmic
height relative to `K` divided by `[K : ℚ]`. -/
theorem absLogHeight₁_eq_div (x : K) : absLogHeight₁ x = logHeight₁ x / finrank ℚ K := by
  rw [absLogHeight₁, absMulHeight₁_eq_rpow, Real.log_rpow (mulHeight₁_pos x),
    logHeight₁_eq_log_mulHeight₁, inv_mul_eq_div]

omit [Field L] [Algebra K L] [NumberField L] in
/-- On a number field `K`, comparing absolute logarithmic heights is comparing heights relative
to `K`. -/
theorem absLogHeight₁_le_absLogHeight₁_iff {x y : K} :
    absLogHeight₁ x ≤ absLogHeight₁ y ↔ mulHeight₁ x ≤ mulHeight₁ y := by
  rw [absLogHeight₁_eq_div, absLogHeight₁_eq_div,
    div_le_div_iff_of_pos_right (by exact_mod_cast finrank_pos), logHeight₁_eq_log_mulHeight₁,
    logHeight₁_eq_log_mulHeight₁, Real.log_le_log_iff (mulHeight₁_pos x) (mulHeight₁_pos y)]

section LowerBound

variable {F : Type*} [Field F] [CharZero F]

/-- The absolute multiplicative height is at least one, including its totalized value on
nonalgebraic elements. -/
theorem one_le_absMulHeight₁ (x : F) : 1 ≤ absMulHeight₁ x := by
  rw [absMulHeight₁]
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

/-- The absolute logarithmic height is nonnegative. -/
theorem zero_le_absLogHeight₁ (x : F) : 0 ≤ absLogHeight₁ x :=
  Real.log_nonneg (one_le_absMulHeight₁ x)

end LowerBound

section MinpolyEq

variable {F F' : Type*} [Field F] [CharZero F] [Field F'] [CharZero F']

/-- Elements of characteristic-zero fields with the same minimal polynomial over `ℚ` have the
same absolute height. This includes transcendental elements, whose minimal polynomial is `0` and
whose absolute height is the junk value `1`. -/
theorem absMulHeight₁_eq_of_minpoly_eq {x : F} {y : F'} (h : minpoly ℚ x = minpoly ℚ y) :
    absMulHeight₁ x = absMulHeight₁ y := by
  by_cases hx : IsIntegral ℚ x
  · have hy : IsIntegral ℚ y := by
      by_contra hy
      exact minpoly.ne_zero hx (h.trans (minpoly.eq_zero hy))
    have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
    have : NumberField ℚ⟮y⟯ := {}
    -- `ℚ⟮x⟯ ≃ ℚ[X] / (minpoly ℚ x) = ℚ[X] / (minpoly ℚ y) ≃ ℚ⟮y⟯`, sending `x` to `y`.
    let e : ℚ⟮x⟯ ≃ₐ[ℚ] ℚ⟮y⟯ := (adjoinRootEquivAdjoin ℚ hx).symm.trans <|
      (AdjoinRoot.algEquivOfEq _ _ _ h).trans (adjoinRootEquivAdjoin ℚ hy)
    have he : e (AdjoinSimple.gen ℚ x) = AdjoinSimple.gen ℚ y := by
      simp [e, adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.algEquivOfEq_root,
        adjoinRootEquivAdjoin_apply_root]
    rw [absMulHeight₁, dite_eq_left hx, absMulHeight₁, dite_eq_left hy, ← he,
      ← AlgEquiv.coe_toRingEquiv e, mulHeight₁_ringEquiv, e.toLinearEquiv.finrank_eq]
  · have hy : ¬IsIntegral ℚ y := fun hy ↦ minpoly.ne_zero hy (h.symm.trans (minpoly.eq_zero hx))
    rw [absMulHeight₁, dite_eq_right hx, absMulHeight₁, dite_eq_right hy]

/-- Elements of characteristic-zero fields with the same minimal polynomial over `ℚ` have the
same absolute logarithmic height. -/
theorem absLogHeight₁_eq_of_minpoly_eq {x : F} {y : F'} (h : minpoly ℚ x = minpoly ℚ y) :
    absLogHeight₁ x = absLogHeight₁ y := by
  rw [absLogHeight₁, absLogHeight₁, absMulHeight₁_eq_of_minpoly_eq h]

/-- The absolute height is invariant under ring homomorphisms of characteristic-zero fields. -/
@[simp]
theorem absMulHeight₁_map (f : F →+* F') (x : F) : absMulHeight₁ (f x) = absMulHeight₁ x :=
  absMulHeight₁_eq_of_minpoly_eq (minpoly.algHom_eq f.toRatAlgHom f.injective x)

/-- The absolute logarithmic height is invariant under ring homomorphisms of characteristic-zero
fields. -/
@[simp]
theorem absLogHeight₁_map (f : F →+* F') (x : F) : absLogHeight₁ (f x) = absLogHeight₁ x :=
  absLogHeight₁_eq_of_minpoly_eq (minpoly.algHom_eq f.toRatAlgHom f.injective x)

/-- The logarithmic height over a number field `L` of the image of an element `x` of a
characteristic-zero field `F` with `F`-algebra structure on `L` is `[L : ℚ]` times the absolute
logarithmic height of `x`. -/
theorem logHeight₁_algebraMap_eq_finrank_mul_absLogHeight₁ [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank ℚ L * absLogHeight₁ x := by
  have hL : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [← absLogHeight₁_map (algebraMap F L) x, absLogHeight₁_eq_div]
  field_simp

end MinpolyEq

section Cast

variable {F : Type*} [Field F] [CharZero F]

/-- The absolute height of a rational number in a characteristic-zero field is its height
over `ℚ`. -/
@[simp]
theorem absMulHeight₁_ratCast (q : ℚ) : absMulHeight₁ (q : F) = mulHeight₁ q := by
  rw [← eq_ratCast (algebraMap ℚ F), absMulHeight₁_map, absMulHeight₁_eq_rpow, finrank_self,
    Nat.cast_one, inv_one, Real.rpow_one]

/-- The absolute logarithmic height of a rational number in a characteristic-zero field is its
logarithmic height over `ℚ`. -/
@[simp]
theorem absLogHeight₁_ratCast (q : ℚ) : absLogHeight₁ (q : F) = logHeight₁ q := by
  rw [absLogHeight₁, absMulHeight₁_ratCast, logHeight₁_eq_log_mulHeight₁]

/-- The absolute height of `0` is `1`. -/
@[simp]
theorem absMulHeight₁_zero : absMulHeight₁ (0 : F) = 1 := by
  rw [← Rat.cast_zero, absMulHeight₁_ratCast, mulHeight₁_zero]

/-- The absolute logarithmic height of `0` is `0`. -/
@[simp]
theorem absLogHeight₁_zero : absLogHeight₁ (0 : F) = 0 := by
  rw [absLogHeight₁, absMulHeight₁_zero, Real.log_one]

/-- The absolute height of `1` is `1`. -/
@[simp]
theorem absMulHeight₁_one : absMulHeight₁ (1 : F) = 1 := by
  rw [← Rat.cast_one, absMulHeight₁_ratCast, mulHeight₁_one]

/-- The absolute logarithmic height of `1` is `0`. -/
@[simp]
theorem absLogHeight₁_one : absLogHeight₁ (1 : F) = 0 := by
  rw [absLogHeight₁, absMulHeight₁_one, Real.log_one]

/-- The absolute height of a positive natural number `n` is `n`. -/
theorem absMulHeight₁_natCast (n : ℕ) [NeZero n] : absMulHeight₁ (n : F) = n := by
  rw [← Rat.cast_natCast, absMulHeight₁_ratCast, Rat.mulHeight₁_natCast]

/-- The absolute logarithmic height of a natural number `n` is `log n`; both sides are `0` for
`n = 0`. -/
theorem absLogHeight₁_natCast (n : ℕ) : absLogHeight₁ (n : F) = Real.log n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    rw [absLogHeight₁, absMulHeight₁_natCast]

/-- The absolute height of a numeral `n ≥ 2` is `n`. -/
@[simp]
theorem absMulHeight₁_ofNat (n : ℕ) [n.AtLeastTwo] :
    absMulHeight₁ (ofNat(n) : F) = ofNat(n) := by
  simpa using absMulHeight₁_natCast (F := F) ofNat(n)

/-- The absolute logarithmic height of a numeral `n ≥ 2` is `log n`. -/
@[simp]
theorem absLogHeight₁_ofNat (n : ℕ) [n.AtLeastTwo] :
    absLogHeight₁ (ofNat(n) : F) = Real.log ofNat(n) := by
  simpa using absLogHeight₁_natCast (F := F) ofNat(n)

end Cast

section PowInv

universe u

variable {F : Type u} [Field F] [CharZero F]

/-- An operation `op`, defined uniformly on fields, preserves the absolute height if it commutes
with ring homomorphisms, preserves the height relative to every number field, and reflects
integrality over `ℚ`. -/
private theorem absMulHeight₁_eq_of_mulHeight₁_eq (op : ∀ {K : Type u} [Field K], K → K)
    (map_op : ∀ {K : Type u} [Field K] (f : K →+* F) (z : K), f (op z) = op (f z))
    (mulHeight₁_op : ∀ {K : Type u} [Field K] [NumberField K] (z : K),
      mulHeight₁ (op z) = mulHeight₁ z)
    (isIntegral_of_op : ∀ x : F, IsIntegral ℚ (op x) → IsIntegral ℚ x) (x : F) :
    absMulHeight₁ (op x) = absMulHeight₁ x := by
  by_cases hx : IsIntegral ℚ x
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    rw [← AdjoinSimple.algebraMap_gen ℚ x, ← map_op, absMulHeight₁_map, absMulHeight₁_map,
      absMulHeight₁_eq_rpow, absMulHeight₁_eq_rpow, mulHeight₁_op]
  · rw [absMulHeight₁, dite_eq_right fun h ↦ hx (isIntegral_of_op x h), absMulHeight₁,
      dite_eq_right hx]

/-- The absolute height of a power is the power of the absolute height. This includes
transcendental elements, whose positive powers are transcendental and all have the junk
height `1`. -/
theorem absMulHeight₁_pow (x : F) (n : ℕ) : absMulHeight₁ (x ^ n) = absMulHeight₁ x ^ n := by
  by_cases hx : IsIntegral ℚ x
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    rw [← AdjoinSimple.algebraMap_gen ℚ x, ← map_pow, absMulHeight₁_map, absMulHeight₁_map,
      absMulHeight₁_eq_rpow, absMulHeight₁_eq_rpow, mulHeight₁_pow,
      Real.rpow_pow_comm (mulHeight₁_nonneg _)]
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [absMulHeight₁, dite_eq_right fun h ↦ hx (h.of_pow hn), absMulHeight₁, dite_eq_right hx,
        one_pow]

/-- The absolute logarithmic height of `x ^ n` is `n` times that of `x`. -/
theorem absLogHeight₁_pow (x : F) (n : ℕ) : absLogHeight₁ (x ^ n) = n * absLogHeight₁ x := by
  rw [absLogHeight₁, absMulHeight₁_pow, Real.log_pow, absLogHeight₁]

/-- The absolute height of `x⁻¹` is the absolute height of `x`. This includes `x = 0`, where
`0⁻¹ = 0`, and transcendental elements, whose inverses are transcendental. -/
@[simp]
theorem absMulHeight₁_inv (x : F) : absMulHeight₁ x⁻¹ = absMulHeight₁ x :=
  absMulHeight₁_eq_of_mulHeight₁_eq (fun z ↦ z⁻¹) (fun f z ↦ map_inv₀ f z) mulHeight₁_inv
    (fun _ h ↦ by simpa using h.inv) x

/-- The absolute logarithmic height of `x⁻¹` is the absolute logarithmic height of `x`. -/
@[simp]
theorem absLogHeight₁_inv (x : F) : absLogHeight₁ x⁻¹ = absLogHeight₁ x := by
  rw [absLogHeight₁, absMulHeight₁_inv, absLogHeight₁]

/-- The absolute height of `-x` is the absolute height of `x`. This includes transcendental
elements, whose negatives are transcendental. -/
@[simp]
theorem absMulHeight₁_neg (x : F) : absMulHeight₁ (-x) = absMulHeight₁ x :=
  absMulHeight₁_eq_of_mulHeight₁_eq (fun z ↦ -z) (fun f z ↦ map_neg f z) mulHeight₁_neg
    (fun _ h ↦ by simpa using h.neg) x

/-- The absolute logarithmic height of `-x` is the absolute logarithmic height of `x`. -/
@[simp]
theorem absLogHeight₁_neg (x : F) : absLogHeight₁ (-x) = absLogHeight₁ x := by
  rw [absLogHeight₁, absMulHeight₁_neg, absLogHeight₁]

end PowInv

section SumProd

variable {F : Type*} [Field F] [CharZero F] {α : Type*}

/-- The absolute logarithmic height of a sum of `n` algebraic numbers is at most `log n` plus the
sum of their absolute logarithmic heights. This is the absolute form of `Height.logHeight₁_sum_le`:
over a number field `K` the factor `totalWeight K` is `[K : ℚ]`, which the absolute height divides
out. -/
theorem absLogHeight₁_sum_le (s : Finset α) {x : α → F} (hx : ∀ a ∈ s, IsAlgebraic ℚ (x a)) :
    absLogHeight₁ (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, absLogHeight₁ (x a) := by
  rw [← Finset.sum_coe_sort s x, ← Finset.sum_coe_sort s fun a ↦ absLogHeight₁ (x a),
    ← Fintype.card_coe s]
  obtain ⟨E, _, y, hy⟩ := TauCeti.exists_numberField_comp (x := fun a : s ↦ x a)
    fun a ↦ hx a a.property
  have hxy (a : s) : x a = algebraMap E F (y a) := (congrFun hy a).symm
  simp only [hxy, ← map_sum, absLogHeight₁_map, absLogHeight₁_eq_div]
  have hD : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_sum_le Finset.univ y
  rw [totalWeight_eq_finrank, Finset.card_univ] at h
  rw [← Finset.sum_div]
  field_simp
  linarith

/-- The absolute logarithmic height of a product of algebraic numbers is at most the sum of their
absolute logarithmic heights. -/
theorem absLogHeight₁_prod_le (s : Finset α) {x : α → F} (hx : ∀ a ∈ s, IsAlgebraic ℚ (x a)) :
    absLogHeight₁ (∏ a ∈ s, x a) ≤ ∑ a ∈ s, absLogHeight₁ (x a) := by
  rw [← Finset.prod_coe_sort s x, ← Finset.sum_coe_sort s fun a ↦ absLogHeight₁ (x a)]
  obtain ⟨E, _, y, hy⟩ := TauCeti.exists_numberField_comp (x := fun a : s ↦ x a)
    fun a ↦ hx a a.property
  have hxy (a : s) : x a = algebraMap E F (y a) := (congrFun hy a).symm
  simp only [hxy, ← map_prod, absLogHeight₁_map, absLogHeight₁_eq_div, ← Finset.sum_div]
  gcongr
  exact logHeight₁_prod_le Finset.univ y

/-- The absolute logarithmic height of `x + y` is at most `log 2` plus the absolute logarithmic
heights of `x` and `y`, for algebraic `x` and `y`. -/
theorem absLogHeight₁_add_le {x y : F} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    absLogHeight₁ (x + y) ≤ Real.log 2 + absLogHeight₁ x + absLogHeight₁ y := by
  have h := absLogHeight₁_sum_le Finset.univ (x := ![x, y]) (by simp [Fin.forall_fin_two, hx, hy])
  simpa [Fin.sum_univ_two, add_assoc] using h

/-- The absolute logarithmic height of `x - y` is at most `log 2` plus the absolute logarithmic
heights of `x` and `y`, for algebraic `x` and `y`. -/
theorem absLogHeight₁_sub_le {x y : F} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    absLogHeight₁ (x - y) ≤ Real.log 2 + absLogHeight₁ x + absLogHeight₁ y := by
  rw [sub_eq_add_neg, ← absLogHeight₁_neg y]
  exact absLogHeight₁_add_le hx hy.neg

/-- The absolute logarithmic height of `x * y` is at most the sum of the absolute logarithmic
heights of `x` and `y`, for algebraic `x` and `y`. -/
theorem absLogHeight₁_mul_le {x y : F} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  have h := absLogHeight₁_prod_le Finset.univ (x := ![x, y]) (by simp [Fin.forall_fin_two, hx, hy])
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h

end SumProd

/-- The absolute height of `2 / 3` is `3`, computed in `ℂ`. -/
example : absMulHeight₁ ((2 / 3 : ℚ) : ℂ) = 3 := by
  rw [← eq_ratCast (Rat.castHom ℂ), absMulHeight₁_map, absMulHeight₁_eq_rpow, Rat.mulHeight₁_eq_max,
    Module.finrank_self]
  norm_num

end NumberField
