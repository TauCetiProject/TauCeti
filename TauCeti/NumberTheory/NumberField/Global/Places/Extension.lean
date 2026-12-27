/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Norm

/-!
# Normalized absolute values under a finite extension

Let `L / K` be an extension of number fields and let `w` be a place of `L` lying over the place
`v` of `K`. On the image of `K` in `L`, the normalized absolute value at `w` is the normalized
absolute value at `v` raised to the local degree `[L_w : K_v]`:

`‖x‖_w = ‖x‖_v ^ [L_w : K_v]`  for `x ∈ K`.

At a finite place the local degree is `e(w ∣ v) f(w ∣ v)`
(`IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion`). At an infinite place it is `1`,
unless `w` is complex and `v` is real, where it is `2`; this is the factor by which the squared
absolute value at a complex place differs from the absolute value at the real place below it.

The same formulas on the completions themselves are
`IsDedekindDomain.HeightOneSpectrum.norm_adicCompletionExtension` and
`NumberField.InfinitePlace.completionNormalizedAbsValue_completionMap`; this file states them for
the normalized absolute value `TauCeti.GlobalNumberFields.normalizedAbsValue` on `K` and `L`,
indexed by `TauCeti.GlobalNumberFields.Place`.

Since the local degrees above a fixed place `v` add up to `[L : K]`, multiplying over the places
`w ∣ v` gives `∏_{w ∣ v} ‖x‖_w = ‖x‖_v ^ [L : K]`. Read through the product formula, this is the
compatibility of the normalizations of `K` and `L` with one another.

In the degree-normalized absolute values `TauCeti.GlobalNumberFields.normAbs`, which are the
`[K : ℚ]`-th and `[L : ℚ]`-th roots of the normalized ones, the exponent disappears:
`∏_{w ∣ v} |x|_w = |x|_v`. For `x ≠ 0`, taking logarithms gives
`∑_{w ∣ v} log |x|_w = log |x|_v`; the local weights `[K_v : ℚ_p] / [K : ℚ]` are already part of
`|·|_v`. Grouping the places of `L` by the places of `K` below them, the products `∏_{v ∣ p} |x|_v`
over the places above a prime `p` of a ring below `𝓞 K`, for instance a prime number, and over the
infinite places do not depend on the field in which they are computed.

## Main results

* `TauCeti.GlobalNumberFields.normalizedAbsValue_inl_algebraMap` and
  `TauCeti.GlobalNumberFields.normalizedAbsValue_inr_algebraMap`: at a finite, respectively
  infinite, place `w ∣ v`, the normalized absolute value of `x ∈ K` at `w` is its normalized
  absolute value at `v` raised to the local degree.
* `TauCeti.GlobalNumberFields.finprod_normalizedAbsValue_inl_algebraMap` and
  `TauCeti.GlobalNumberFields.finprod_normalizedAbsValue_inr_algebraMap`: the product over the
  places above `v` is the `[L : K]`-th power of the normalized absolute value at `v`.
* `TauCeti.GlobalNumberFields.finprod_normAbs_inl_algebraMap` and
  `TauCeti.GlobalNumberFields.finprod_normAbs_inr_algebraMap`: the product over the places above
  `v` of the degree-normalized absolute values is the degree-normalized absolute value at `v`.
* `TauCeti.GlobalNumberFields.finprod_normAbs_inl_liesOver_algebraMap` and
  `TauCeti.GlobalNumberFields.prod_normAbs_inr_algebraMap`: the products over the places above a
  prime of a ring below `𝓞 K`, respectively over the infinite places, are the same over `K` and
  over `L`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §8 and Chapter III, §1.
* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §11.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace Module
open scoped NumberField AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A family of places `w i` of `L` whose normalized absolute values multiply to the `[L : K]`-th
power of that at a place `v` of `K` on the image of `x ∈ K` has degree-normalized absolute values
multiplying to that at `v`, since `[L : ℚ] = [K : ℚ] [L : K]`. -/
private theorem prod_normAbs_algebraMap_of_prod_normalizedAbsValue {ι : Type*} [Fintype ι]
    (w : ι → Place L) (v : Place K) (x : K)
    (h : ∏ i, normalizedAbsValue (w i) (algebraMap K L x) =
      normalizedAbsValue v x ^ finrank K L) :
    ∏ i, normAbs (w i) (algebraMap K L x) = normAbs v x := by
  -- Compare the `[L : ℚ]`-th powers of the two nonnegative sides.
  refine (pow_left_inj₀ (Finset.prod_nonneg fun i _ ↦ normAbs_nonneg _ _) (normAbs_nonneg _ _)
    (finrank_pos (R := ℚ) (M := L)).ne').mp ?_
  rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ ↦ normAbs_pow_finrank (w i) _, h,
    ← finrank_mul_finrank ℚ K L, pow_mul, normAbs_pow_finrank]

section Finite

variable (v : HeightOneSpectrum (𝓞 K))

/-- **Normalized absolute values at a finite place under extension.** If the finite place `w` of
`L` lies over the finite place `v` of `K`, then `‖x‖_w = ‖x‖_v ^ [L_w : K_v]` for `x ∈ K`. -/
theorem normalizedAbsValue_inl_algebraMap (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    normalizedAbsValue (Sum.inl w) (algebraMap K L x) =
      normalizedAbsValue (Sum.inl v) x ^ finrank (v.adicCompletion K) (w.adicCompletion L) := by
  rw [normalizedAbsValue_inl_eq_norm_coe, normalizedAbsValue_inl_eq_norm_coe,
    ← HeightOneSpectrum.adicCompletionExtension_coe K L v w,
    HeightOneSpectrum.norm_adicCompletionExtension]

attribute [local instance] Fintype.ofFinite in
/-- The product over the finite places `w ∣ v` of `L` of the normalized absolute values of
`x ∈ K` is `‖x‖_v ^ [L : K]`. -/
@[simp↓]
theorem finprod_normalizedAbsValue_inl_algebraMap (x : K) :
    ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        normalizedAbsValue (Sum.inl w.val) (algebraMap K L x) =
      normalizedAbsValue (Sum.inl v) x ^ finrank K L := by
  simp_rw [finprod_eq_prod_of_fintype, normalizedAbsValue_inl_eq_norm_coe,
    ← HeightOneSpectrum.adicCompletionExtension_coe K L v,
    TauCeti.prod_norm_adicCompletionExtension_eq_norm_pow]

attribute [local instance] Fintype.ofFinite in
/-- **Independence of the field at a finite place.** The product over the finite places `w ∣ v`
of `L` of the degree-normalized absolute values of `x ∈ K` is its degree-normalized absolute value
at `v`. For `x ≠ 0`, taking logarithms gives `∑_{w ∣ v} log (normAbs w x) = log (normAbs v x)`. -/
@[simp↓]
theorem finprod_normAbs_inl_algebraMap (x : K) :
    ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        normAbs (Sum.inl w.val) (algebraMap K L x) =
      normAbs (Sum.inl v) x := by
  rw [finprod_eq_prod_of_fintype]
  refine prod_normAbs_algebraMap_of_prod_normalizedAbsValue _ _ x ?_
  rw [← finprod_eq_prod_of_fintype, finprod_normalizedAbsValue_inl_algebraMap]

end Finite

section Tower

variable {A : Type*} [CommRing A] [Algebra A (𝓞 K)] [Algebra A (𝓞 L)]
  [IsScalarTower A (𝓞 K) (𝓞 L)] [FaithfulSMul A (𝓞 K)]

attribute [local instance] Fintype.ofFinite in
/-- **Independence of the field above a prime of a base ring.** For a ring `A` below `𝓞 K` and a
height one prime `p` of `A`, the product over the finite places of `L` above `p` of the
degree-normalized absolute values of `x ∈ K` is the product over the finite places of `K` above
`p`. For `A = ℤ` and a prime number `p`, this says that `∏_{v ∣ p} normAbs v x` does not change
when `K` is replaced by `L`.

This is not a `simp` lemma: for `A = 𝓞 K` its left side is that of `finprod_normAbs_inl_algebraMap`,
whose right side is simpler. -/
theorem finprod_normAbs_inl_liesOver_algebraMap (p : HeightOneSpectrum A) (x : K) :
    ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver p.asIdeal},
        normAbs (Sum.inl w.val) (algebraMap K L x) =
      ∏ᶠ v : {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.LiesOver p.asIdeal},
        normAbs (Sum.inl v.val) x := by
  -- The places of `L` above `p` are the places of `L` above the places of `K` above `p`.
  rw [← finprod_comp_equiv (HeightOneSpectrum.liesOverTowerEquiv (R := 𝓞 K) (C := 𝓞 L) p)]
  simp only [HeightOneSpectrum.liesOverTowerEquiv_apply]
  rw [finprod_eq_prod_of_fintype, Fintype.prod_sigma, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← finprod_eq_prod_of_fintype, finprod_normAbs_inl_algebraMap]

end Tower

section Infinite

variable (v : InfinitePlace K)

omit [NumberField K] in
/-- At an infinite place `w ∣ v`, the normalized absolute value of `x ∈ K` is the normalized
absolute value on `L_w` of the image of `x` under `K_v → L_w`. -/
private theorem normalizedAbsValue_inr_algebraMap_eq_completionMap (w : InfinitePlace L)
    [w.LiesOver v] (x : K) :
    normalizedAbsValue (Sum.inr w) (algebraMap K L x) =
      completionNormalizedAbsValue w
        (AbsoluteValue.Completion.map v.val w.val (algebraMap K v.Completion x)) := by
  rw [normalizedAbsValue_inr, ← completionNormalizedAbsValue_algebraMap,
    ← IsScalarTower.algebraMap_apply K L w.Completion,
    IsScalarTower.algebraMap_apply K v.Completion w.Completion,
    AbsoluteValue.Completion.algebraMap_apply_of_liesOver]

/-- **Normalized absolute values at an infinite place under extension.** If the infinite place `w`
of `L` lies over the infinite place `v` of `K`, then `‖x‖_w = ‖x‖_v ^ [L_w : K_v]` for `x ∈ K`.
The exponent is `2` exactly when `w` is complex and `v` is real, and `1` otherwise. -/
theorem normalizedAbsValue_inr_algebraMap (w : InfinitePlace L) [w.LiesOver v] (x : K) :
    normalizedAbsValue (Sum.inr w) (algebraMap K L x) =
      normalizedAbsValue (Sum.inr v) x ^ finrank v.Completion w.Completion := by
  rw [normalizedAbsValue_inr_algebraMap_eq_completionMap v,
    completionNormalizedAbsValue_completionMap, completionNormalizedAbsValue_algebraMap,
    normalizedAbsValue_inr]

open scoped Classical in
/-- The product over the infinite places `w ∣ v` of `L` of the normalized absolute values of
`x ∈ K` is `‖x‖_v ^ [L : K]`. -/
@[simp↓]
theorem finprod_normalizedAbsValue_inr_algebraMap (x : K) :
    ∏ᶠ w : {w : InfinitePlace L // w.LiesOver v},
        normalizedAbsValue (Sum.inr w.val) (algebraMap K L x) =
      normalizedAbsValue (Sum.inr v) x ^ finrank K L := by
  rw [finprod_eq_prod_of_fintype,
    Finset.prod_congr rfl fun w _ ↦ normalizedAbsValue_inr_algebraMap_eq_completionMap v w.val x,
    prod_completionNormalizedAbsValue_completionMap, completionNormalizedAbsValue_algebraMap,
    normalizedAbsValue_inr]

open scoped Classical in
/-- **Independence of the field at an infinite place.** The product over the infinite places
`w ∣ v` of `L` of the degree-normalized absolute values of `x ∈ K` is its degree-normalized
absolute value at `v`. For `x ≠ 0`, taking logarithms gives
`∑_{w ∣ v} log (normAbs w x) = log (normAbs v x)`. -/
@[simp↓]
theorem finprod_normAbs_inr_algebraMap (x : K) :
    ∏ᶠ w : {w : InfinitePlace L // w.LiesOver v},
        normAbs (Sum.inr w.val) (algebraMap K L x) =
      normAbs (Sum.inr v) x := by
  rw [finprod_eq_prod_of_fintype]
  refine prod_normAbs_algebraMap_of_prod_normalizedAbsValue _ _ x ?_
  rw [← finprod_eq_prod_of_fintype, finprod_normalizedAbsValue_inr_algebraMap]

end Infinite

/-- **Independence of the field at infinity.** The product over the infinite places of `L` of the
degree-normalized absolute values of `x ∈ K` is the product over the infinite places of `K`. So
`∏_{w ∣ ∞} normAbs w x` does not change when `K` is replaced by `L`. -/
@[simp↓]
theorem prod_normAbs_inr_algebraMap (x : K) :
    ∏ w : InfinitePlace L, normAbs (Sum.inr w) (algebraMap K L x) =
      ∏ v : InfinitePlace K, normAbs (Sum.inr v) x := by
  rw [InfinitePlace.prod_eq_prod_finprod_liesOver K]
  exact Finset.prod_congr rfl fun v _ ↦ finprod_normAbs_inr_algebraMap v x

end TauCeti.GlobalNumberFields
