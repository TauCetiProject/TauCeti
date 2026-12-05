/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.RingTheory.Localization.DenIdeal
import TauCeti.RingTheory.DedekindDomain.DenIdeal

/-!
# The logarithmic height as a sum over the places

For a number field `K` and `x : K`, write `ℓ_v(x) = log ‖x‖_v` for the logarithm of the normalized
absolute value of `x` at a place `v` of `K`, finite or infinite. At an infinite place `w` this is
`w.mult * log (w x)`, the weighted logarithm, and at a finite place it is the logarithm of the
`v`-adic absolute value. For `x ≠ 0` only finitely many `ℓ_v(x)` are nonzero, and:

* `∑ᶠ v, ℓ_v(x) = 0`: the product formula in logarithmic form;
* `logHeight₁ x = ∑ᶠ v, ℓ_v(x)⁺`: the logarithmic height is the sum of the positive parts;
* `2 * logHeight₁ x = ∑ᶠ v, |ℓ_v(x)|`: since the `ℓ_v(x)` sum to zero, their positive and
  negative parts have the same total;
* `|ℓ_v(x)| ≤ logHeight₁ x` at every single place.

These identities say that the height of `x` is half the `ℓ¹` norm of its vector of weighted
logarithms. Applied to the units of `𝓞 K`, whose vector is supported on the infinite places, they
compare the height of a unit with its image under the logarithmic embedding of Dirichlet's unit
theorem, and applied to `S`-units they do the same for the `S`-logarithmic embedding. Every
statement holds for `x = 0` as well, where all the terms vanish.

The multiplicative height of a tuple `x` is likewise the product over all places of its largest
normalized absolute value, `mulHeight x = ∏ᶠ v, max_i ‖x_i‖_v`.

## Main results

* `TauCeti.GlobalNumberFields.mulHeight_eq_finprod_iSup_normalizedAbsValue`:
  `mulHeight x = ∏ᶠ v, ⨆ i, ‖x i‖_v` for a nonzero tuple `x`.
* `TauCeti.GlobalNumberFields.finsum_log_normalizedAbsValue`: the product formula,
  `∑ᶠ v, log ‖x‖_v = 0`.
* `TauCeti.GlobalNumberFields.logHeight₁_eq_finsum_posLog_normalizedAbsValue`:
  `logHeight₁ x = ∑ᶠ v, log⁺ ‖x‖_v`.
* `TauCeti.GlobalNumberFields.two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue`:
  `2 * logHeight₁ x = ∑ᶠ v, |log ‖x‖_v|`.
* `TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁`:
  `|log ‖x‖_v| ≤ logHeight₁ x`.
* `IsDedekindDomain.HeightOneSpectrum.abs_log_valuation_mul_log_absNorm_le_logHeight₁`: Liouville's
  inequality at a finite place, `|ord_v(x)| log N(v) ≤ logHeight₁ x`.
* `NumberField.InfinitePlace.abs_mult_mul_log_le_logHeight₁`,
  `NumberField.InfinitePlace.abs_log_le_logHeight₁` and
  `NumberField.FinitePlace.abs_log_le_logHeight₁`: the same bound at a single place, for the
  absolute value of an `InfinitePlace`, with or without its multiplicity as a weight, and for
  that of a `FinitePlace`.
* `TauCeti.GlobalNumberFields.finsum_comp_log_normalizedAbsValue_eq_sum`: for `f` with `f 0 = 0`
  and `x` a unit outside a finite set `S` of finite places, `∑ᶠ v, f (log ‖x‖_v)` is a finite sum
  over `S` and the infinite places.
* `TauCeti.GlobalNumberFields.sum_log_adicAbv_add_sum_mult_mul_log_eq_zero` and
  `TauCeti.GlobalNumberFields.two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log`:
  the same identities as finite sums over the infinite places and a finite set `S` of finite
  places outside which `x` is a unit.
* `NumberField.absNorm_denIdeal_eq_finprod_max`: the denominator ideal norm is the product
  of finite absolute values clipped below at `1`.
* `NumberField.prod_inv_finitePlace_le_prod_infinitePlace`: the product formula bounds the
  inverse product over a finite set of finite places when the element is integral elsewhere.

## References

* Y. Bugeaud and K. Győry, *Bounds for the solutions of unit equations*, Acta Arith. **74**
  (1996), 67–80, §3, formula (12).
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, §1.5.
-/

public section

open Function IsDedekindDomain NumberField Height Real
open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithms of the normalized absolute values of an element of a number field vanish at
all but finitely many places. -/
theorem hasFiniteSupport_log_normalizedAbsValue (x : K) :
    HasFiniteSupport fun v : Place K ↦ log (normalizedAbsValue v x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteSupport]
  · refine (hasFiniteMulSupport_normalizedAbsValue hx).subset fun v hv ↦ ?_
    contrapose hv
    simp [notMem_mulSupport.mp hv]

/-- The positive parts of the logarithms of the normalized absolute values of an element of a
number field vanish at all but finitely many places. -/
private theorem hasFiniteSupport_posLog_normalizedAbsValue (x : K) :
    HasFiniteSupport fun v : Place K ↦ log⁺ (normalizedAbsValue v x) := by
  simpa only [← posLog_apply] using
    HasFiniteSupport.fun_comp (hasFiniteSupport_log_normalizedAbsValue x) (g := max 0)
      (max_self 0)

/-- **The product formula** in logarithmic form: the logarithms of the normalized absolute values
of an element of a number field sum to zero over all places. -/
@[simp]
theorem finsum_log_normalizedAbsValue (x : K) :
    ∑ᶠ v : Place K, log (normalizedAbsValue v x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← log_finprod fun v ↦ normalizedAbsValue_pos v hx, finprod_normalizedAbsValue_eq_one hx,
      log_one]

/-- The logarithmic height of an element of a number field is the sum, over all places, of the
positive parts `log⁺ ‖x‖_v` of the logarithms of its normalized absolute values. -/
theorem logHeight₁_eq_finsum_posLog_normalizedAbsValue (x : K) :
    logHeight₁ x = ∑ᶠ v : Place K, log⁺ (normalizedAbsValue v x) := by
  rw [finsum_sum_type _ (HasFiniteSupport.comp_of_injective Sum.inl_injective
      (hasFiniteSupport_posLog_normalizedAbsValue x)) (Set.toFinite _),
    finsum_eq_sum_of_fintype (α := InfinitePlace K), NumberField.logHeight₁_eq, add_comm,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

/-- Twice the logarithmic height of an element of a number field is the sum, over all places, of
the absolute values `|log ‖x‖_v|`. Since these logarithms sum to zero, their positive and negative
parts contribute equally. -/
theorem two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue (x : K) :
    2 * logHeight₁ x = ∑ᶠ v : Place K, |log (normalizedAbsValue v x)| := by
  simp_rw [abs_log_eq_posLog_add_posLog_inv, ← map_inv₀]
  rw [finsum_add_distrib (hasFiniteSupport_posLog_normalizedAbsValue x)
      (hasFiniteSupport_posLog_normalizedAbsValue x⁻¹),
    ← logHeight₁_eq_finsum_posLog_normalizedAbsValue,
    ← logHeight₁_eq_finsum_posLog_normalizedAbsValue, logHeight₁_inv, two_mul]

/-- The logarithm of the normalized absolute value of `x` at any single place is at most the
logarithmic height of `x`. -/
theorem log_normalizedAbsValue_le_logHeight₁ (v : Place K) (x : K) :
    log (normalizedAbsValue v x) ≤ logHeight₁ x := by
  rw [logHeight₁_eq_finsum_posLog_normalizedAbsValue]
  exact ((le_max_right 0 _).trans_eq posLog_apply.symm).trans <|
    single_le_finsum v (hasFiniteSupport_posLog_normalizedAbsValue x) fun _ ↦ posLog_nonneg

/-- The logarithm of the normalized absolute value of `x` at any single place is at most the
logarithmic height of `x` in absolute value. This sharpens the classical bound by `2 * h(x)`. -/
theorem abs_log_normalizedAbsValue_le_logHeight₁ (v : Place K) (x : K) :
    |log (normalizedAbsValue v x)| ≤ logHeight₁ x := by
  refine abs_le.mpr ⟨?_, log_normalizedAbsValue_le_logHeight₁ v x⟩
  have := log_normalizedAbsValue_le_logHeight₁ v x⁻¹
  rwa [map_inv₀, log_inv, logHeight₁_inv, neg_le] at this

/-- If `x` has normalized absolute value `1` outside a nonempty finite set `T` of places, then at
some place `v ∈ T` the logarithm `log ‖x‖_v` is at most `-logHeight₁ x / #T`. Indeed, by the
product formula the negative parts of these logarithms sum to `-logHeight₁ x`. -/
theorem exists_mem_log_normalizedAbsValue_le_neg_logHeight₁_div {T : Finset (Place K)}
    (hT : T.Nonempty) {x : K} (hx : ∀ v ∉ T, normalizedAbsValue v x = 1) :
    ∃ v ∈ T, log (normalizedAbsValue v x) ≤ -logHeight₁ x / T.card := by
  have hsupp {f : ℝ → ℝ} (hf : f 1 = 0) : support (fun v ↦ f (normalizedAbsValue v x)) ⊆ T :=
    fun v hv ↦ by
      by_contra h
      exact hv (by simp [hx v h, hf])
  -- The negative parts of the logarithms sum to `-logHeight₁ x`.
  have hsum : ∑ v ∈ T, min (log (normalizedAbsValue v x)) 0 = -logHeight₁ x := by
    have h0 := finsum_log_normalizedAbsValue x
    rw [finsum_eq_sum_of_support_subset _ (hsupp (f := log) log_one)] at h0
    rw [logHeight₁_eq_finsum_posLog_normalizedAbsValue,
      finsum_eq_sum_of_support_subset _ (hsupp (f := (log⁺ ·)) posLog_one)]
    have hmin (y : ℝ) : min (log y) 0 = log y - log⁺ y := by
      rw [posLog_apply]
      rcases le_total (log y) 0 with h | h <;> simp [h]
    simp only [hmin, Finset.sum_sub_distrib, h0, zero_sub]
  obtain ⟨v, hv, hle⟩ := Finset.exists_le_of_sum_le hT
    (f := fun v ↦ min (log (normalizedAbsValue v x)) 0) (g := fun _ ↦ -logHeight₁ x / T.card)
    (le_of_eq (by rw [hsum, Finset.sum_const, nsmul_eq_mul]; field_simp [hT.card_pos.ne']))
  refine ⟨v, hv, ?_⟩
  rcases le_or_gt (log (normalizedAbsValue v x)) 0 with h | h
  · rwa [min_eq_left h] at hle
  · -- A positive logarithm forces a positive height, contradicting `0 ≤ -logHeight₁ x / #T`.
    rw [min_eq_right h.le, le_div_iff₀ (by exact_mod_cast hT.card_pos)] at hle
    linarith [log_normalizedAbsValue_le_logHeight₁ v x]

/-- The multiplicative height of a nonzero tuple of elements of a number field is the product,
over all places, of its largest normalized absolute value. -/
theorem mulHeight_eq_finprod_iSup_normalizedAbsValue {ι : Type*} [Finite ι] {x : ι → K}
    (hx : x ≠ 0) : mulHeight x = ∏ᶠ v : Place K, ⨆ i, normalizedAbsValue v (x i) := by
  have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  rw [NumberField.mulHeight_eq hx, finprod_sum_type _ (HasFiniteMulSupport.comp_of_injective
      Sum.inl_injective (hasFiniteMulSupport_iSup_normalizedAbsValue hx)) (Set.toFinite _),
    finprod_eq_prod_of_fintype (α := InfinitePlace K), mul_comm,
    ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  congr 1
  · simp [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp_rw [normalizedAbsValue_inr]
    exact Finite.map_iSup_of_monotoneOn (pow_left_monotoneOn (M₀ := ℝ))
      fun i ↦ Set.mem_Ici.mpr (apply_nonneg w (x i))

section Finset

variable (S : Finset (HeightOneSpectrum (𝓞 K))) {x : K}

/-- If `x` is a unit outside a finite set `S` of finite places and `f 0 = 0`, then the sum of
`f (log ‖x‖_v)` over all places is a sum over the places of `S` plus a sum over the infinite
places. -/
theorem finsum_comp_log_normalizedAbsValue_eq_sum {f : ℝ → ℝ} (hf : f 0 = 0)
    (hS : ∀ v ∉ S, HeightOneSpectrum.adicAbv K v x = 1) :
    ∑ᶠ v : Place K, f (log (normalizedAbsValue v x)) =
      ∑ v ∈ S, f (log (HeightOneSpectrum.adicAbv K v x)) +
        ∑ w : InfinitePlace K, f (w.mult * log (w x)) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := S.disjSum Finset.univ), Finset.sum_disjSum]
  · simp [log_pow]
  · rintro (v | w) hv
    · contrapose hv
      simp [hS v (by simpa using hv), hf]
    · simp

/-- **The product formula** in logarithmic form, for an element `x` of a number field which is a
unit outside a finite set `S` of finite places: the logarithms of its absolute values at the
places of `S`, and its weighted logarithms at the infinite places, sum to zero. -/
theorem sum_log_adicAbv_add_sum_mult_mul_log_eq_zero
    (hS : ∀ v ∉ S, HeightOneSpectrum.adicAbv K v x = 1) :
    ∑ v ∈ S, log (HeightOneSpectrum.adicAbv K v x) +
      ∑ w : InfinitePlace K, w.mult * log (w x) = 0 := by
  simpa using (finsum_comp_log_normalizedAbsValue_eq_sum S (f := id) rfl hS).symm.trans
    (finsum_log_normalizedAbsValue x)

/-- Twice the logarithmic height of an element `x` of a number field which is a unit outside a
finite set `S` of finite places is the `ℓ¹` norm of its vector of logarithms at the places of `S`
and weighted logarithms at the infinite places. -/
theorem two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log
    (hS : ∀ v ∉ S, HeightOneSpectrum.adicAbv K v x = 1) :
    2 * logHeight₁ x = ∑ v ∈ S, |log (HeightOneSpectrum.adicAbv K v x)| +
      ∑ w : InfinitePlace K, w.mult * |log (w x)| := by
  rw [two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue,
    finsum_comp_log_normalizedAbsValue_eq_sum S (f := abs) abs_zero hS]
  simp [abs_mul]

end Finset

end TauCeti.GlobalNumberFields

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- **Liouville's inequality at a finite place.** The absolute value of the order
`-WithZero.log (v.valuation K x)` of an element `x` of a number field at a finite place `v`,
weighted by the logarithm of the norm of `v`, is at most the logarithmic height of `x`. Both sides
vanish at `x = 0`. -/
theorem abs_log_valuation_mul_log_absNorm_le_logHeight₁ (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    |WithZero.log (v.valuation K x)| * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  rw [Int.cast_abs, ← abs_of_nonneg (log_natCast_nonneg (Ideal.absNorm v.asIdeal)), ← abs_mul,
    ← NumberField.HeightOneSpectrum.log_adicAbv,
    ← TauCeti.GlobalNumberFields.normalizedAbsValue_inl]
  exact TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁ _ x

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- **Liouville's inequality at an infinite place.** The logarithm of the absolute value of an
element `x` of a number field at an infinite place `w`, weighted by `w.mult`, is at most the
logarithmic height of `x` in absolute value. Both sides vanish at `x = 0`. -/
theorem abs_mult_mul_log_le_logHeight₁ (w : InfinitePlace K) (x : K) :
    |w.mult * log (w x)| ≤ logHeight₁ x := by
  simpa [log_pow] using
    TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁ (Sum.inr w) x

/-- **Liouville's inequality at an infinite place**, unweighted: the logarithm of the absolute
value of an element `x` of a number field at an infinite place `w` is at most the logarithmic
height of `x` in absolute value. Both sides vanish at `x = 0`. -/
theorem abs_log_le_logHeight₁ (w : InfinitePlace K) (x : K) : |log (w x)| ≤ logHeight₁ x := by
  refine le_trans ?_ (abs_mult_mul_log_le_logHeight₁ w x)
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by simp [w.one_le_mult])

end NumberField.InfinitePlace

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- **Liouville's inequality at a finite place**, for the absolute value of a `FinitePlace`: the
logarithm of the absolute value of an element `x` of a number field at a finite place `v` is at
most the logarithmic height of `x` in absolute value. Both sides vanish at `x = 0`. -/
theorem abs_log_le_logHeight₁ (v : FinitePlace K) (x : K) : |log (v x)| ≤ logHeight₁ x := by
  have h := TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁
    (Sum.inl v.maximalIdeal) x
  rwa [TauCeti.GlobalNumberFields.normalizedAbsValue_inl, ← FinitePlace.norm_embedding,
    ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h

end NumberField.FinitePlace

namespace NumberField

variable {E : Type*} [Field E] [NumberField E]

open Ideal in
/-- The denominator norm of a field element is the product of its finite absolute values
clipped below at `1`. -/
theorem absNorm_denIdeal_eq_finprod_max (y : E) :
    (absNorm (Algebra.denIdeal (R := 𝓞 E) E y) : ℝ) =
      ∏ᶠ v : FinitePlace E, max 1 (v y) := by
  obtain rfl | hy := eq_or_ne y 0
  · simp
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (𝓞 E) y
  have hd₀ := nonZeroDivisors.ne_zero hd
  have ha : a ≠ 0 := by rintro rfl; simp at hy
  have hdk : (algebraMap (𝓞 E) E d) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd₀
  let I : Ideal (𝓞 E) := span {a} ⊔ span {d}
  let D : Ideal (𝓞 E) := Algebra.denIdeal E (algebraMap (𝓞 E) E a / algebraMap (𝓞 E) E d)
  have hID : D * I = span {d} := Algebra.denIdeal_div_mul_sup_span_singleton a hd₀
  let f : Bool → 𝓞 E := fun i ↦ cond i a d
  have hf : f ≠ 0 := fun h ↦ hd₀ (congrFun h false)
  have hsup (v : FinitePlace E) : (⨆ i, v (f i)) = max (v a) (v d) := by
    refine le_antisymm (ciSup_le ?_) (max_le ?_ ?_)
    · intro i; cases i <;> simp [f]
    · exact le_ciSup (Finite.bddAbove_range fun i : Bool ↦ v (f i)) true
    · exact le_ciSup (Finite.bddAbove_range fun i : Bool ↦ v (f i)) false
  have hI : span (Set.range f) = I := by
    rw [span_range_eq_iSup, iSup_bool_eq]
    simp [f, I]
  have h := absNorm_mul_finprod_finitePlace_eq_one hf
  simp only [hI, hsup] at h
  have hn := congrArg (fun J : Ideal (𝓞 E) ↦ (absNorm J : ℝ)) hID
  simp only [map_mul, Nat.cast_mul] at hn
  have hnum : Function.HasFiniteMulSupport (fun v : FinitePlace E ↦ max (v a) (v d)) := by
    exact Function.HasFiniteMulSupport.max
      (FinitePlace.hasFiniteMulSupport (RingOfIntegers.coe_ne_zero_iff.mpr ha))
      (FinitePlace.hasFiniteMulSupport hdk)
  calc
    (absNorm D : ℝ) = (absNorm I * ∏ᶠ v : FinitePlace E, max (v a) (v d)) * absNorm D := by
      rw [h, one_mul]
    _ = (∏ᶠ v : FinitePlace E, max (v a) (v d)) * absNorm (span {d}) := by
      rw [← mul_rotate, hn, mul_comm]
    _ = _ := by
      have hdprod : (absNorm (span {d}) : ℝ) = (∏ᶠ v : FinitePlace E, v d)⁻¹ := by
        rw [FinitePlace.prod_eq_inv_abs_norm_int hd₀, inv_inv, Ideal.absNorm_span_singleton]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      simp_rw [map_div₀]
      calc _ = (∏ᶠ v : FinitePlace E, max (v a) (v d) / v d) := by
            rw [finprod_div_distrib hnum (FinitePlace.hasFiniteMulSupport hdk), hdprod,
              div_eq_mul_inv]
        _ = _ := finprod_congr fun v ↦ by
          rw [← max_div_div_right (map_pos_of_ne_zero v hdk).le,
            div_self (map_pos_of_ne_zero v hdk).ne', max_comm]

/-- For an element integral outside `T`, the inverse product of its finite absolute values
at `T` is bounded by the archimedean product, with the complex places counted twice. -/
theorem prod_inv_finitePlace_le_prod_infinitePlace {T : Finset (FinitePlace E)} {y : E}
    (hy : y ≠ 0) (hT : ∀ v ∉ T, v y ≤ 1) :
    ∏ v ∈ T, (v y)⁻¹ ≤ ∏ v : InfinitePlace E, v y ^ v.mult := by
  classical
  have hfin : Function.HasFiniteMulSupport (fun v : FinitePlace E ↦ v y) :=
    FinitePlace.hasFiniteMulSupport hy
  have hnorm : (∏ᶠ v : FinitePlace E, v y)⁻¹ = ((|Algebra.norm ℚ y| : ℚ) : ℝ) := by
    rw [FinitePlace.prod_eq_inv_abs_norm hy, Rat.cast_inv, inv_inv]
  rw [InfinitePlace.prod_eq_abs_norm, ← hnorm, ← finprod_inv_distrib, ← finprod_mem_coe_finset]
  rw [finprod_mem_def]
  have hinv : Function.HasFiniteMulSupport (fun v : FinitePlace E ↦ (v y)⁻¹) :=
    hfin.fun_comp inv_one
  refine finprod_le_finprod₀ ?_ ?_ hinv ?_
  · rw [Function.HasFiniteMulSupport, Set.mulSupport_mulIndicator]
    exact T.finite_toSet.inter_of_left _
  · intro v
    by_cases hv : v ∈ T <;> simp [hv, inv_nonneg, apply_nonneg]
  · intro v
    by_cases hv : v ∈ T
    · simp [hv]
    · simpa [hv] using (one_le_inv₀ (map_pos_of_ne_zero v hy)).mpr (hT v hv)

end NumberField
