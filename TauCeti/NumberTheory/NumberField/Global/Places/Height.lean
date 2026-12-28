/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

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

In the degree normalization `|x|_v = ‖x‖_v ^ (1 / [K : ℚ])`, the logarithms `log |x|_v` are the
`ℓ_v(x)` divided by `[K : ℚ]`, so they also sum to zero. If they are at most `0` at every finite
place outside a finite set `S`, as for an algebraic integer, then their sum over `S` is at least
minus their sum over the infinite places.

To bound the terms at a finite place `v` for a determinant, let `B` be a matrix of size `N` with
entries in the unit ball of `|·|_v`. If `B` is entrywise within `ε` of a matrix of rank at most `r`,
then `|det B|_v ≤ ε ^ (N - r)`.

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
* `TauCeti.GlobalNumberFields.finsum_log_normAbs`: the product formula for the degree-normalized
  absolute values, `∑ᶠ v, log |x|_v = 0`, where `log |x|_v = log ‖x‖_v / [K : ℚ]`
  (`TauCeti.GlobalNumberFields.log_normAbs`).
* `TauCeti.GlobalNumberFields.neg_sum_log_normAbs_inr_le_sum_log_normAbs_inl`: if `|x|_v ≤ 1`
  at every finite place outside a finite set `S`, then
  `-∑_{w | ∞} log |x|_w ≤ ∑_{v ∈ S} log |x|_v`. The same inequality for logarithms to a base
  `b ≥ 1` is `TauCeti.GlobalNumberFields.neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl`.
* `TauCeti.GlobalNumberFields.normAbs_inl_det_le_pow_of_rank_le`: the determinant near a matrix of
  low rank, at a finite place.
* `TauCeti.GlobalNumberFields.eq_zero_of_forall_normAbs_le_of_finprod_lt_one`: an element with
  `|x|_v ≤ c v` at every place, where `∏ᶠ v, c v < 1`, is zero.
* `TauCeti.GlobalNumberFields.sum_log_adicAbv_add_sum_mult_mul_log_eq_zero` and
  `TauCeti.GlobalNumberFields.two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log`:
  the same identities as finite sums over the infinite places and a finite set `S` of finite
  places outside which `x` is a unit.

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

/-! ### Degree-normalized logarithms -/

/-- **The product formula** in degree-normalized logarithmic form: the logarithms `log |x|_v` of
the degree-normalized absolute values of an element of a number field sum to zero over all
places. -/
@[simp]
theorem finsum_log_normAbs (x : K) : ∑ᶠ v : Place K, log (normAbs v x) = 0 := by
  simp_rw [log_normAbs, div_eq_mul_inv]
  rw [← finsum_mul, finsum_log_normalizedAbsValue, zero_mul]

/-- If `|x|_v ≤ 1` at every finite place `v` outside a finite set `S`, for instance if `x` is an
algebraic integer (`TauCeti.GlobalNumberFields.normAbs_inl_le_one_of_isIntegral`), then the
logarithms `log |x|_v` at the places of `S` sum to at least minus their sum over the infinite
places. Indeed these logarithms sum to zero over all places, and are at most zero at the remaining
ones. For `S = ∅` this says that the sum over the infinite places is nonnegative. -/
theorem neg_sum_log_normAbs_inr_le_sum_log_normAbs_inl {x : K}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hx : ∀ v ∉ S, normAbs (.inl v) x ≤ 1) :
    -∑ w : InfinitePlace K, log (normAbs (.inr w) x) ≤ ∑ v ∈ S, log (normAbs (.inl v) x) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp only [map_zero, log_zero, Finset.sum_const_zero, neg_zero, le_refl]
  have h := (S.disjSum Finset.univ).finprod_le_prod_of_le_one₀ (hasFiniteMulSupport_normAbs h0)
    (fun v ↦ normAbs_nonneg v x) (by simpa using hx)
  rw [finprod_normAbs_eq_one h0] at h
  have hlog := log_nonneg h
  rwa [log_prod fun v _ ↦ (normAbs_pos v h0).ne', Finset.sum_disjSum, ← neg_le_iff_add_nonneg]
    at hlog

/-- The inequality `neg_sum_log_normAbs_inr_le_sum_log_normAbs_inl` for logarithms to a base
`b ≥ 1`: if `|x|_v ≤ 1` at every finite place `v` outside a finite set `S`, then the logarithms
`log_b |x|_v` at the places of `S` sum to at least minus their sum over the infinite places. -/
theorem neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl {b : ℝ} (hb : 1 ≤ b) {x : K}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hx : ∀ v ∉ S, normAbs (.inl v) x ≤ 1) :
    -∑ w : InfinitePlace K, logb b (normAbs (.inr w) x) ≤
      ∑ v ∈ S, logb b (normAbs (.inl v) x) := by
  simp_rw [logb, ← Finset.sum_div, ← neg_div]
  exact div_le_div_of_nonneg_right (neg_sum_log_normAbs_inr_le_sum_log_normAbs_inl hx)
    (log_nonneg hb)

/-- **The product formula as a vanishing criterion.** An element of a number field whose
degree-normalized absolute values are bounded by `c v` at every place `v`, with `∏ᶠ v, c v < 1`,
is zero. For `c v = 2 ^ b v` the condition is `∑ᶠ v, b v < 0`. Such bounds `c v` are `1` at
almost every place, as `∏ᶠ` is `1` otherwise. -/
theorem eq_zero_of_forall_normAbs_le_of_finprod_lt_one {x : K} {c : Place K → ℝ}
    (hx : ∀ v, normAbs v x ≤ c v) (hlt : ∏ᶠ v, c v < 1) : x = 0 := by
  by_contra h0
  have hc : HasFiniteMulSupport c := by
    by_contra hc
    exact hlt.ne (finprod_of_infinite_mulSupport hc)
  have h := finprod_le_finprod₀ (hasFiniteMulSupport_normAbs h0) (fun v ↦ normAbs_nonneg v x) hc hx
  rw [finprod_normAbs_eq_one h0] at h
  exact (h.trans_lt hlt).false

/-! ### Determinants at a finite place -/

/-- **The determinant near a matrix of low rank, at a finite place.** Let `B` and `Z` be square
matrices of size `N` over a number field, with `|B i j|_v ≤ 1` for all entries of `B` at a finite
place `v`, for instance if they are algebraic integers
(`TauCeti.GlobalNumberFields.normAbs_inl_le_one_of_isIntegral`). If `Z` has rank at most `r` and
the entries of `B - Z` have absolute value at most `ε` at `v`, then `|det B|_v ≤ ε ^ (N - r)`. The
counterpart at an infinite place is
`NumberField.InfinitePlace.apply_det_le_archNorm_pow_mul_archNorm_sub_pow`. -/
theorem normAbs_inl_det_le_pow_of_rank_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : HeightOneSpectrum (𝓞 K)) {B Z : Matrix ι ι K} {r : ℕ} {ε : ℝ}
    (hB : ∀ i j, normAbs (.inl v) (B i j) ≤ 1) (hZ : Z.rank ≤ r)
    (hBZ : ∀ i j, normAbs (.inl v) ((B - Z) i j) ≤ ε) :
    normAbs (.inl v) B.det ≤ ε ^ (Fintype.card ι - r) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hε0 : 0 ≤ ε := (normAbs_nonneg _ _).trans (hBZ i₀ i₀)
  -- Work with the `v`-adic absolute value, the `[K : ℚ]`-th power of `|·|_v`.
  have hna := HeightOneSpectrum.isNonarchimedean_adicAbv K v
  have hpow {x : K} {t : ℝ} (h : normAbs (.inl v) x ≤ t) :
      HeightOneSpectrum.adicAbv K v x ≤ t ^ Module.finrank ℚ K := by
    rw [← normalizedAbsValue_inl, ← normAbs_pow_finrank]
    exact pow_le_pow_left₀ (normAbs_nonneg _ _) h _
  have hB1 (i j : ι) : HeightOneSpectrum.adicAbv K v (B i j) ≤ 1 := by simpa using hpow (hB i j)
  refine (pow_le_pow_iff_left₀ (normAbs_nonneg _ _) (pow_nonneg hε0 _)
    (Module.finrank_pos (R := ℚ) (M := K)).ne').1 ?_
  rw [normAbs_pow_finrank, normalizedAbsValue_inl, pow_right_comm]
  rcases le_total ε 1 with hε1 | hε1
  · have hZ1 (i j : ι) : HeightOneSpectrum.adicAbv K v (Z i j) ≤ 1 := by
      have h := hna (B i j) (-((B - Z) i j))
      rw [AbsoluteValue.map_neg, Matrix.sub_apply, neg_sub, add_sub_cancel] at h
      exact h.trans (max_le (hB1 i j) ((hpow (hBZ i j)).trans (pow_le_one₀ hε0 hε1)))
    simpa using Matrix.abv_det_add_le_pow_of_rank_map_le hna (f := RingHom.id K)
      Function.injective_id (r := r) (by simpa using hZ) hZ1 (pow_le_one₀ hε0 hε1)
      fun i j ↦ hpow (hBZ i j)
  · -- For `ε ≥ 1` the bound follows from `|det B|_v ≤ 1`.
    exact (Matrix.abv_det_le_one_of_isNonarchimedean hna hB1).trans
      (one_le_pow₀ (one_le_pow₀ hε1))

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
