/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.FamilyOverPairs.PadicPrime
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.GenericSection

import TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula
import TauCeti.NumberTheory.Height.NumberField

/-!
# Upper bounds for the heights of constant families

Let `K` be a number field with a complex embedding `f`, and `x ∈ K`. For a finite place `w` of
`K` over the prime `ℓ`, write `|x|_w` for the absolute value at `w` that extends `|·|_ℓ`, the
local-degree root of Mathlib's finite place `‖x‖_w = |x|_w ^ [K_w : ℚ_ℓ]`. By
`TauCeti.PrimePadicIso.norm_iso_apply_eq_relativeAbsValue`, every pair `ι` over `ℓ` has
`|ι(f x)| = |x|_w` at the place `w` of its prime. So the constant family `f x` has height at
most `Σ_ℓ max_{w | ℓ} log⁺ |x|_w`: take the multiplier `H = 1`, `α = 0`, and at `ℓ` the exponent
`max_{w | ℓ} log⁺ |x|_w`. Bounding each maximum by the sum of the `log⁺ ‖x‖_w` over `w | ℓ` gives
the weaker bound `Σ_w log⁺ ‖x‖_w`, the finite part of the logarithmic height of `x` relative to
`K`. With the archimedean part, it is `[K : ℚ] h(x) - Σ_η log⁺ |η(x)|`, `h` the absolute
logarithmic Weil height and `η` running over the complex embeddings of `K`.

For `x ≠ 0` the lower bound of `TauCeti.PrimePadicIso.HeightLe.neg_finrank_mul_le_log_abs_norm`
reads as a bound for an Arakelov degree. The normalised degree
`deg^(x 𝓞 K) / [K : ℚ] = -log |N_{K/ℚ}(x)| / [K : ℚ]` of the hermitian line `x 𝓞 K` with the
metrics `|σ(·)|` is at most every height bound of the constant family `f x`. For `x ∈ ℚ^×`
the height bounds are exactly the upper bounds of `deg^(x ℤ) = -log |x|`.

These are parts (b) and (e) of §7.2 of the ShortGRH roadmap
`OneSidedPrimeSumBoundsAndAdmissibleData`; parts (c) and (d) are in
`TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula`, part (a) in
`TauCeti.NumberTheory.Height.FamilyOverPairs.PadicPrime`.

## Main results

* `TauCeti.PrimePadicIso.heightLe_const_of_forall_posLog_le`: a height bound for the constant
  family `f x` from exponents `e_ℓ ≥ log⁺ |x|_w` for all `w | ℓ`.
* `TauCeti.PrimePadicIso.heightLe_const_finsum_iSup`: the constant family `f x` has height at most
  `Σ_ℓ max_{w | ℓ} log⁺ |x|_w`.
* `TauCeti.PrimePadicIso.heightLe_const_finsum_posLog`: it has height at most
  `Σ_w log⁺ ‖x‖_w`, summed over the finite places `w` of `K`.
* `TauCeti.PrimePadicIso.heightLe_const_logHeight₁_sub`,
  `TauCeti.PrimePadicIso.heightLe_const_finrank_mul_absLogHeight₁_sub`: it has height at most
  `[K : ℚ] h(x) - Σ_η log⁺ |η(x)|`. For an algebraic complex number `z`, the case `K = ℚ(z)` with
  the inclusion as `f` is the bound `n h(z) - Σ_η log⁺ |η(z)|` with `n = [ℚ(z) : ℚ]`.
* `TauCeti.PrimePadicIso.HeightLe.lineDegree_div_finrank_le`: a height bound `c` of the constant
  family `f x` bounds the normalised Arakelov degree of `x 𝓞 K`.
* `TauCeti.PrimePadicIso.heightLe_ratCast_iff_lineDegree_le`: for `q ∈ ℚ^×`, the constant family
  `q` has height at most `c` exactly when `deg^(q ℤ) ≤ c`.

## References

* E. Bombieri, W. Gubler, *Heights in Diophantine geometry*, §1.5.
-/

public section

open Finset Module NumberField IsDedekindDomain
open scoped Real nonZeroDivisors

namespace TauCeti.PrimePadicIso

variable {K : Type*} [Field K] [NumberField K]

/-- A nonnegative real number is at most the exponential of its positive logarithm. -/
private theorem le_exp_posLog {a : ℝ} (ha : 0 ≤ a) : a ≤ Real.exp (log⁺ a) := by
  rcases le_or_gt a 1 with h | h
  · exact h.trans (Real.one_le_exp Real.posLog_nonneg)
  · rw [Real.posLog_eq_log (by rw [abs_of_nonneg ha]; exact h.le), Real.exp_log (by linarith)]

/-- At a finite place `w`, the positive logarithm of the absolute value `|x|_w` extending `|·|_ℓ`
is at most that of the finite place `‖x‖_w = |x|_w ^ [K_w : ℚ_ℓ]`. -/
private theorem posLog_relativeAbsValue_le (w : FinitePlace K) (x : K) :
    log⁺ (w.relativeAbsValue ℚ x) ≤ log⁺ (w x) := by
  rcases le_or_gt (w.relativeAbsValue ℚ x) 1 with h | h
  · rw [(Real.posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg (by positivity)])]
    exact Real.posLog_nonneg
  · rw [← FinitePlace.relativeAbsValue_pow_localDegree w (K := ℚ) x]
    exact Real.posLog_le_posLog (by linarith)
      (le_self_pow₀ h.le (FinitePlace.localDegree_pos (K := ℚ) w).ne')

/-- Only finitely many finite places `w` have `log⁺ ‖x‖_w ≠ 0`. -/
private theorem hasFiniteSupport_posLog (x : K) :
    (fun w : FinitePlace K ↦ log⁺ (w x)).HasFiniteSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h ↦ hw ?_
    simp [h]

/-- A finite place of `K` lies over at most one prime number. -/
private theorem eq_of_natCast_mem_maximalIdeal {w : FinitePlace K} {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpw : (p : 𝓞 K) ∈ w.maximalIdeal.asIdeal)
    (hqw : (q : 𝓞 K) ∈ w.maximalIdeal.asIdeal) : p = q := by
  by_contra hne
  obtain ⟨a, b, hab⟩ :=
    (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hne)).map
      (Int.castRingHom (𝓞 K))
  apply w.maximalIdeal.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact add_mem (Ideal.mul_mem_left _ _ hpw) (Ideal.mul_mem_left _ _ hqw)

open Classical in
/-- Grouping by the prime below: for a finite set `S` of prime numbers and nonnegative weights
`a_w` on the finite places, `Σ_{ℓ ∈ S} Σ_{w | ℓ} a_w ≤ Σ_w a_w`, summing over a finite set of
finite places. -/
private theorem sum_sum_filter_le (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (T : Finset (FinitePlace K)) (a : FinitePlace K → ℝ) (ha : ∀ w, 0 ≤ a w) :
    ∑ ℓ ∈ S, ∑ w ∈ T with (ℓ : 𝓞 K) ∈ w.maximalIdeal.asIdeal, a w ≤ ∑ w ∈ T, a w := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun w _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left (ha w) ?_
  exact_mod_cast card_le_one.mpr fun p hp q hq ↦
    eq_of_natCast_mem_maximalIdeal (hS p (mem_filter.mp hp).1) (hS q (mem_filter.mp hq).1)
      (mem_filter.mp hp).2 (mem_filter.mp hq).2

/-- **A height bound for a constant family from the finite places.** Let `x ∈ K` and let
`e : ℕ → ℝ` bound `log⁺ |x|_w` at every finite place `w` over every prime `ℓ`, where `|·|_w` is
the absolute value at `w` extending `|·|_ℓ`. If the sums of `e` over the finite sets of primes
are at most `c`, then the constant family `f x` has height at most `c`: take the multiplier
`H = 1` and `α = 0`, since `|ι(f x)| = |x|_w` at the place `w` of the prime of `ι`. -/
theorem heightLe_const_of_forall_posLog_le (f : K →+* ℂ) (x : K) {c : ℝ} (e : ℕ → ℝ)
    (he : ∀ w : FinitePlace K, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : 𝓞 K) ∈ w.maximalIdeal.asIdeal →
      log⁺ (w.relativeAbsValue ℚ x) ≤ e ℓ)
    (hS : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) → ∑ ℓ ∈ S, e ℓ ≤ c) :
    HeightLe (fun _ ↦ f x) c := by
  refine HeightLe.of_mul_le one_ne_zero (α := 0) (fun σ ↦ by simp) e (fun ι ↦ ?_)
    fun S hS' ↦ by simpa using hS S hS'
  rw [one_mul, norm_iso_apply_eq_relativeAbsValue]
  refine (le_exp_posLog (AbsoluteValue.nonneg _ _)).trans
    (Real.exp_le_exp.mpr (he _ _ ι.fact_prime.out ?_))
  rw [FinitePlace.maximalIdeal_mk]
  exact ι.natCast_prime_mem_padicPrime f

/-- The values `log⁺ |x|_w` at the finite places `w` over `ℓ` are bounded above by
`Σ_w log⁺ ‖x‖_w`. -/
private theorem bddAbove_range_posLog_relativeAbsValue (x : K) (ℓ : ℕ) :
    BddAbove (Set.range fun w : {w : FinitePlace K // (ℓ : 𝓞 K) ∈ w.maximalIdeal.asIdeal} ↦
      log⁺ (w.val.relativeAbsValue ℚ x)) := by
  refine ⟨∑ᶠ w : FinitePlace K, log⁺ (w x), ?_⟩
  rintro _ ⟨w, rfl⟩
  exact (posLog_relativeAbsValue_le w.val x).trans
    (single_le_finsum w.val (hasFiniteSupport_posLog x) fun _ ↦ Real.posLog_nonneg)

/-- For a finite set `S` of prime numbers, the sum over `ℓ ∈ S` of the largest `log⁺ |x|_w` over
the finite places `w | ℓ` is at most `Σ_w log⁺ ‖x‖_w`, summed over all finite places. -/
private theorem sum_iSup_le_finsum_posLog (x : K) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, ⨆ w : {w : FinitePlace K // (ℓ : 𝓞 K) ∈ w.maximalIdeal.asIdeal},
        log⁺ (w.val.relativeAbsValue ℚ x) ≤ ∑ᶠ w : FinitePlace K, log⁺ (w x) := by
  classical
  have hfin := hasFiniteSupport_posLog x
  set T := hfin.toFinset
  calc
    _ ≤ ∑ ℓ ∈ S, ∑ w ∈ T with (ℓ : 𝓞 K) ∈ w.maximalIdeal.asIdeal, log⁺ (w x) := by
      refine sum_le_sum fun ℓ _ ↦ Real.iSup_le (fun w ↦ ?_)
        (sum_nonneg fun _ _ ↦ Real.posLog_nonneg)
      refine (posLog_relativeAbsValue_le w.val x).trans ?_
      by_cases hw : w.val ∈ T
      · exact single_le_sum (f := fun w : FinitePlace K ↦ log⁺ (w x))
          (fun _ _ ↦ Real.posLog_nonneg) (mem_filter.mpr ⟨hw, w.property⟩)
      · have hw0 : log⁺ (w.val x) = 0 := by
          by_contra h0
          exact hw ((Set.Finite.mem_toFinset (s := Function.support _) hfin).mpr h0)
        rw [hw0]
        exact sum_nonneg fun _ _ ↦ Real.posLog_nonneg
    _ ≤ ∑ w ∈ T, log⁺ (w x) :=
      sum_sum_filter_le S hS T (fun w ↦ log⁺ (w x)) fun _ ↦ Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace K, log⁺ (w x) :=
      (finsum_eq_sum_of_support_toFinset_subset _ hfin subset_rfl).symm

/-- **The constant family of `x` has height at most `Σ_w log⁺ ‖x‖_w`**, summed over the finite
places `w` of `K`: the finite part of the logarithmic height of `x` relative to `K`. -/
theorem heightLe_const_finsum_posLog (f : K →+* ℂ) (x : K) :
    HeightLe (fun _ ↦ f x) (∑ᶠ w : FinitePlace K, log⁺ (w x)) := by
  refine heightLe_const_of_forall_posLog_le f x
    (fun ℓ ↦ ⨆ w : {w : FinitePlace K // (ℓ : 𝓞 K) ∈ w.maximalIdeal.asIdeal},
      log⁺ (w.val.relativeAbsValue ℚ x))
    (fun w ℓ _ hw ↦ le_ciSup_of_le (bddAbove_range_posLog_relativeAbsValue x ℓ) ⟨w, hw⟩ le_rfl)
    (sum_iSup_le_finsum_posLog x)

/-- **The constant family of `x` has height at most `Σ_ℓ max_{w | ℓ} log⁺ |x|_w`**, where `ℓ`
runs over the prime numbers, `w` over the finite places of `K` over `ℓ` and `|·|_w` is the
absolute value at `w` extending `|·|_ℓ`. Only finitely many terms are nonzero. -/
theorem heightLe_const_finsum_iSup (f : K →+* ℂ) (x : K) :
    HeightLe (fun _ ↦ f x) (∑ᶠ ℓ : Nat.Primes,
      ⨆ w : {w : FinitePlace K // ((ℓ : ℕ) : 𝓞 K) ∈ w.maximalIdeal.asIdeal},
        log⁺ (w.val.relativeAbsValue ℚ x)) := by
  set g : ℕ → ℝ := fun ℓ ↦ ⨆ w : {w : FinitePlace K // (ℓ : 𝓞 K) ∈ w.maximalIdeal.asIdeal},
    log⁺ (w.val.relativeAbsValue ℚ x)
  have hg (ℓ : ℕ) : 0 ≤ g ℓ := Real.iSup_nonneg fun _ ↦ Real.posLog_nonneg
  -- only the primes below the finitely many places with `‖x‖_w > 1` contribute
  have hsupp : (Function.support fun ℓ : Nat.Primes ↦ g ℓ).Finite := by
    refine (Set.Finite.biUnion (hasFiniteSupport_posLog x) fun w _ ↦
      Set.Subsingleton.finite (s := {p : Nat.Primes | ((p : ℕ) : 𝓞 K) ∈ w.maximalIdeal.asIdeal})
        fun p hp q hq ↦
          Subtype.ext (eq_of_natCast_mem_maximalIdeal p.property q.property hp hq)).subset ?_
    intro p hp
    by_contra hnot
    refine hp (le_antisymm (Real.iSup_le (fun w ↦ ?_) le_rfl) (hg p))
    refine ((posLog_relativeAbsValue_le w.val x).trans (le_of_eq ?_))
    by_contra hw
    exact hnot (Set.mem_biUnion (x := w.val) hw w.property)
  refine heightLe_const_of_forall_posLog_le f x g
    (fun w ℓ _ hw ↦ le_ciSup_of_le (bddAbove_range_posLog_relativeAbsValue x ℓ) ⟨w, hw⟩ le_rfl)
    fun S hS ↦ ?_
  let S' : Finset Nat.Primes := S.subtype Nat.Prime
  have hS' : ∑ ℓ ∈ S, g ℓ = ∑ ℓ ∈ S', g ℓ := (sum_subtype_of_mem g hS).symm
  rw [hS', finsum_eq_sum_of_support_subset (s := S' ∪ hsupp.toFinset) _
    fun p hp ↦ mem_coe.mpr (mem_union_right _ (hsupp.mem_toFinset.mpr hp))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun ℓ _ _ ↦ hg ℓ

/-- The sum of `log⁺ |η(x)|` over the complex embeddings `η` of `K` is the sum over the infinite
places `v` of `mult(v) log⁺ |x|_v`. -/
private theorem sum_posLog_norm_eq (x : K) :
    ∑ η : K →+* ℂ, log⁺ ‖η x‖ = ∑ v : InfinitePlace K, v.mult * log⁺ (v x) := by
  classical
  rw [← sum_fiberwise univ InfinitePlace.mk]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_congr rfl fun η hη ↦ by rw [← InfinitePlace.apply, (mem_filter.1 hη).2], sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

/-- **The constant family of `x` has height at most `h_K(x) - Σ_η log⁺ |η(x)|`**, where `h_K` is
the logarithmic height relative to `K` and `η` runs over the complex embeddings of `K`. This is
the finite part `Σ_w log⁺ ‖x‖_w` of `h_K(x)`. -/
theorem heightLe_const_logHeight₁_sub (f : K →+* ℂ) (x : K) :
    HeightLe (fun _ ↦ f x) (Height.logHeight₁ x - ∑ η : K →+* ℂ, log⁺ ‖η x‖) := by
  rw [sum_posLog_norm_eq, logHeight₁_eq, add_sub_cancel_left]
  exact heightLe_const_finsum_posLog f x

/-- **The constant family of `x` has height at most `[K : ℚ] h(x) - Σ_η log⁺ |η(x)|`**, where `h`
is the absolute logarithmic Weil height and `η` runs over the complex embeddings of `K`. -/
theorem heightLe_const_finrank_mul_absLogHeight₁_sub (f : K →+* ℂ) (x : K) :
    HeightLe (fun _ ↦ f x)
      (finrank ℚ K * absLogHeight₁ (f x) - ∑ η : K →+* ℂ, log⁺ ‖η x‖) := by
  have hn : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [absLogHeight₁_map, absLogHeight₁_eq_div, mul_div_cancel₀ _ hn]
  exact heightLe_const_logHeight₁_sub f x

/-! ### The Arakelov degree of a principal fractional ideal -/

/-- **A height bound bounds the normalised Arakelov degree.** If the constant family `f x` of a
nonzero `x ∈ K` has height at most `c`, then the normalised Arakelov degree
`deg^(x 𝓞 K) / [K : ℚ]` of the fractional ideal `x 𝓞 K`, with the metrics `|σ(·)|` at the complex
embeddings `σ`, is at most `c`. -/
theorem HeightLe.lineDegree_div_finrank_le (f : K →+* ℂ) {x : K} (hx : x ≠ 0) {c : ℝ}
    (h : HeightLe (fun _ ↦ f x) c) :
    (HermitianMetric.fractionalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) 0).lineDegree / finrank ℚ K ≤ c := by
  have hn : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [HermitianMetric.lineDegree_fractionalIdeal_spanSingleton hx, div_le_iff₀ hn]
  linarith [h.neg_finrank_mul_le_log_abs_norm f hx]

/-- **Rational constant families and the Arakelov degree.** For a nonzero rational number `q`,
the constant family `q` has height at most `c` exactly when the Arakelov degree
`deg^(q ℤ) = -log |q|` of the fractional ideal `q ℤ`, with the absolute value as metric, is at
most `c`. -/
theorem heightLe_ratCast_iff_lineDegree_le {q : ℚ} (hq : q ≠ 0) {c : ℝ} :
    HeightLe (fun _ ↦ (q : ℂ)) c ↔
      (HermitianMetric.fractionalIdeal (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hq) 0).lineDegree ≤ c := by
  rw [heightLe_ratCast_iff hq, HermitianMetric.lineDegree_fractionalIdeal_spanSingleton hq,
    Algebra.norm_self, MonoidHom.id_apply, neg_le]

end TauCeti.PrimePadicIso
