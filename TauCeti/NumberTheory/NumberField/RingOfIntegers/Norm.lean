/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd
import TauCeti.RingTheory.Norm.Divisibility

/-!
# Norms of algebraic integers

The norm `N(α) = Algebra.norm ℚ α` of a nonzero algebraic integer `α` is a nonzero integer, so
`1 ≤ |N(α)|`. The norm of a rational integer `m` is `m ^ [K : ℚ]`, so divisibility between
rational integers is the same in `𝓞 K` as in `ℤ`; in particular `𝓞 K / n 𝓞 K` has
characteristic `n` (see `TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast`).

Divisibility of `a ∈ 𝓞 K` by `(m : 𝓞 K) ^ e` gives `m ^ (finrank ℚ K * e) ∣ Algebra.norm ℤ a`,
the number-field case of `Algebra.pow_finrank_mul_dvd_norm_of_algebraMap_pow_dvd`. The absolute
value of the norm is the product of the absolute values of the complex conjugates, so bounds
`‖σ a‖ ≤ C σ` give `|N(a)| ≤ ∏ σ, C σ` (and strictly when one bound is strict and `C` is positive).
Finitely many prime powers `p ^ e p` dividing the nonzero integer `N(a)` give
`∑ p ∈ P, e p * log p ≤ log |N(a)|` (`Int.sum_mul_log_le_log_abs`), so a nonzero algebraic integer
with bounded conjugates bounds such a sum of prime logarithms.

## Main results

* `NumberField.prod_norm_embedding_eq_abs_norm`: `∏ σ, ‖σ x‖ = |N(x)|` for `x : K`.
* `NumberField.abs_norm_le_prod`, `NumberField.abs_norm_le_pow`, `NumberField.abs_norm_lt_prod`,
  `NumberField.abs_norm_lt_pow` and their `RingOfIntegers` versions: non-strict and strict bounds
  on the absolute norm from bounds on the complex conjugates.
* `NumberField.RingOfIntegers.one_le_abs_norm`: `1 ≤ |N(α)|` for every nonzero `α : 𝓞 K`.
* `NumberField.RingOfIntegers.natCard_quotient_span_natCast`:
  `Nat.card (𝓞 K / n 𝓞 K) = n ^ [K : ℚ]`, so `𝓞 K / n 𝓞 K` has `n ^ [K : ℚ]` elements for `n ≠ 0`.
* `NumberField.RingOfIntegers.pow_finrank_mul_dvd_norm`: `m ^ (finrank ℚ K * e) ∣ norm ℤ a`
  whenever `(m : 𝓞 K) ^ e ∣ a`.
* `NumberField.RingOfIntegers.absNorm_le_prod_of_mem`,
  `NumberField.RingOfIntegers.absNorm_le_pow_of_mem`: an integral ideal containing a nonzero
  element with bounded complex conjugates has absolute norm bounded by the product (or power) of
  those bounds.
* `NumberField.RingOfIntegers.exists_finite_forall_associated_of_natAbs_norm_le`: up to units, there
  are finitely many nonzero integers of norm at most `C`.
* `NumberField.RingOfIntegers.sum_mul_log_le_finrank_mul_log`: for nonzero `δ ∈ 𝓞 K` with
  conjugates bounded by `C` and `∏ p ∈ P, p ^ e p ∣ norm δ`, `∑ p ∈ P, e p * log p ≤ n * log C`.

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 2, p. 31 and Corollary 2.20.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, §10.2.
-/

public section

open Module
open scoped NumberField

namespace NumberField

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute values of the complex conjugates of `x ∈ K` have product `|N(x)|`. -/
theorem prod_norm_embedding_eq_abs_norm (x : K) :
    ∏ σ : K →+* ℂ, ‖σ x‖ = |(Algebra.norm ℚ x : ℝ)| := by
  -- Reindex the product by `ℚ`-algebra embeddings, which act on `x` as the ring embeddings do.
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ (fun τ ↦ ‖τ x‖)
    fun σ ↦ by simp [RingHom.equivRatAlgHom_apply]]
  -- The conjugates `τ x` multiply to the field norm, and the complex norm is multiplicative.
  simp [← norm_prod, ← Algebra.norm_eq_prod_embeddings]

/-- If every complex embedding `σ : K →+* ℂ` satisfies `‖σ x‖ ≤ C σ`, then the field norm of `x` has
absolute value at most `∏ σ, C σ`. -/
theorem abs_norm_le_prod (x : K) {C : (K →+* ℂ) → ℝ} (hC : ∀ σ, ‖σ x‖ ≤ C σ) :
    |(Algebra.norm ℚ x : ℝ)| ≤ ∏ σ, C σ := by
  rw [← prod_norm_embedding_eq_abs_norm]
  gcongr with σ
  exact hC σ

/-- If every complex embedding `σ : K →+* ℂ` satisfies `0 < C σ` and `‖σ x‖ ≤ C σ`, with strict
inequality at some embedding, then the field norm of `x` has absolute value strictly less than
`∏ σ, C σ`. -/
theorem abs_norm_lt_prod (x : K) {C : (K →+* ℂ) → ℝ} (hCpos : ∀ σ, 0 < C σ)
    (hC : ∀ σ, ‖σ x‖ ≤ C σ) (hstrict : ∃ σ, ‖σ x‖ < C σ) :
    |(Algebra.norm ℚ x : ℝ)| < ∏ σ, C σ := by
  rw [← prod_norm_embedding_eq_abs_norm]
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using Finset.prod_pos fun τ _ ↦ hCpos τ
  · have hpos (σ : K →+* ℂ) : 0 < ‖σ x‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
    obtain ⟨σ, hσ⟩ := hstrict
    exact Finset.prod_lt_prod₀ (fun τ _ ↦ hpos τ) (fun τ _ ↦ hC τ) ⟨σ, Finset.mem_univ σ, hσ⟩

/-- If every complex conjugate of `x ∈ K` has absolute value at most `C`, with strict inequality
for at least one embedding, then the field norm of `x` has absolute value strictly less than
`C ^ [K : ℚ]`. -/
theorem abs_norm_lt_pow (x : K) {C : ℝ} (hC : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ C)
    (hstrict : ∃ σ : K →+* ℂ, ‖σ x‖ < C) :
    |(Algebra.norm ℚ x : ℝ)| < C ^ finrank ℚ K := by
  obtain ⟨σ, hσ⟩ := hstrict
  simpa [Embeddings.card] using
    abs_norm_lt_prod x (fun _ ↦ (norm_nonneg (σ x)).trans_lt hσ) hC ⟨σ, hσ⟩

end NumberField

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- If every complex conjugate of `x ∈ K` has absolute value at most `C`, then the field norm of
`x` has absolute value at most `C ^ finrank ℚ K`. When `K` is infinite-dimensional over `ℚ`, both
sides equal `1`. -/
theorem abs_norm_le_pow (x : K) {C : ℝ} (hC : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ C) :
    |(Algebra.norm ℚ x : ℝ)| ≤ C ^ finrank ℚ K := by
  by_cases hfin : FiniteDimensional ℚ K
  · let : NumberField K := ⟨⟩
    simpa [Embeddings.card] using abs_norm_le_prod x hC
  · rw [Algebra.norm_eq_one_of_not_module_finite hfin, Module.finrank_of_infinite_dimensional hfin]
    simp

end CharZero

namespace RingOfIntegers

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- The absolute value of the rational norm of a nonzero algebraic integer is at least one. When
`K` is infinite-dimensional over `ℚ`, the norm is `1` by convention. -/
theorem one_le_abs_norm {α : 𝓞 K} (hα : α ≠ 0) :
    1 ≤ |Algebra.norm ℚ (α : K)| := by
  by_cases hfin : FiniteDimensional ℚ K
  · let : NumberField K := ⟨⟩
    rw [← Algebra.coe_norm_int, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hα)
  · rw [Algebra.norm_eq_one_of_not_module_finite hfin, abs_one]

/-- If `(m : 𝓞 K) ^ e` divides `a` for an integer `m`, then `m ^ (finrank ℚ K * e)` divides the
integral norm of `a`. When `K` is infinite-dimensional over `ℚ`, `finrank ℚ K = 0` and the bound
reduces to `1 ∣ Algebra.norm ℤ a`. -/
theorem pow_finrank_mul_dvd_norm {m : ℤ} {e : ℕ} {a : 𝓞 K} (h : (m : 𝓞 K) ^ e ∣ a) :
    m ^ (finrank ℚ K * e) ∣ Algebra.norm ℤ a := by
  by_cases hfin : FiniteDimensional ℚ K
  · let : NumberField K := ⟨⟩
    rw [← RingOfIntegers.rank]
    exact Algebra.pow_finrank_mul_dvd_norm_of_algebraMap_pow_dvd (by simpa using h)
  · simp [Module.finrank_of_infinite_dimensional hfin]

end CharZero

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- `Nat.card (𝓞 K ⧸ m 𝓞 K) = m ^ [K : ℚ]`: for `m ≠ 0` the quotient of `𝓞 K` by the natural
number `m` has `m ^ [K : ℚ]` elements; for `m = 0` the quotient is infinite and both sides are
`0`. This is `Ideal.absNorm_span_natCast` with the rank of `𝓞 K` over `ℤ` written as
`[K : ℚ]`. -/
theorem natCard_quotient_span_natCast (m : ℕ) :
    Nat.card (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) = m ^ finrank ℚ K := by
  rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_natCast, RingOfIntegers.rank]

/-- If every complex embedding `σ : K →+* ℂ` satisfies `‖σ a‖ ≤ C σ`, then the integral norm of `a`
has absolute value at most `∏ σ, C σ`. -/
theorem abs_norm_le_prod (a : 𝓞 K) {C : (K →+* ℂ) → ℝ} (hC : ∀ σ, ‖σ a‖ ≤ C σ) :
    |(Algebra.norm ℤ a : ℝ)| ≤ ∏ σ, C σ := by
  rw [← Rat.cast_intCast, Algebra.coe_norm_int]
  exact NumberField.abs_norm_le_prod (a : K) hC

/-- If every complex conjugate of `a ∈ 𝓞 K` has absolute value at most `C`, then the integral norm
of `a` has absolute value at most `C ^ finrank ℚ K`. -/
theorem abs_norm_le_pow (a : 𝓞 K) {C : ℝ} (hC : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ C) :
    |(Algebra.norm ℤ a : ℝ)| ≤ C ^ finrank ℚ K := by
  simpa [Embeddings.card] using abs_norm_le_prod a hC

/-- If every complex embedding `σ : K →+* ℂ` satisfies `0 < C σ` and `‖σ a‖ ≤ C σ`, with strict
inequality at some embedding, then the integral norm of `a` has absolute value strictly less than
`∏ σ, C σ`. -/
theorem abs_norm_lt_prod (a : 𝓞 K) {C : (K →+* ℂ) → ℝ} (hCpos : ∀ σ, 0 < C σ)
    (hC : ∀ σ, ‖σ a‖ ≤ C σ) (hstrict : ∃ σ, ‖σ a‖ < C σ) :
    |(Algebra.norm ℤ a : ℝ)| < ∏ σ, C σ := by
  rw [← Rat.cast_intCast, Algebra.coe_norm_int]
  exact NumberField.abs_norm_lt_prod (a : K) hCpos hC hstrict

/-- If every complex conjugate of `a ∈ 𝓞 K` has absolute value at most `C`, with strict inequality
for at least one embedding, then its integral norm has absolute value strictly less than
`C ^ [K : ℚ]`. -/
theorem abs_norm_lt_pow (a : 𝓞 K) {C : ℝ} (hC : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ C)
    (hstrict : ∃ σ : K →+* ℂ, ‖σ a‖ < C) :
    |(Algebra.norm ℤ a : ℝ)| < C ^ finrank ℚ K := by
  rw [← Rat.cast_intCast, Algebra.coe_norm_int]
  exact NumberField.abs_norm_lt_pow (a : K) hC hstrict

/-- If an integral ideal `I` of a number field `K` contains a nonzero element `t` whose complex
conjugates satisfy `‖φ t‖ ≤ C φ`, then `N(I) ≤ ∏ φ, C φ`, since `N(I)` divides `|N_{K/ℚ}(t)|`. -/
theorem absNorm_le_prod_of_mem {I : Ideal (𝓞 K)} {t : 𝓞 K} (ht : t ∈ I)
    (h0 : t ≠ 0) {C : (K →+* ℂ) → ℝ} (hC : ∀ φ : K →+* ℂ, ‖φ t‖ ≤ C φ) :
    (Ideal.absNorm I : ℝ) ≤ ∏ φ, C φ := by
  have hdvd := Int.natCast_dvd.mp (Ideal.absNorm_dvd_norm_of_mem ht)
  have hpos : 0 < (Algebra.norm ℤ t).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr h0)
  calc (Ideal.absNorm I : ℝ) ≤ ((Algebra.norm ℤ t).natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hpos hdvd
    _ = |(Algebra.norm ℤ t : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ ∏ φ, C φ := abs_norm_le_prod t hC

/-- If an integral ideal `I` of a number field `K` contains a nonzero element `t` all of whose
complex conjugates have absolute value at most `C`, then `N(I) ≤ C ^ [K:ℚ]`, since `N(I)`
divides `|N_{K/ℚ}(t)|`. -/
theorem absNorm_le_pow_of_mem {I : Ideal (𝓞 K)} {t : 𝓞 K} (ht : t ∈ I)
    (h0 : t ≠ 0) {C : ℝ} (hC : ∀ φ : K →+* ℂ, ‖φ t‖ ≤ C) :
    (Ideal.absNorm I : ℝ) ≤ C ^ finrank ℚ K := by
  simpa [Embeddings.card] using absNorm_le_prod_of_mem ht h0 hC

variable (K) in
/-- Finitely many nonzero integers of `K` represent, up to units, all the nonzero integers of norm
at most `C` in absolute value. -/
theorem exists_finite_forall_associated_of_natAbs_norm_le (C : ℕ) :
    ∃ T : Set (𝓞 K), T.Finite ∧ (∀ m ∈ T, m ≠ 0) ∧
      ∀ m : 𝓞 K, m ≠ 0 → (Algebra.norm ℤ m).natAbs ≤ C → ∃ n ∈ T, Associated m n := by
  let U : Set (𝓞 K) := {m | m ≠ 0 ∧ (Algebra.norm ℤ m).natAbs ≤ C}
  obtain ⟨T, hTU, hT⟩ := U.exists_subset_bijOn fun m ↦ Ideal.span {m}
  refine ⟨T, hT.finite_iff_finite.2 ((Ring.HasFiniteQuotients.finite_absNorm_le C).subset ?_),
    fun m hm ↦ (hTU hm).1, fun m hm0 hm ↦ ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    simpa [Ideal.absNorm_span_singleton] using hm.2
  · obtain ⟨n, hn, hnm⟩ := hT.surjOn ⟨m, ⟨hm0, hm⟩, rfl⟩
    exact ⟨n, hn, Ideal.span_singleton_eq_span_singleton.1 hnm.symm⟩

/-- If a nonzero `δ ∈ 𝓞 K` has every complex conjugate of absolute value at most `C` and
`∏ p ∈ P, p ^ e p` divides its integral norm, then `∑ p ∈ P, e p * log p ≤ finrank ℚ K * log C`. -/
theorem sum_mul_log_le_finrank_mul_log {δ : 𝓞 K} (hδ : δ ≠ 0) {C : ℝ}
    (hC : ∀ σ : K →+* ℂ, ‖σ δ‖ ≤ C) {P : Finset ℕ} (e : ℕ → ℕ)
    (h : ∏ p ∈ P, (p : ℤ) ^ e p ∣ Algebra.norm ℤ δ) :
    ∑ p ∈ P, (e p : ℝ) * Real.log p ≤ finrank ℚ K * Real.log C := by
  have hz : Algebra.norm ℤ δ ≠ 0 := Algebra.norm_ne_zero_iff.2 hδ
  calc ∑ p ∈ P, (e p : ℝ) * Real.log p ≤ Real.log |(Algebra.norm ℤ δ : ℝ)| :=
        Int.sum_mul_log_le_log_abs e hz h
    _ ≤ Real.log (C ^ finrank ℚ K) :=
        Real.log_le_log (abs_pos.2 (by exact_mod_cast hz)) (abs_norm_le_pow δ hC)
    _ = finrank ℚ K * Real.log C := Real.log_pow _ _

end NumberField

end RingOfIntegers

end NumberField
