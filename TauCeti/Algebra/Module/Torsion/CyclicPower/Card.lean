/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Counting torsion in finite sums of cyclic modules `R ⧸ (f ^ e)`

Let `f` be a nonzerodivisor of a commutative ring `R` and `Q` the cardinality of `R ⧸ (f)`. The
module `R ⧸ (f ^ a)` has `Q ^ a` elements (`Ideal.natCard_quotient_span_singleton_pow`), and the
multiples of `f ^ (a - k)` are exactly its elements killed by `f ^ k`, for `k ≤ a`. This file
deduces that `Q ^ min k a` elements of `R ⧸ (f ^ a)` are killed by `f ^ k`, and that
`Q ^ ∑ i, min k (e i)` elements of `∏ i, R ⧸ (f ^ e i)` are. If all the exponents `e i` are at
least `m + k`, then these elements are multiples of `f ^ m`.

## Main results

* `Submodule.natCard_torsionBy_quotient_span_singleton_pow`: the count in `R ⧸ (f ^ a)`.
* `Submodule.natCard_torsionBy_pi_quotient_span_singleton_pow`: the count in
  `∏ i, R ⧸ (f ^ e i)`.
* `Submodule.exists_pow_smul_eq_of_mem_torsionBy_pi_quotient_span_singleton_pow`: the elements of
  `∏ i, R ⧸ (f ^ e i)` killed by `f ^ k` are multiples of `f ^ m` when `m + k ≤ e i` for all `i`.
-/

public section

namespace Submodule

variable {R : Type*} [CommRing R] {f : R}

/-- For a nonzerodivisor `f`, the elements of `R ⧸ (f ^ a)` killed by `f ^ k` number
`Q ^ min k a`, with `Q` the cardinality of `R ⧸ (f)`. -/
theorem natCard_torsionBy_quotient_span_singleton_pow (hf : f ∈ nonZeroDivisors R) (k a : ℕ) :
    Nat.card (torsionBy R (R ⧸ Ideal.span {f ^ a}) (f ^ k)) =
      Nat.card (R ⧸ Ideal.span {f}) ^ min k a := by
  -- The torsion submodule is the image of multiplication by `f ^ (a - k)`, with kernel
  -- `(f ^ min k a)`.
  let φ : R →ₗ[R] R ⧸ Ideal.span {f ^ a} :=
    LinearMap.toSpanSingleton R _ (Ideal.Quotient.mk _ (f ^ (a - k)))
  have hφ (x : R) : φ x = Ideal.Quotient.mk _ (x * f ^ (a - k)) := by
    simp [φ, Algebra.smul_def]
  have ha : f ^ a = f ^ min k a * f ^ (a - k) := by rw [← pow_add]; congr 1; omega
  have hker : LinearMap.ker φ = Ideal.span {f ^ min k a} := by
    ext x
    rw [LinearMap.mem_ker, hφ, Ideal.Quotient.eq_zero_iff_dvd, Ideal.mem_span_singleton, ha,
      dvd_cancel_right_mem_nonZeroDivisors (pow_mem hf _)]
  have hrange : LinearMap.range φ = torsionBy R (R ⧸ Ideal.span {f ^ a}) (f ^ k) := by
    ext y
    have hdvd : y ∈ LinearMap.range φ ↔
        Ideal.Quotient.mk (Ideal.span {f ^ a}) (f ^ (a - k)) ∣ y := by
      rw [LinearMap.mem_range, dvd_def, Ideal.Quotient.mk_surjective.exists]
      simp only [hφ, map_mul, mul_comm, eq_comm]
    rw [hdvd, ← Ideal.Quotient.mk_mul_eq_zero_iff_dvd (by rw [← ha]) (pow_mem hf _),
      mem_torsionBy_iff, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rcases le_total k a with h | h
    · rw [min_eq_left h]
    · -- Both sides hold, as `f ^ a` kills `R ⧸ (f ^ a)`.
      rw [min_eq_right h, ← Nat.sub_add_cancel h, pow_add, map_mul]
      simp
  rw [← hrange, ← Nat.card_congr φ.quotKerEquivRange.toEquiv, hker,
    Ideal.natCard_quotient_span_singleton_pow hf]

/-- For a nonzerodivisor `f`, the elements of `∏ i, R ⧸ (f ^ e i)` killed by `f ^ k` number
`Q ^ ∑ i, min k (e i)`, with `Q` the cardinality of `R ⧸ (f)`. -/
theorem natCard_torsionBy_pi_quotient_span_singleton_pow {ι : Type*} [Fintype ι]
    (hf : f ∈ nonZeroDivisors R) (e : ι → ℕ) (k : ℕ) :
    Nat.card (torsionBy R (∀ i, R ⧸ Ideal.span {f ^ e i}) (f ^ k)) =
      Nat.card (R ⧸ Ideal.span {f}) ^ ∑ i, min k (e i) := by
  rw [torsionBy_pi, ← Finset.prod_pow_eq_pow_sum]
  simp only [← natCard_torsionBy_quotient_span_singleton_pow hf, ← Nat.card_pi]
  exact Nat.card_congr (Equiv.Set.univPi _)

/-- If all the exponents `e i` are at least `m + k`, then every element of `∏ i, R ⧸ (f ^ e i)`
killed by `f ^ k`, for a nonzerodivisor `f`, is a multiple of `f ^ m`. The index type may be
infinite. -/
theorem exists_pow_smul_eq_of_mem_torsionBy_pi_quotient_span_singleton_pow {ι : Type*}
    (hf : f ∈ nonZeroDivisors R) {m k : ℕ} {e : ι → ℕ} (he : ∀ i, m + k ≤ e i)
    {b : ∀ i, R ⧸ Ideal.span {f ^ e i}}
    (hb : b ∈ torsionBy R (∀ i, R ⧸ Ideal.span {f ^ e i}) (f ^ k)) :
    ∃ c : ∀ i, R ⧸ Ideal.span {f ^ e i}, f ^ m • c = b := by
  have h (i : ι) : ∃ c, f ^ m • c = b i := by
    have hbi : f ^ k • b i = 0 := congrFun ((mem_torsionBy_iff _ _).1 hb) i
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (he i)
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.mk_mul_eq_zero_iff_dvd (b := f ^ m * f ^ l)
        (by rw [hl, pow_add, pow_add, mul_left_comm, mul_assoc]) (pow_mem hf k)] at hbi
    obtain ⟨c, hc⟩ := hbi
    exact ⟨Ideal.Quotient.mk _ (f ^ l) * c, by
      rw [hc, map_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_assoc]⟩
  choose c hc using h
  exact ⟨c, funext hc⟩

end Submodule
