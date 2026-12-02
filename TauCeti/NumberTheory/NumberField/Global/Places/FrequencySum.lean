/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import TauCeti.NumberTheory.NumberField.FrequencySum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.NumberTheory.Height.NumberField
import TauCeti.RingTheory.DedekindDomain.DenIdeal

/-!
# Frequency bounds with a restricted set of finite places

For frequencies integral outside a finite set of places, the product formula pays for the
power of the inverse archimedean norm. The remaining sixth-power decay is summable against
the inverse cube of the denominator norm, uniformly in the finite set of places.

The weighted estimate is that of `New.Filling.sum_frequencies_le` in
[lsernau/grh-lean, `New/Spanning/MainTerm/GlobalSieve.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/MainTerm/GlobalSieve.lean
-/

public section

open scoped BigOperators

namespace NumberField

variable {E : Type*} [Field E] [NumberField E]

open Ideal in
/-- The denominator norm of a field element is the product of its finite absolute values
clipped below at `1`. -/
theorem absNorm_denIdeal_eq_finprod_max (y : E) :
    (absNorm (Algebra.denIdeal (R := 𝓞 E) E y) : ℝ) =
      ∏ᶠ v : FinitePlace E, max 1 (v y) := by
  obtain rfl | hy := eq_or_ne y 0
  · simp [Algebra.denIdeal_def, Submodule.colon_singleton_zero]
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
  have hI : span (Set.range f) = I := by rw [span_range_eq_iSup, iSup_bool_eq]; rfl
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
      have hdprod := FinitePlace.prod_eq_inv_abs_norm hdk
      rw [← Algebra.coe_norm_int, ← Int.cast_abs, ← Int.natCast_natAbs,
        ← Ideal.absNorm_span_singleton] at hdprod
      simp_rw [map_div₀]
      calc _ = (∏ᶠ v : FinitePlace E, max (v a) (v d) / v d) := by
            rw [finprod_div_distrib hnum (FinitePlace.hasFiniteMulSupport hdk), hdprod]
            simp [Ideal.absNorm_span_singleton]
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

/-- Remove the common power of the frequency norm from the sieve summand. -/
private theorem frequencyWeight_le [IsTotallyComplex E] {T : Finset (FinitePlace E)} {y : E}
    (k : ℕ) {c : InfinitePlace E → ℂ} {x : InfinitePlace E → ℝ} {B : ℝ}
    (hB : 1 ≤ B) (hx : ∀ v, ‖c v‖⁻¹ ≤ min (x v) B) (hyT : ∀ v ∉ T, v y ≤ 1) :
    (∏ v : InfinitePlace E, ((‖c v‖ * v y)⁻¹) ^ k * min 1 ((‖c v‖ * v y)⁻¹) ^ 6) *
        (∏ v ∈ T, (v y)⁻¹) ^ ((k : ℝ) / 2) ≤
      (∏ v : InfinitePlace E, x v ^ k * B ^ 6) *
        ∏ v : InfinitePlace E, (max 1 (v y))⁻¹ ^ 6 := by
  have hx₀ (v) : 0 ≤ x v := (by positivity : 0 ≤ ‖c v‖⁻¹).trans (le_min_iff.mp (hx v)).1
  obtain rfl | hy₀ := eq_or_ne y 0
  · have : Nonempty (InfinitePlace E) := inferInstance
    simp only [map_zero, mul_zero, inv_zero, min_eq_right zero_le_one, zero_pow (by decide : 6 ≠ 0),
      Finset.prod_const, Finset.card_univ, zero_pow Fintype.card_ne_zero, zero_mul,
      max_eq_left zero_le_one, inv_one, one_pow, mul_one]
    exact Finset.prod_nonneg fun v _ ↦ mul_nonneg (pow_nonneg (hx₀ v) _) (by positivity)
  · -- The archimedean product cancels the inverse place norms in the power `k`.
    have hv (v : InfinitePlace E) : 0 < v y := by
      rw [← v.norm_embedding_eq]
      exact norm_pos_iff.mpr (map_ne_zero v.embedding |>.mpr hy₀)
    have hprod := prod_inv_finitePlace_le_prod_infinitePlace hy₀ hyT
    simp only [IsTotallyComplex.mult_eq] at hprod
    rw [Finset.prod_pow] at hprod
    have hrpow := Real.rpow_le_rpow
      (Finset.prod_nonneg fun v _ ↦ inv_nonneg.mpr (apply_nonneg v y)) hprod
      (by positivity : 0 ≤ (k : ℝ) / 2)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.prod_nonneg fun v _ ↦ (hv v).le),
      show ((2 : ℕ) : ℝ) * (k / 2) = k by push_cast; ring, Real.rpow_natCast,
      ← Finset.prod_pow] at hrpow
    refine (mul_le_mul_of_nonneg_left hrpow (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [mul_right_comm, ← mul_pow, mul_inv, mul_assoc,
      inv_mul_cancel₀ (hv v).ne', mul_one]
    rw [mul_assoc, ← mul_pow]
    have hp := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg (c v))) (le_min_iff.mp (hx v)).1 k
    refine mul_le_mul hp (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      (pow_nonneg (hx₀ v) _)
    rcases le_total (v y) 1 with h | h
    · simpa [max_eq_left h] using (min_le_left (1 : ℝ) ((‖c v‖)⁻¹ * (v y)⁻¹)).trans hB
    · rw [max_eq_right h]
      exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right (le_min_iff.mp (hx v)).2 (by positivity))

/-- The nonzero frequencies integral outside `T`, with inverse local norm to power `k/2`
and archimedean decay `r^k min(1,r)^6` at `r = (‖cᵥ‖ |y|ᵥ)⁻¹`, have total weight bounded by
`∏ᵥ xᵥ^k (b B²)^3`. The finite denominator is the product of the finite absolute values clipped
below at `1`; integrality outside `T` makes this the absolute norm of the denominator ideal.
Including zero has no effect, since the totalized decay factor is zero there. The required
bound on `b ^ 3` holds in particular when `b ≥ 1000`. -/
theorem sum_frequencies_le [IsTotallyComplex E] (T : Finset (FinitePlace E)) (X : Finset E)
    (k : ℕ) {c : InfinitePlace E → ℂ} {x : InfinitePlace E → ℝ} {B b : ℝ}
    (hb : 64 * 38 * Real.exp 4 ≤ b ^ 3) (hB : 1 ≤ B)
    (hx : ∀ v, ‖c v‖⁻¹ ≤ min (x v) B) (hX : ∀ y ∈ X, ∀ v ∉ T, v y ≤ 1) :
    ∑ y ∈ X,
      (∏ v : InfinitePlace E, ((‖c v‖ * v y)⁻¹) ^ k * min 1 ((‖c v‖ * v y)⁻¹) ^ 6) *
        (∏ v ∈ T, (v y)⁻¹) ^ ((k : ℝ) / 2) * (∏ v ∈ T, max 1 (v y))⁻¹ ^ 3 ≤
      ∏ v : InfinitePlace E, x v ^ k * (b * B ^ 2) ^ 3 := by
  have hx₀ (v) : 0 ≤ x v := (by positivity : 0 ≤ ‖c v‖⁻¹).trans (le_min_iff.mp (hx v)).1
  calc
    _ ≤ ∑ y ∈ X, (∏ v : InfinitePlace E, x v ^ k * B ^ 6) *
          ((∏ v : InfinitePlace E, (max 1 (v y))⁻¹ ^ 6) *
            (Ideal.absNorm (Algebra.denIdeal (R := 𝓞 E) E y) : ℝ)⁻¹ ^ 3) := by
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [← mul_assoc, absNorm_denIdeal_eq_finprod_max,
        finprod_eq_finsetProd_of_mulSupport_subset _ (fun v hv ↦ by
          by_contra hn
          exact hv (max_eq_left (hX y hy v hn)))]
      exact mul_le_mul_of_nonneg_right (frequencyWeight_le k hB hx (hX y hy)) (by positivity)
    _ ≤ (∏ v : InfinitePlace E, x v ^ k * B ^ 6) *
          (64 * 38 * Real.exp 4) ^ Fintype.card (InfinitePlace E) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_prod_inv_max_one_pow_six_mul_inv_absNorm_denIdeal_pow_three_le X)
        (Finset.prod_nonneg fun v _ ↦ mul_nonneg (pow_nonneg (hx₀ v) _) (by positivity))
    _ ≤ _ := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀
      · intro v _
        exact mul_nonneg (mul_nonneg (pow_nonneg (hx₀ v) _) (by positivity)) (by positivity)
      · intro v _
        rw [mul_assoc, mul_pow, ← pow_mul, mul_comm (b ^ 3)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
          (pow_nonneg (hx₀ v) _)

end NumberField
