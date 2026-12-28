/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.Polynomial.Squarefree.Decomposition

import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Yun's algorithm for squarefree decomposition

For a nonzero polynomial, Yun's algorithm extracts the product of the monic irreducible
factors of each multiplicity using only derivatives, gcds and exact divisions.
At each positive step `i`, subtracting the derivative of
`yunV f i` from `yunW f i` lowers each remaining multiplicity weight by one. The terms of
weight zero drop out, leaving precisely `squarefreeFactor f i` as the monic common factor.

The invariants and correctness hold in characteristic zero or when the characteristic exceeds
the degree. More generally, it suffices that the irreducible factors are separable and that
their multiplicities are below the characteristic in positive characteristic. The invariants
also hold for the zero polynomial, for which all three sequences vanish identically.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., §14.6,
  Algorithm 14.21, Lemma 14.22, Theorem 14.23 and Exercise 14.30(i).
* For the monic case see also B. Braams, `lean-POLY`, `POLY/Squarefree/Decomposition.lean`.
-/

public section

noncomputable section

open UniqueFactorizationMonoid
open Finset (Icc)

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

private def yunPair (f : F[X]) : ℕ → F[X] × F[X]
  | 0 => (0, 0)
  | 1 => (f / gcd f (derivative f), derivative f / gcd f (derivative f))
  | i + 2 =>
    let (v, w) := yunPair f (i + 1)
    let u := w - derivative v
    let h := gcd v u
    (v / h, u / h)

/-- The first polynomial in Yun's algorithm, initially `f / gcd f f'`, with value zero
at index zero. Each step divides out the gcd `yunFactor f i`. -/
def yunV (f : F[X]) (i : ℕ) : F[X] := (yunPair f i).1

/-- The second polynomial in Yun's algorithm, initially `f' / gcd f f'`, with value zero
at index zero. Each step subtracts the derivative of the first polynomial before division. -/
def yunW (f : F[X]) (i : ℕ) : F[X] := (yunPair f i).2

/-- The monic gcd extracted at step `i` of Yun's algorithm, or zero if both inputs vanish. -/
def yunFactor (f : F[X]) (i : ℕ) : F[X] :=
  gcd (yunV f i) (yunW f i - derivative (yunV f i))

/-- The two inputs to the gcd at step `i`. -/
theorem yunFactor_def (f : F[X]) (i : ℕ) :
    yunFactor f i = gcd (yunV f i) (yunW f i - derivative (yunV f i)) := (rfl)

/-- The first sequence starts with a zero at the unused index. -/
@[simp]
theorem yunV_zero_right (f : F[X]) : yunV f 0 = 0 := by simp [yunV, yunPair]

/-- The second sequence starts with a zero at the unused index. -/
@[simp]
theorem yunW_zero_right (f : F[X]) : yunW f 0 = 0 := by simp [yunW, yunPair]

/-- The factor at the unused index is zero. -/
@[simp]
theorem yunFactor_zero_right (f : F[X]) : yunFactor f 0 = 0 := by simp [yunFactor_def]

/-- The initial quotient of the input by the gcd with its derivative. -/
@[simp]
theorem yunV_one (f : F[X]) : yunV f 1 = f / gcd f (derivative f) := by simp [yunV, yunPair]

/-- The initial quotient of the derivative by its gcd with the input. -/
@[simp]
theorem yunW_one (f : F[X]) : yunW f 1 = derivative f / gcd f (derivative f) := by
  simp [yunW, yunPair]

/-- The next first polynomial is the quotient by the extracted gcd. -/
theorem yunV_add_two (f : F[X]) (i : ℕ) :
    yunV f (i + 2) = yunV f (i + 1) / yunFactor f (i + 1) := by
  simp [yunV, yunW, yunFactor, yunPair]

/-- The next second polynomial is the corrected derivative quotient. -/
theorem yunW_add_two (f : F[X]) (i : ℕ) :
    yunW f (i + 2) = (yunW f (i + 1) - derivative (yunV f (i + 1))) / yunFactor f (i + 1) := by
  simp [yunV, yunW, yunFactor, yunPair]

private theorem yun_zero (i : ℕ) :
    yunV (0 : F[X]) i = 0 ∧ yunW (0 : F[X]) i = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    cases i with
    | zero => simp
    | succ i => simp [yunV_add_two, yunW_add_two, ih]

/-- For zero input the first polynomial stays zero. -/
@[simp]
theorem yunV_zero_left (i : ℕ) : yunV (0 : F[X]) i = 0 := (yun_zero i).1

/-- For zero input the second polynomial stays zero. -/
@[simp]
theorem yunW_zero_left (i : ℕ) : yunW (0 : F[X]) i = 0 := (yun_zero i).2

/-- For zero input every extracted gcd is zero. -/
@[simp]
theorem yunFactor_zero_left (i : ℕ) : yunFactor (0 : F[X]) i = 0 := by simp [yunFactor_def]

variable {f : F[X]}

-- At the start of step i + 1 the weights are j - i. The same sum with the weights
-- decreased by one describes the second input to the gcd.
private def yunSum (f : F[X]) (s : Finset ℕ) (i : ℕ) : F[X] :=
  ∑ j ∈ s, ((j - i : ℕ) : F[X]) * derivative (squarefreeFactor f j) *
    ∏ k ∈ s.erase j, squarefreeFactor f k

private theorem yunSum_sub_derivative (f : F[X]) (i : ℕ) :
    yunSum f (Icc (i + 1) f.natDegree) i -
        derivative (∏ j ∈ Icc (i + 1) f.natDegree, squarefreeFactor f j) =
      yunSum f (Icc (i + 1) f.natDegree) (i + 1) := by
  rw [derivative_prod_finset, yunSum, yunSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := (Finset.mem_Icc.mp hj).1
  rw [← Nat.sub_sub, Nat.cast_sub (by omega : 1 ≤ j - i), Nat.cast_one]
  ring

private theorem yunSum_eq_mul (f : F[X]) (i : ℕ) :
    yunSum f (Icc i f.natDegree) i =
      squarefreeFactor f i * yunSum f (Icc (i + 1) f.natDegree) i := by
  by_cases hi : i ≤ f.natDegree
  · have h : i ∉ Icc (i + 1) f.natDegree := by simp
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hi]
    simp only [yunSum, Finset.sum_insert h, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_Icc.mp hj).1
    rw [Finset.erase_insert_of_ne hij.ne,
      Finset.prod_insert (fun hm ↦ h (Finset.mem_of_mem_erase hm)), mul_left_comm]
  · simp [yunSum, Finset.Icc_eq_empty_of_lt (by omega : f.natDegree < i),
      Finset.Icc_eq_empty_of_lt (by omega : f.natDegree < i + 1)]

private theorem yun_isCoprime
    (h : ∀ p ∈ normalizedFactors f, p.Separable ∧
      (ringChar F = 0 ∨ (normalizedFactors f).count p < ringChar F)) (i : ℕ) :
    IsCoprime (∏ j ∈ Icc (i + 1) f.natDegree, squarefreeFactor f j)
      (yunSum f (Icc (i + 1) f.natDegree) i) := by
  refine IsCoprime.prod_left fun j hj ↦ ?_
  -- Modulo gⱼ only the j-th summand survives.
  let s := Icc (i + 1) f.natDegree
  let t := fun k ↦ ((k - i : ℕ) : F[X]) * derivative (squarefreeFactor f k) *
    ∏ l ∈ s.erase k, squarefreeFactor f l
  have hd : squarefreeFactor f j ∣ ∑ k ∈ s.erase j, t k := by
    refine Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_right ?_ _
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
      ⟨(Finset.ne_of_mem_erase hk).symm, hj⟩)
  obtain ⟨q, hq⟩ := hd
  rw [yunSum, ← Finset.add_sum_erase s t hj, hq]
  apply IsCoprime.add_mul_left_right
  refine IsCoprime.mul_right ?_ (IsCoprime.prod_right fun k hk ↦
    isCoprime_squarefreeFactor f (Finset.ne_of_mem_erase hk).symm)
  -- Check the weight and the derivative against each prime in gⱼ.
  have hsep : (squarefreeFactor f j).Separable := by
    rw [squarefreeFactor_def]
    refine separable_prod' (fun p hp q hq hpq ↦ ?_) fun p hp ↦
      (h p (mem_primeFactors.mp (Finset.mem_filter.mp hp).1)).1
    exact (pairwise_primeFactors_isRelPrime (Finset.mem_filter.mp hp).1
      (Finset.mem_filter.mp hq).1 hpq).isCoprime
  refine IsCoprime.mul_right ?_ ((separable_def _).mp hsep)
  rw [squarefreeFactor_def]
  refine IsCoprime.prod_left fun p hp ↦ ?_
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
  have hc := (h p (mem_primeFactors.mp hp)).2
  have hji := (Finset.mem_Icc.mp hj).1
  have hn : ((j - i : ℕ) : F) ≠ 0 := by
    rw [Ne, ringChar.spec]
    rcases hc with hc | hc
    · rw [hc, zero_dvd_iff]
      omega
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [← C_eq_natCast]
  exact (isCoprime_zero_left.mpr (isUnit_C.mpr (IsUnit.mk0 _ hn))).of_isCoprime_of_dvd_left
    (dvd_zero _)

-- Both the initial division and every subsequent step remove a monic factor d.
-- The residual pair is coprime even with the leading coefficient left on both sides.
private theorem yun_gcd (hf : f ≠ 0)
    (h : ∀ p ∈ normalizedFactors f, p.Separable ∧
      (ringChar F = 0 ∨ (normalizedFactors f).count p < ringChar F))
    (i : ℕ) {d : F[X]} (hd : d.Monic) :
    gcd (d * (C f.leadingCoeff * ∏ j ∈ Icc (i + 1) f.natDegree, squarefreeFactor f j))
      (d * (C f.leadingCoeff * yunSum f (Icc (i + 1) f.natDegree) i)) = d := by
  have hu := isUnit_C.mpr (IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr hf))
  have hc := (isCoprime_mul_unit_left hu _ _).mpr (yun_isCoprime h i)
  have hg := normalize_eq_one.mpr (gcd_isUnit_iff_isRelPrime.mpr hc.isRelPrime)
  rw [normalize_gcd] at hg
  rw [gcd_mul_left, hd.normalize_eq_self, hg, mul_one]

private theorem yun_initial (f : F[X]) :
    ∃ d : F[X], d.Monic ∧
      f = d * (C f.leadingCoeff * ∏ j ∈ Icc 1 f.natDegree, squarefreeFactor f j) ∧
      derivative f = d * (C f.leadingCoeff * yunSum f (Icc 1 f.natDegree) 0) := by
  let s := Icc 1 f.natDegree
  let g := squarefreeFactor f
  let b := fun j ↦ g j ^ (j - 1)
  have hp (t : Finset ℕ) (ht : t ⊆ s) :
      (∏ j ∈ t, g j ^ j) = (∏ j ∈ t, b j) * ∏ j ∈ t, g j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    dsimp only [b]
    rw [← pow_succ, Nat.sub_add_cancel (Finset.mem_Icc.mp (ht hj)).1]
  refine ⟨∏ j ∈ s, b j, monic_prod_of_monic _ _ (fun j _ ↦
    (monic_squarefreeFactor f j).pow _), ?_, ?_⟩
  · exact (C_leadingCoeff_mul_prod_squarefreeFactor_pow f).symm.trans
      (by rw [hp s (Finset.Subset.refl _), mul_left_comm])
  · -- In each summand of the product rule, collect the powers gₖ^(k-1).
    refine (congrArg derivative (C_leadingCoeff_mul_prod_squarefreeFactor_pow f).symm).trans ?_
    rw [derivative_C_mul, derivative_prod_finset, mul_left_comm (∏ j ∈ s, b j), yunSum,
      Finset.mul_sum _ _ (∏ j ∈ s, b j)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [derivative_pow, C_eq_natCast, Nat.sub_zero, hp (s.erase j) (Finset.erase_subset _ _),
      ← Finset.mul_prod_erase s b hj]
    dsimp only [b, g]
    ring

private theorem yun_step (f : F[X]) (i : ℕ) :
    C f.leadingCoeff * (∏ j ∈ Icc i f.natDegree, squarefreeFactor f j) =
        squarefreeFactor f i *
          (C f.leadingCoeff * ∏ j ∈ Icc (i + 1) f.natDegree, squarefreeFactor f j) ∧
      C f.leadingCoeff * yunSum f (Icc i f.natDegree) i =
        squarefreeFactor f i * (C f.leadingCoeff * yunSum f (Icc (i + 1) f.natDegree) i) := by
  constructor
  · by_cases hi : i ≤ f.natDegree
    · rw [← Finset.insert_Icc_add_one_left_eq_Icc hi, Finset.prod_insert (by simp), mul_left_comm]
    · simp [squarefreeFactor_eq_one (.inr (by omega : f.natDegree < i)),
        Finset.Icc_eq_empty_of_lt (by omega : f.natDegree < i),
        Finset.Icc_eq_empty_of_lt (by omega : f.natDegree < i + 1)]
  · rw [yunSum_eq_mul, mul_left_comm]

private theorem yun_state (hf : f ≠ 0)
    (h : ∀ p ∈ normalizedFactors f, p.Separable ∧
      (ringChar F = 0 ∨ (normalizedFactors f).count p < ringChar F)) (i : ℕ) :
    yunV f (i + 1) = C f.leadingCoeff * ∏ j ∈ Icc (i + 1) f.natDegree, squarefreeFactor f j ∧
      yunW f (i + 1) - derivative (yunV f (i + 1)) =
        C f.leadingCoeff * yunSum f (Icc (i + 1) f.natDegree) (i + 1) ∧
      yunFactor f (i + 1) = squarefreeFactor f (i + 1) := by
  -- Compute the gcd after lowering the weights, then pass both quotients to the next step.
  have step (k : ℕ)
      (hv : yunV f (k + 1) = C f.leadingCoeff *
        ∏ j ∈ Icc (k + 1) f.natDegree, squarefreeFactor f j)
      (hw : yunW f (k + 1) = C f.leadingCoeff * yunSum f (Icc (k + 1) f.natDegree) k) :
      yunW f (k + 1) - derivative (yunV f (k + 1)) =
        C f.leadingCoeff * yunSum f (Icc (k + 1) f.natDegree) (k + 1) ∧
      yunFactor f (k + 1) = squarefreeFactor f (k + 1) := by
    rw [yunFactor_def, hw, hv, derivative_C_mul, ← mul_sub, yunSum_sub_derivative]
    refine ⟨rfl, ?_⟩
    rw [(yun_step f (k + 1)).1, (yun_step f (k + 1)).2]
    exact yun_gcd hf h _ (monic_squarefreeFactor f _)
  induction i with
  | zero =>
    obtain ⟨d, hd, hv, hw⟩ := yun_initial f
    have hg : gcd f (derivative f) = d :=
      (congrArg₂ gcd hv hw).trans (yun_gcd hf h 0 hd)
    have hv' : yunV f 1 = C f.leadingCoeff *
        ∏ j ∈ Icc 1 f.natDegree, squarefreeFactor f j := by
      rw [yunV_one, hg]
      exact (EuclideanDomain.eq_div_of_mul_eq_right hd.ne_zero hv.symm).symm
    refine ⟨hv', step 0 hv' ?_⟩
    rw [yunW_one, hg]
    exact (EuclideanDomain.eq_div_of_mul_eq_right hd.ne_zero hw.symm).symm
  | succ i ih =>
    obtain ⟨hv, hw, hg⟩ := ih
    have hv' : yunV f (i + 2) = C f.leadingCoeff *
        ∏ j ∈ Icc (i + 2) f.natDegree, squarefreeFactor f j := by
      rw [yunV_add_two, hg, hv, (yun_step f (i + 1)).1,
        mul_div_cancel_left₀ _ (squarefreeFactor_ne_zero f _)]
    refine ⟨hv', step (i + 1) hv' ?_⟩
    rw [yunW_add_two, hg, hw, (yun_step f (i + 1)).2,
      mul_div_cancel_left₀ _ (squarefreeFactor_ne_zero f _)]

/-- Yun's invariants for separable irreducible factors whose multiplicities are below the
characteristic when it is positive. The first polynomial retains one copy of each remaining
factor and the second, after subtracting the derivative, has weights `j - i`. -/
theorem yun_invariants_of_separable
    (h : ∀ p ∈ normalizedFactors f, p.Separable ∧
      (ringChar F = 0 ∨ (normalizedFactors f).count p < ringChar F)) {i : ℕ} (hi : 1 ≤ i) :
    yunV f i = C f.leadingCoeff * ∏ j ∈ Icc i f.natDegree, squarefreeFactor f j ∧
      yunW f i - derivative (yunV f i) =
        C f.leadingCoeff * ∑ j ∈ Icc i f.natDegree, ((j - i : ℕ) : F[X]) *
          derivative (squarefreeFactor f j) *
            ∏ k ∈ (Icc i f.natDegree).erase j, squarefreeFactor f k := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨hv, hw, -⟩ := yun_state hf h k
  exact ⟨hv, hw⟩

/-- Yun's algorithm recovers every squarefree factor of a nonzero polynomial with separable
irreducible factors and, in positive characteristic, multiplicities below the characteristic. -/
theorem yunFactor_eq_squarefreeFactor_of_separable (hf : f ≠ 0)
    (h : ∀ p ∈ normalizedFactors f, p.Separable ∧
      (ringChar F = 0 ∨ (normalizedFactors f).count p < ringChar F)) {i : ℕ} (hi : 1 ≤ i) :
    yunFactor f i = squarefreeFactor f i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact (yun_state hf h k).2.2

private theorem yun_hypotheses_of_natDegree
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) :
    ∀ p ∈ normalizedFactors f, p.Separable ∧
      (ringChar F = 0 ∨ (normalizedFactors f).count p < ringChar F) := by
  intro p hp
  have hirr := irreducible_of_normalized_factor p hp
  rcases hchar with hc | hc
  · refine ⟨hirr.separable_of_not_dvd ?_, Or.inl hc⟩
    rw [hc, zero_dvd_iff]
    exact hirr.natDegree_pos.ne'
  · have hf : f ≠ 0 := by
      rintro rfl
      simp at hp
    have hdeg := natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hp) hf
    exact ⟨hirr.separable_of_not_dvd (Nat.not_dvd_of_pos_of_lt hirr.natDegree_pos
      (hdeg.trans_lt hc)), Or.inr ((Multiset.count_le_card p _).trans_lt
        ((card_normalizedFactors_le_natDegree f).trans_lt hc))⟩

/-- **Yun's invariants.** In characteristic zero or above the degree, `yunV f i` is the
leading coefficient times the product of the factors of multiplicities at least `i`.
In `yunW f i - derivative (yunV f i)` the corresponding derivative terms have weight `j - i`. -/
theorem yun_invariants (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F)
    {i : ℕ} (hi : 1 ≤ i) :
    yunV f i = C f.leadingCoeff * ∏ j ∈ Icc i f.natDegree, squarefreeFactor f j ∧
      yunW f i - derivative (yunV f i) =
        C f.leadingCoeff * ∑ j ∈ Icc i f.natDegree, ((j - i : ℕ) : F[X]) *
          derivative (squarefreeFactor f j) *
            ∏ k ∈ (Icc i f.natDegree).erase j, squarefreeFactor f k :=
  yun_invariants_of_separable (yun_hypotheses_of_natDegree hchar) hi

/-- **Correctness of Yun's algorithm.** In characteristic zero or above the degree, the gcd
at each positive index is the monic product of the factors of exactly that multiplicity. -/
theorem yunFactor_eq_squarefreeFactor (hf : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) {i : ℕ} (hi : 1 ≤ i) :
    yunFactor f i = squarefreeFactor f i :=
  yunFactor_eq_squarefreeFactor_of_separable hf (yun_hypotheses_of_natDegree hchar) hi

end Polynomial
