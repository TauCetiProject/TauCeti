/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.NumberTheory.Height.ProjectiveTuple
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.RingTheory.MvPolynomial.Abv.Eval
import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# Power vanishing for points of small height

Let `P` be an integer polynomial and `x` an algebraic zero of `P`. If `p` is prime, the
Frobenius congruence ensures that `P(x ^ p) / p` is the value at `x` of an integer polynomial
of degree at most `p * P.totalDegree`. The product formula then forces `P(x ^ p) = 0` when
`log ℓ(P) + p * P.totalDegree * h_aff(x) < log p`, where `ℓ(P)` is the sum of the absolute
values of the coefficients. This gives vanishing at composite powers when the corresponding
inequality holds for each prime divisor.

When `P ≠ 0` and the coordinates of `x` are nonzero, vanishing at the exponents
`N! * j + 1` forces two distinct monomials of `P` to have equal `N!`-th powers at `x`.

## References

* E. Bombieri, *Subvarieties of Linear Tori and the Unit Equation: A Survey*, in
  Analytic Number Theory, London Math. Soc. Lecture Note Ser. 247 (1997), 1–20, Lemma 1,
  its corollary, and the proof of Theorem 1.
* W. M. Schmidt, *Heights of points on subvarieties of 𝔾ₘⁿ*, in Number Theory (Paris 1993–94),
  London Math. Soc. Lecture Note Ser. 235 (1996), 157–188.
-/

public section

open Finset Height Height.AdmissibleAbsValues MvPolynomial NumberField Real

namespace TauCeti

/-- If an algebraic zero `x` of an integer polynomial `P` has a nonzero evaluation at the
coordinatewise `p`-th power, with `p` prime, then
`log p ≤ log ℓ(P) + p * P.totalDegree * h_aff(x)`. This is the prime step of Schmidt's
small-point argument. The heights are normalized here by the degree of the number field. -/
theorem log_prime_le_of_aeval_pow_ne_zero_of_numberField {K ι : Type*}
    [Field K] [NumberField K] [Finite ι] {P : MvPolynomial ι ℤ} {x : ι → K}
    {p : ℕ} (hp : p.Prime) (hx : aeval x P = 0) (hne : aeval (x ^ p) P ≠ 0) :
    log p ≤ log (∑ s ∈ P.support, |(P.coeff s : ℝ)|) +
      p * P.totalDegree * (logHeightAff x / Module.finrank ℚ K) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQ⟩ := natCast_dvd_expand_sub_pow p P
  have heval : aeval (x ^ p) P = (p : K) * aeval x Q := by
    simpa [aeval_expand, hx, hp.ne_zero] using congrArg (aeval x) hQ
  have hQne : aeval x Q ≠ 0 := fun h ↦ hne (by simp [heval, h])
  have hQ₀ : Q ≠ 0 := fun h ↦ hQne (by simp [h])
  have hQdeg : Q.totalDegree ≤ p * P.totalDegree := calc
    Q.totalDegree = (C (p : ℤ) * Q).totalDegree := by
      have hpC : (C (p : ℤ) : MvPolynomial ι ℤ) ≠ 0 :=
        C_ne_zero.mpr (by exact_mod_cast hp.ne_zero)
      simpa only [totalDegree_C, zero_add] using (totalDegree_mul_of_isDomain hpC hQ₀).symm
    _ = (expand p P - P ^ p).totalDegree := by rw [C_eq_natCast, hQ]
    _ ≤ _ := (totalDegree_sub _ _).trans
      (max_le (by rw [totalDegree_expand, Nat.mul_comm]) (totalDegree_pow P p))
  have hP : P ≠ 0 := fun h ↦ hne (by simp [h])
  let L : ℝ := ∑ s ∈ P.support, |(P.coeff s : ℝ)|
  have hL : 0 < L := zero_lt_one.trans_le (one_le_sum_abs_coeff hP)
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcoord (v : AbsoluteValue K ℝ) (i : ι) :
      v (x i) ≤ max (⨆ j, v (x j)) 1 :=
    le_max_of_le_left (Finite.le_ciSup_of_le i le_rfl)
  -- Bound the quotient using P at the infinite places and Q at the finite places.
  have hprod := one_le_pow_mul_mulHeightAff_pow hQne x (C := L / p) (p * P.totalDegree)
    (fun v hv ↦ by
      obtain ⟨w, rfl⟩ := (isInfinitePlace_iff v).mp (mem_multisetInfinitePlace.mp hv)
      have h := w.val.apply_aeval_le_of_totalDegree_le (P := P) le_rfl
        (one_le_pow₀ (le_max_right (⨆ i, w.val (x i)) 1) (n := p)) (x := x ^ p) fun i ↦ by
          rw [Pi.pow_apply, w.val.map_pow]
          exact pow_le_pow_left₀ (w.val.nonneg _) (hcoord w.val i) _
      rw [heval, w.val.map_mul, ← InfinitePlace.coe_apply w, w.map_natCast, ← pow_mul] at h
      calc w.val (aeval x Q) ≤ _ / p := (le_div_iff₀' hp₀).2 h
        _ = _ := by ring)
    (fun v hv ↦ (isNonarchimedean v hv).apply_aeval_le_of_totalDegree_le hQdeg
      (le_max_right _ _) (hcoord v))
  have hlog : 0 ≤ (Module.finrank ℚ K : ℝ) * (log L - log p) +
      (p : ℝ) * P.totalDegree * logHeightAff x := by
    simpa only [log_mul (pow_ne_zero _ (div_ne_zero hL.ne' hp₀.ne'))
      (pow_ne_zero _ (mulHeightAff_ne_zero x)), log_pow, log_div hL.ne' hp₀.ne',
      ← logHeightAff_eq_log_mulHeightAff, totalWeight_eq_finrank, Nat.cast_mul] using
      log_nonneg hprod
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hscaled : log p - log L ≤ (p * P.totalDegree * logHeightAff x) / Module.finrank ℚ K :=
    (le_div_iff₀ hdeg).2 (by linarith only [hlog])
  rw [mul_div_assoc, sub_le_iff_le_add'] at hscaled
  exact hscaled

/-- For prime `p`, the coordinatewise `p`-th power of an algebraic zero `x` is again a
zero if the affine height of `x` and the polynomial length satisfy Schmidt's inequality. -/
theorem aeval_prime_pow_eq_zero_of_small_height {F : Type*} [Field F] [CharZero F]
    {n : ℕ} {P : MvPolynomial (Fin n) ℤ} {x : Fin n → F} (hxa : ∀ i, IsAlgebraic ℚ (x i))
    {p : ℕ} (hp : p.Prime) (hx : aeval x P = 0)
    (hsmall : log (∑ s ∈ P.support, |(P.coeff s : ℝ)|) +
      p * P.totalDegree * absoluteLogHeightAff x < log p) :
    aeval (x ^ p) P = 0 := by
  obtain ⟨E, _, y, rfl⟩ := exists_numberField_comp hxa
  let f : E →ₐ[ℤ] F := (algebraMap E F).toIntAlgHom
  have hf (m : ℕ) : f (aeval (y ^ m) P) = aeval (((algebraMap E F) ∘ y) ^ m) P := by
    have hpow : (fun i ↦ f ((y ^ m) i)) = ((algebraMap E F) ∘ y) ^ m := by
      funext i
      simpa only [f, RingHom.toIntAlgHom_apply, Pi.pow_apply, Function.comp_apply] using
        map_pow (algebraMap E F) (y i) m
    rw [comp_aeval_apply, hpow]
  have hy : aeval y P = 0 := by
    apply f.injective
    rw [map_zero]
    exact (by simpa only [pow_one] using hf 1 :
      f (aeval y P) = aeval (algebraMap E F ∘ y) P).trans hx
  rw [absoluteLogHeightAff_comp, absoluteLogHeightAff_eq_logHeightAff_div] at hsmall
  rw [← hf, map_eq_zero_iff f f.injective]
  by_contra hne
  exact hsmall.not_ge (log_prime_le_of_aeval_pow_ne_zero_of_numberField hp hy hne)

/-- A power `x ^ m` of an algebraic zero of an integer polynomial is again a zero if, for every
prime divisor `p` of `m`, one has `log ℓ(P) + m * P.totalDegree * h_aff(x) < log p`.
The exponent `m = 1` recovers the original zero. -/
theorem aeval_pow_eq_zero_of_small_height {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {P : MvPolynomial (Fin n) ℤ} {x : Fin n → F} (hxa : ∀ i, IsAlgebraic ℚ (x i))
    (hx : aeval x P = 0) {m : ℕ} (hm : m ≠ 0)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ m →
      log (∑ s ∈ P.support, |(P.coeff s : ℝ)|) +
        m * P.totalDegree * absoluteLogHeightAff x < log p) :
    aeval (x ^ m) P = 0 := by
  induction m using induction_on_primes with
  | zero => exact (hm rfl).elim
  | one => simpa using hx
  | prime_mul p a hp ih =>
    have hle : (a : ℝ) ≤ (↑(p * a) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left a hp.pos
    have hnonneg := absoluteLogHeightAff_nonneg x
    have ha := ih (fun h ↦ hm (by simp [h])) fun q hq hqa ↦
      lt_of_le_of_lt (by gcongr) (hsmall q hq (dvd_mul_of_dvd_right hqa p))
    rw [mul_comm p a, pow_mul]
    apply aeval_prime_pow_eq_zero_of_small_height (fun i ↦ by simpa using (hxa i).pow a) hp ha
    simpa only [absoluteLogHeightAff_pow, Nat.cast_mul, mul_left_comm, mul_assoc] using
      hsmall p hp (dvd_mul_right p a)

/-- A sufficiently small algebraic torus zero of a nonzero integer polynomial has two
distinct support monomials whose ratio is an `N!`-th root of unity. Here the threshold uses an
integer cutoff `N`, and the inequality of the two exponent vectors gives a nontrivial
monomial equation through `x`. -/
theorem exists_ne_support_monomial_pow_eq_of_small_height {F : Type*} [Field F] [CharZero F]
    {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P ≠ 0)
    {x : Fin n → F} (hxa : ∀ i, IsAlgebraic ℚ (x i)) (hx₀ : ∀ i, x i ≠ 0)
    (hx : aeval x P = 0) (N : ℕ)
    (hsmall : log (∑ s ∈ P.support, |(P.coeff s : ℝ)|) +
      (N.factorial * P.support.card + 1 : ℕ) * P.totalDegree * absoluteLogHeightAff x <
        log (N + 1 : ℝ)) :
    ∃ a ∈ P.support, ∃ b ∈ P.support, a ≠ b ∧
      (a.prod fun i e ↦ x i ^ e) ^ N.factorial =
        (b.prod fun i e ↦ x i ^ e) ^ N.factorial := by
  classical
  let q := N.factorial
  let e := (Fintype.equivFin P.support).symm
  let v (s : P.support) : F := s.val.prod fun i k ↦ x i ^ k
  let c (s : P.support) : F := (P.coeff s : F) * v s
  -- Every prime dividing one of these exponents exceeds the factorial cutoff.
  have hzero (j : Fin (Fintype.card P.support)) : aeval (x ^ (q * j.val + 1)) P = 0 := by
    refine aeval_pow_eq_zero_of_small_height hxa hx (Nat.succ_ne_zero _) fun p hp hpd ↦ ?_
    have hpN : N < p := by
      by_contra! h
      have hq : p ∣ q := Nat.dvd_factorial hp.pos h
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hq j.val)).mpr
        (by simpa only [Nat.add_comm] using hpd))
    have hj : j.val ≤ P.support.card := j.isLt.le.trans_eq (Fintype.card_coe _)
    have hb : 0 ≤ absoluteLogHeightAff x := absoluteLogHeightAff_nonneg x
    refine lt_of_le_of_lt ?_ (hsmall.trans_le (log_le_log (by positivity) ?_))
    · gcongr
    · exact_mod_cast hpN
  -- The evaluations are the Vandermonde equations for the coefficients c.
  have hsum (j : Fin (Fintype.card P.support)) :
      ∑ i, c (e i) * (v (e i) ^ q) ^ j.val = 0 := by
    rw [e.sum_comp (fun s ↦ c s * (v s ^ q) ^ j.val)]
    have hz := hzero j
    rw [aeval_def, eval₂_eq, ← sum_coe_sort P.support] at hz
    refine (sum_congr rfl fun s _ ↦ ?_).trans hz
    have hv (k : ℕ) : (∏ i ∈ s.val.support, (x i ^ k) ^ s.val i) = v s ^ k := by
      simp only [v, Finsupp.prod, ← prod_pow]
      exact prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm k, pow_mul]
    simp only [c, Pi.pow_apply, algebraMap_int_eq, eq_intCast]
    rw [hv, pow_add, pow_mul, pow_one]
    ac_rfl
  by_contra! h
  have hinj : Function.Injective (fun i ↦ v (e i) ^ q) := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    by_contra hne
    exact h _ (e i).prop _ (e j).prop hne hij
  obtain ⟨s, hs⟩ := support_nonempty.mpr hP
  obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
  have hci : c (e i) ≠ 0 := by
    rw [hi]
    have hc : P.coeff s ≠ 0 := mem_support_iff.mp hs
    exact mul_ne_zero (Int.cast_ne_zero.mpr hc)
      (prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hx₀ k))
  exact hci (congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hsum) i)

end TauCeti
