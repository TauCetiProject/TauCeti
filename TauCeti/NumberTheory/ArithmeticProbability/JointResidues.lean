/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Residues

/-!
# Joint residues of a uniform positive integer modulo coprime moduli

For `m : ℕ` put `N = m + 1` and let `μ_N = empiricalMeasure (· + 1) m` be the uniform probability
measure on `{1, …, N}`. Fix a finite family `q : ι → ℕ` of positive, pairwise coprime moduli,
possibly empty, with product `Q = ∏ i, q i`, and write `R = N % Q`. This file computes the joint law
of the residues `(n mod q i)_i` of the sample, a law on the finite product `∀ i, ZMod (q i)`, and
compares it with the uniform product law, which gives every residue tuple mass `∏ i, 1 / q i`.

The Chinese remainder theorem `ZMod.prodEquivPi` identifies `ZMod Q` with `∀ i, ZMod (q i)` and
sends the residue of `n` modulo `Q` to its tuple of residues. All results are therefore the
single-modulus laws of `TauCeti.NumberTheory.ArithmeticProbability.Residues` at the modulus `Q`,
read through this equivalence.

* Each residue tuple `a` has probability `(⌊N / Q⌋ + 1_{(c - 1).val < R}) / N`, where `c ∈ ZMod Q`
  is the residue with residue tuple `a`
  (`empiricalMeasure_add_one_real_forall_natCast_eq`).
* The absolute errors of the tuple probabilities against `∏ i, 1 / q i` sum to exactly
  `2 R (Q - R) / (N Q)`.
* For a statistic `F` of the residue tuple with values in `[L, U]`, the average of `F` over the
  sample is within `(U - L) R (Q - R) / (N Q)` of the uniform average of `F`; for an event, a set
  `A` of residue tuples, the bound is `R (Q - R) / (N Q)`.
* Over a complete period, `Q ∣ N`, the residue tuple is exactly uniform. Its coordinates are then
  independent: the probability that the residue modulo each `q i` lies in a set `A i` is
  `∏ i, |A i| / q i`.

The moduli need not be prime, only pairwise coprime. Without a complete period the coordinates
are in general not independent: for `N = 5` no sample point is divisible by both `2` and `3`, so
the residue pair `(0, 0)` modulo `(2, 3)` has probability `0`. When `Q` is large compared with `N`
the errors are large: for `N < Q` the absolute errors sum to `2 (1 - N / Q)`.

## References

* T. Tao, *254A, Supplement 4: Probabilistic models and heuristics for the primes*, lecture
  notes (2015), Section 3.
-/

public section

noncomputable section

open MeasureTheory Finset

open scoped Function -- for the `on` notation in `Pairwise (Nat.Coprime on q)`

namespace TauCeti

namespace Probability

variable {ι : Type*} [Fintype ι] {q : ι → ℕ} [∀ i, NeZero (q i)]

omit [∀ i, NeZero (q i)] in
/-- The event that the residue tuple of the sample is `a` is the event that its residue modulo the
product of the moduli is the residue with residue tuple `a`. -/
private lemma setOf_forall_natCast_eq (hq : Pairwise (Nat.Coprime on q)) (a : ∀ i, ZMod (q i)) :
    {n : ℕ | ∀ i, (n : ZMod (q i)) = a i} =
      {n : ℕ | (n : ZMod (∏ i, q i)) = (ZMod.prodEquivPi q hq).symm a} := by
  ext n
  simp only [Set.mem_ofPred_eq, RingEquiv.eq_symm_apply, map_natCast, funext_iff, Pi.natCast_apply]

omit [∀ i, NeZero (q i)] in
/-- A function of the residue tuple of `n` is a function of the residue of `n` modulo the product of
the moduli. -/
private lemma comp_prodEquivPi_natCast {α : Type*} (hq : Pairwise (Nat.Coprime on q))
    (F : (∀ i, ZMod (q i)) → α) :
    (fun n : ℕ => F fun i => (n : ZMod (q i))) = fun n : ℕ => F (ZMod.prodEquivPi q hq n) := by
  ext n
  rw [map_natCast, Pi.natCast_def]

/-- Under the uniform probability measure on `{1, …, N}`, the residue tuple `a` modulo pairwise
coprime moduli `q i` has probability `(⌊N / Q⌋ + 1_{(c - 1).val < N % Q}) / N`, where
`Q = ∏ i, q i` and `c` is the residue modulo `Q` with residue tuple `a`. -/
theorem empiricalMeasure_add_one_real_forall_natCast_eq (hq : Pairwise (Nat.Coprime on q))
    (m : ℕ) (a : ∀ i, ZMod (q i)) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ i, (n : ZMod (q i)) = a i} =
      (((m + 1) / ∏ i, q i : ℕ) +
          if ((ZMod.prodEquivPi q hq).symm a - 1).val < (m + 1) % ∏ i, q i then 1 else 0) /
        (m + 1 : ℝ) := by
  have : NeZero (∏ i, q i) := ⟨prod_ne_zero_iff.2 fun i _ => NeZero.ne (q i)⟩
  rw [setOf_forall_natCast_eq hq, empiricalMeasure_add_one_real_natCast_eq]

omit [∀ i, NeZero (q i)] in
/-- Over a complete period, when the product `∏ i, q i` of pairwise coprime moduli divides `N`,
every residue tuple has probability exactly `∏ i, 1 / q i`. -/
theorem empiricalMeasure_add_one_real_forall_natCast_eq_of_dvd
    (hq : Pairwise (Nat.Coprime on q)) {m : ℕ} (h : ∏ i, q i ∣ m + 1) (a : ∀ i, ZMod (q i)) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ i, (n : ZMod (q i)) = a i} =
      ∏ i, (q i : ℝ)⁻¹ := by
  have : NeZero (∏ i, q i) := ⟨ne_zero_of_dvd_ne_zero (m.succ_ne_zero) h⟩
  rw [setOf_forall_natCast_eq hq, empiricalMeasure_add_one_real_natCast_eq_of_dvd h,
    Nat.cast_prod, ← prod_inv_distrib]

variable [DecidableEq ι]

/-- The absolute errors of the residue tuple probabilities modulo pairwise coprime moduli `q i`
against the uniform value `∏ i, 1 / q i` sum to exactly `2 R (Q - R) / (N Q)`, where
`Q = ∏ i, q i` and `R = N % Q`. Half of this sum is the total variation distance between the joint
law of the residues and the uniform product law. -/
theorem sum_abs_empiricalMeasure_add_one_real_forall_natCast_eq_sub_prod_inv
    (hq : Pairwise (Nat.Coprime on q)) (m : ℕ) :
    ∑ a : ∀ i, ZMod (q i),
        |(empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ i, (n : ZMod (q i)) = a i} -
          ∏ i, (q i : ℝ)⁻¹| =
      2 * ((m + 1) % ∏ i, q i : ℕ) * (∏ i, (q i : ℝ) - ((m + 1) % ∏ i, q i : ℕ)) /
        ((m + 1) * ∏ i, (q i : ℝ)) := by
  have : NeZero (∏ i, q i) := ⟨prod_ne_zero_iff.2 fun i _ => NeZero.ne (q i)⟩
  rw [prod_inv_distrib, ← Nat.cast_prod,
    ← sum_abs_empiricalMeasure_add_one_real_natCast_eq_sub_inv,
    ← (ZMod.prodEquivPi q hq).symm.toEquiv.sum_comp]
  simp_rw [setOf_forall_natCast_eq hq, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Averaging a function of the residue tuple modulo pairwise coprime moduli over `{1, …, N}` is
weighting each residue tuple by its probability. -/
theorem integral_empiricalMeasure_add_one_pi_natCast_eq_sum (hq : Pairwise (Nat.Coprime on q))
    (m : ℕ) (F : (∀ i, ZMod (q i)) → E) :
    ∫ n, F (fun i => (n : ZMod (q i))) ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ a, (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ i, (n : ZMod (q i)) = a i} •
        F a := by
  have : NeZero (∏ i, q i) := ⟨prod_ne_zero_iff.2 fun i _ => NeZero.ne (q i)⟩
  rw [comp_prodEquivPi_natCast hq]
  refine (integral_empiricalMeasure_add_one_natCast_eq_sum m
    fun c => F (ZMod.prodEquivPi q hq c)).trans ?_
  rw [← (ZMod.prodEquivPi q hq).symm.toEquiv.sum_comp]
  simp_rw [setOf_forall_natCast_eq hq]
  simp

/-- Over a complete period, when the product `∏ i, q i` of pairwise coprime moduli divides `N`,
averaging a function of the residue tuple over `{1, …, N}` is averaging it uniformly over
`∀ i, ZMod (q i)`. -/
theorem integral_empiricalMeasure_add_one_pi_natCast_of_dvd (hq : Pairwise (Nat.Coprime on q))
    {m : ℕ} (h : ∏ i, q i ∣ m + 1) (F : (∀ i, ZMod (q i)) → E) :
    ∫ n, F (fun i => (n : ZMod (q i))) ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      (∏ i, (q i : ℝ)⁻¹) • ∑ a, F a := by
  simp_rw [integral_empiricalMeasure_add_one_pi_natCast_eq_sum hq,
    empiricalMeasure_add_one_real_forall_natCast_eq_of_dvd hq h, smul_sum]

end Integral

/-- For a function `F` of the residue tuple modulo pairwise coprime moduli `q i` with values in
`[L, U]`, its average over `{1, …, N}` is within `(U - L) R (Q - R) / (N Q)` of its uniform average
over `∀ i, ZMod (q i)`, where `Q = ∏ i, q i` and `R = N % Q`. -/
theorem abs_integral_empiricalMeasure_add_one_pi_natCast_sub_le
    (hq : Pairwise (Nat.Coprime on q)) (m : ℕ) {F : (∀ i, ZMod (q i)) → ℝ} {L U : ℝ}
    (hL : ∀ a, L ≤ F a) (hU : ∀ a, F a ≤ U) :
    |∫ n, F (fun i => (n : ZMod (q i))) ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
        (∏ i, (q i : ℝ)⁻¹) * ∑ a, F a| ≤
      (U - L) * ((m + 1) % ∏ i, q i : ℕ) * (∏ i, (q i : ℝ) - ((m + 1) % ∏ i, q i : ℕ)) /
        ((m + 1) * ∏ i, (q i : ℝ)) := by
  have : NeZero (∏ i, q i) := ⟨prod_ne_zero_iff.2 fun i _ => NeZero.ne (q i)⟩
  rw [comp_prodEquivPi_natCast hq, prod_inv_distrib, ← Nat.cast_prod,
    ← (ZMod.prodEquivPi q hq).toEquiv.sum_comp F]
  exact abs_integral_empiricalMeasure_add_one_natCast_sub_le m (fun _ => hL _) (fun _ => hU _)

omit [DecidableEq ι] in
/-- For every set `A` of residue tuples modulo pairwise coprime moduli `q i`, the probability that
the residue tuple of a uniform sample from `{1, …, N}` lies in `A` is within `R (Q - R) / (N Q)` of
`|A| / Q`, where `Q = ∏ i, q i` and `R = N % Q`. -/
theorem abs_empiricalMeasure_add_one_real_pi_natCast_mem_sub_le
    (hq : Pairwise (Nat.Coprime on q)) (m : ℕ) (A : Finset (∀ i, ZMod (q i))) :
    |(empiricalMeasure (· + 1) m : Measure ℕ).real {n | (fun i => (n : ZMod (q i))) ∈ A} -
        #A / ∏ i, (q i : ℝ)| ≤
      ((m + 1) % ∏ i, q i : ℕ) * (∏ i, (q i : ℝ) - ((m + 1) % ∏ i, q i : ℕ)) /
        ((m + 1) * ∏ i, (q i : ℝ)) := by
  classical
  have h := abs_integral_empiricalMeasure_add_one_pi_natCast_sub_le hq m
    (F := fun a => if a ∈ A then (1 : ℝ) else 0) (L := 0) (U := 1)
    (fun a => by split_ifs <;> norm_num) (fun a => by split_ifs <;> norm_num)
  rw [sub_zero, one_mul] at h
  convert h using 3
  · rw [← integral_indicator_one .of_discrete]
    simp [Set.indicator_apply]
  · simp [div_eq_inv_mul, ← prod_inv_distrib]

omit [∀ i, NeZero (q i)] [DecidableEq ι] in
/-- Over a complete period, when the product `∏ i, q i` of pairwise coprime moduli divides `N`,
the residues of a uniform sample from `{1, …, N}` modulo the `q i` are independent and uniform:
the probability that the residue modulo each `q i` lies in a set `A i` is `∏ i, |A i| / q i`. -/
theorem empiricalMeasure_add_one_real_forall_natCast_mem_of_dvd
    (hq : Pairwise (Nat.Coprime on q)) {m : ℕ} (h : ∏ i, q i ∣ m + 1)
    (A : ∀ i, Finset (ZMod (q i))) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ∀ i, (n : ZMod (q i)) ∈ A i} =
      ∏ i, (#(A i) / (q i : ℝ)) := by
  classical
  have (i : ι) : NeZero (q i) :=
    ⟨prod_ne_zero_iff.1 (ne_zero_of_dvd_ne_zero (m.succ_ne_zero) h) i (mem_univ i)⟩
  have key := integral_empiricalMeasure_add_one_pi_natCast_of_dvd hq h
    (fun a => ∏ i, if a i ∈ A i then (1 : ℝ) else 0)
  rw [smul_eq_mul,
    ← Fintype.prod_sum fun i (x : ZMod (q i)) => if x ∈ A i then (1 : ℝ) else 0,
    ← prod_mul_distrib] at key
  rw [← integral_indicator_one .of_discrete]
  convert key using 1
  · congr 1
    ext n
    simp [Set.indicator_apply, prod_ite_zero]
  · simp [div_eq_inv_mul]

end Probability

end TauCeti
