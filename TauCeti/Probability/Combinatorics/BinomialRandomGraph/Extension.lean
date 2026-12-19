/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ExtensionWitness
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay

/-!
# Extension witnesses in binomial random graphs

Fix disjoint finite vertex sets `s, t` with `|s| = r` and `|t| = k - r`, and write
`q = p ^ r * (1 - p) ^ (k - r)`. A vertex `z` outside `s ∪ t` witnesses the request `(s, t)` when
the pairs joining `z` to `s` are edges and those joining `z` to `t` are not. These pairs are
non-diagonal, the pairs of distinct candidates are disjoint, and so in `G(V, p)` each candidate is
a witness with probability `q`, the witness events of all vertices are mutually independent, and
no vertex of a finite candidate set `C` disjoint from `s ∪ t` is a witness with probability
`(1 - q) ^ |C|`. The real-valued forms of these laws are in
`TauCeti.Probability.Combinatorics.BinomialRandomGraph.ExtensionWitness`; this file adds the
independence of the witness events as sets, the `ℝ≥0∞`-valued no-witness probability and the
failure bound below.

On a finite vertex type with `n` vertices the request has the `n - k` candidates outside `s ∪ t`.
A union bound over the requests of size at most `d`, of which there are `C(n, k) C(k, r)` with
`k` vertices and `r` positive ones, bounds the probability that `G(V, p)` fails the bounded
extension property by

    B_d(n, p) = ∑_{k ≤ d} ∑_{r ≤ k} C(n, k) C(k, r) (1 - p ^ r (1 - p) ^ (k - r)) ^ (n - k).

Each candidate of a request of size `k ≤ d` fails with probability `1 - q ≤ 1 - δ ^ d`, where
`δ = min p (1 - p)`, and `1 - x ≤ exp (-x)`; there are at most `(d + 1) 2 ^ d n ^ d` such requests,
so `B_d(n, p) ≤ (d + 1) 2 ^ d n ^ d exp (-(n - d) δ ^ d)` for `n ≠ 0`.
For fixed `0 < p < 1` this decays like `n ^ d exp (-c n)` with `c > 0`, hence is summable in `n`:
`G(n, p)` has the bounded extension property up to `d` asymptotically almost surely, and its
failure probabilities are summable, as the Borel–Cantelli lemma needs for almost-sure statements
about all sample sizes at once.
The bounds stay summable for parameters `p n` varying with `n`, provided `n ^ a δ_n → ∞` for every
`a > 0`, where `δ_n = min (p n) (1 - p n)`: then `B_d(n, p n) = O(n ^ d exp (-n ^ a))` for
`a = 1 / (d + 1)`.

This bound is the probabilistic input to the first-order zero–one law for `G(n, p)`. Its
deterministic counterpart is that a graph with the bounded extension property up to `d` agrees with
the Rado graph on every sentence of quantifier rank at most `d + 1`.

## Main definitions

* `TauCeti.extensionError` — the failure bound `B_d(n, p)`.

## Main results

* `SimpleGraph.iIndepSet_setOf_isExtensionWitness_binomialRandom` — the witness events are
  independent;
* `SimpleGraph.binomialRandom_setOf_forall_not_isExtensionWitness` — the no-witness probability
  `(1 - q) ^ |C|`;
* `SimpleGraph.binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le` — `G(V, p)` fails the
  bounded extension property up to `d` with probability at most `B_d(|V|, p)`;
* `TauCeti.extensionError_le_exp` and `TauCeti.extensionError_le_pow_mul_exp` — the exponential
  decay of `B_d(n, p)`;
* `TauCeti.summable_extensionError` — `B_d(n, p)` is summable in `n` for `0 < p < 1`;
* `TauCeti.summable_extensionError_of_tendsto` — `B_d(n, p n)` is summable in `n` for parameters
  with `n ^ a min (p n) (1 - p n) → ∞` for every `a > 0`;
* `SimpleGraph.summable_binomialRandom_real_setOf_not_hasExtensionPropertyUpTo` and
  `SimpleGraph.tendsto_binomialRandom_real_setOf_hasExtensionPropertyUpTo` — the failure
  probabilities of `G(n, p)` are summable, and the bounded extension property holds asymptotically
  almost surely.

## References

* R. Fagin, *Probabilities on finite models*, J. Symbolic Logic 41 (1976), 50–58.
* P. J. Cameron, *The random graph*, in *The Mathematics of Paul Erdős II*, Springer, 1997; the
  proof of its Theorem 6 bounds the failure of the extension axioms by a union bound over requests.
* J. Spencer, *The Strange Logic of Random Graphs*, Springer, 2001, Chapter 2.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval TauCeti.Probability
open scoped ENNReal Finset

namespace TauCeti

/-- The failure bound `B_d(n, p)` for the bounded extension property up to `d` of `G(n, p)`:
the sum over the request sizes `k ≤ d` and the numbers `r ≤ k` of positive vertices of
`C(n, k) C(k, r) (1 - p ^ r (1 - p) ^ (k - r)) ^ (n - k)`. A request size `k > n` contributes `0`,
since then `C(n, k) = 0`. -/
noncomputable def extensionError (d n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (k + 1),
    (n.choose k * k.choose r : ℝ) * (1 - p ^ r * (1 - p) ^ (k - r)) ^ (n - k)

theorem extensionError_def (d n : ℕ) (p : ℝ) :
    extensionError d n p = ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (k + 1),
      (n.choose k * k.choose r : ℝ) * (1 - p ^ r * (1 - p) ^ (k - r)) ^ (n - k) :=
  (rfl)

/-- The success probability `p ^ r (1 - p) ^ s` of a request is at most `1` for `0 ≤ p ≤ 1`. -/
private theorem pow_mul_one_sub_pow_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (r s : ℕ) :
    p ^ r * (1 - p) ^ s ≤ 1 :=
  (mul_le_mul (pow_le_one₀ hp₀ hp₁) (pow_le_one₀ (by linarith) (by linarith))
    (pow_nonneg (by linarith) _) zero_le_one).trans_eq (one_mul 1)

/-- Each term of `B_d(n, p)` is nonnegative for `0 ≤ p ≤ 1`. -/
private theorem extensionError_term_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n k r : ℕ) :
    0 ≤ (n.choose k * k.choose r : ℝ) * (1 - p ^ r * (1 - p) ^ (k - r)) ^ (n - k) :=
  mul_nonneg (by positivity)
    (pow_nonneg (sub_nonneg.2 (pow_mul_one_sub_pow_le_one hp₀ hp₁ r (k - r))) _)

/-- `B_d(n, p)` is nonnegative for `0 ≤ p ≤ 1`. -/
theorem extensionError_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (d n : ℕ) :
    0 ≤ extensionError d n p :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ =>
    extensionError_term_nonneg hp₀ hp₁ n k r

/-- `B_d(n, p)` is monotone in the budget `d` for `0 ≤ p ≤ 1`. -/
theorem extensionError_monotone {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    Monotone fun d => extensionError d n p := by
  intro d d' hd
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun k _ _ => Finset.sum_nonneg fun r _ => extensionError_term_nonneg hp₀ hp₁ n k r

/-- `B_d(n, p)` is symmetric under `p ↦ 1 - p`: exchanging the roles of the positive and the
negative vertices of a request matches the terms. -/
theorem extensionError_one_sub (d n : ℕ) (p : ℝ) :
    extensionError d n (1 - p) = extensionError d n p := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  rw [Nat.add_sub_cancel, Nat.choose_symm hr, Nat.sub_sub_self hr, sub_sub_cancel,
    mul_comm ((1 - p) ^ (k - r))]

/-- For `k ≤ d`, `k ≤ n` and `r ≤ k`, the failure factor of a term of `B_d(n, p)` is at most
`exp (-(n - d) δ ^ d)` with `δ = min p (1 - p)`. -/
private theorem one_sub_pow_le_exp {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {d n k r : ℕ}
    (hkd : k ≤ d) (hkn : k ≤ n) (hrk : r ≤ k) :
    (1 - p ^ r * (1 - p) ^ (k - r)) ^ (n - k) ≤
      Real.exp (-(n - d) * min p (1 - p) ^ d) := by
  set δ := min p (1 - p)
  set q := p ^ r * (1 - p) ^ (k - r)
  have hδ₀ : 0 ≤ δ := le_min hp₀ (by linarith)
  have hq : δ ^ d ≤ q := calc
    δ ^ d ≤ δ ^ k := pow_le_pow_of_le_one hδ₀ ((min_le_left _ _).trans hp₁) hkd
    _ = δ ^ r * δ ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    _ ≤ q := mul_le_mul (pow_le_pow_left₀ hδ₀ (min_le_left _ _) r)
      (pow_le_pow_left₀ hδ₀ (min_le_right _ _) _) (by positivity) (pow_nonneg hp₀ _)
  have hq₁ : q ≤ 1 := pow_mul_one_sub_pow_le_one hp₀ hp₁ r (k - r)
  have hδd : 0 ≤ δ ^ d := pow_nonneg hδ₀ d
  have hnk : (0 : ℝ) ≤ n - k := sub_nonneg.2 (Nat.cast_le.2 hkn)
  have hkd' : (k : ℝ) ≤ d := Nat.cast_le.2 hkd
  calc (1 - q) ^ (n - k) ≤ Real.exp (-q) ^ (n - k) :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) _
    _ = Real.exp (-(n - k : ℕ) * q) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-(n - d) * δ ^ d) := by
        refine Real.exp_le_exp.2 ?_
        rw [Nat.cast_sub hkn]
        nlinarith [mul_nonneg (sub_nonneg.2 hkd') hδd, mul_nonneg hnk (sub_nonneg.2 hq)]

/-- **Exponential decay of the failure bound.** For `0 ≤ p ≤ 1` and `n ≠ 0`, writing
`δ = min p (1 - p)`,

    B_d(n, p) ≤ (d + 1) 2 ^ d n ^ d exp (-(n - d) δ ^ d).

No relation between `n` and `d` is needed. -/
theorem extensionError_le_exp {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (d : ℕ) {n : ℕ} (hn : n ≠ 0) :
    extensionError d n p ≤
      (d + 1) * 2 ^ d * n ^ d * Real.exp (-(n - d) * min p (1 - p) ^ d) := by
  set E := Real.exp (-(n - d) * min p (1 - p) ^ d)
  calc extensionError d n p ≤ ∑ k ∈ Finset.range (d + 1), (n.choose k * 2 ^ k : ℝ) * E := by
        rw [extensionError_def]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rcases le_or_gt k n with hkn | hkn
        · have h2 : (2 : ℝ) ^ k = ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) := by
            exact_mod_cast (Nat.sum_range_choose k).symm
          rw [h2, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun r hr => ?_
          simp only [mul_assoc]
          gcongr
          exact one_sub_pow_le_exp hp₀ hp₁ hkd hkn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))
        · simp [Nat.choose_eq_zero_of_lt hkn]
    _ ≤ ∑ _k ∈ Finset.range (d + 1), ((n : ℝ) ^ d * 2 ^ d) * E := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ d :=
          (Nat.cast_le.2 (Nat.choose_le_pow n k)).trans_eq (Nat.cast_pow n k) |>.trans
            (pow_le_pow_right₀ (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)) hkd)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hchoose
          (pow_le_pow_right₀ (by norm_num) hkd) (by positivity) (by positivity))
          (Real.exp_pos _).le
    _ = (d + 1) * 2 ^ d * n ^ d * E := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **Explicit decay rate.** For `0 ≤ p ≤ 1` and `n ≠ 0`, with `c = min p (1 - p) ^ d`,

    B_d(n, p) ≤ C n ^ d exp (-c n),   C = (d + 1) 2 ^ d exp (d c).

For `0 < p < 1` the rate `c` is positive. -/
theorem extensionError_le_pow_mul_exp {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (d : ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    extensionError d n p ≤
      (d + 1) * 2 ^ d * Real.exp (d * min p (1 - p) ^ d) *
        (n ^ d * Real.exp (-min p (1 - p) ^ d * n)) := by
  refine (extensionError_le_exp hp₀ hp₁ d hn).trans_eq ?_
  rw [show -(n - d : ℝ) * min p (1 - p) ^ d =
      d * min p (1 - p) ^ d + -min p (1 - p) ^ d * n by ring, Real.exp_add]
  ring

/-- **Summability of the failure bound.** For fixed `0 < p < 1` and budget `d`, the bounds
`B_d(n, p)` are summable in `n`. -/
theorem summable_extensionError {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (d : ℕ) :
    Summable fun n => extensionError d n p := by
  have hc : 0 < min p (1 - p) ^ d := pow_pos (lt_min hp₀ (by linarith)) d
  refine (summable_nat_add_iff 1).1 <| Summable.of_nonneg_of_le
    (fun n => extensionError_nonneg hp₀.le hp₁.le d (n + 1))
    (fun n => extensionError_le_pow_mul_exp hp₀.le hp₁.le d n.succ_ne_zero) ?_
  exact ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul d hc)).mul_left _

/-- **Summability for varying parameters.** If `n ^ a min (p n) (1 - p n) → ∞` for every `a > 0`,
then for every budget `d` the bounds `B_d(n, p n)` are summable in `n`. The parameters need not
converge, and may tend to `0` or `1` slower than every negative power of `n`. -/
theorem summable_extensionError_of_tendsto {p : ℕ → ℝ}
    (hp : ∀ a : ℝ, 0 < a →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a * min (p n) (1 - p n)) Filter.atTop Filter.atTop)
    (d : ℕ) :
    Summable fun n => extensionError d n (p n) := by
  set a : ℝ := 1 / (d + 1) with ha_def
  have ha : 0 < a := by positivity
  have had : 1 + -a * d = a := by rw [ha_def]; field_simp; ring
  -- Eventually `n ^ a δ ≥ 1` for `δ = min (p n) (1 - p n)`. Then `δ ≥ n ^ (-a)`, so
  -- `n δ ^ d ≥ n ^ (1 - a d) = n ^ a`, and `B_d(n, p n) ≤ C n ^ d exp (-n ^ a)`.
  refine summable_of_isBigO_nat ((summable_pow_mul_exp_neg_mul_rpow one_pos ha d).mul_left
    ((d + 1) * 2 ^ d * Real.exp d)) (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [(hp a ha).eventually_ge_atTop 1, Filter.eventually_gt_atTop 0] with n hδ hn
  set δ := min (p n) (1 - p n)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hδ₀ : 0 < δ := pos_of_mul_pos_right (one_pos.trans_le hδ) (by positivity)
  have hp₀ : 0 ≤ p n := hδ₀.le.trans (min_le_left _ _)
  have hp₁ : p n ≤ 1 := by linarith [hδ₀.trans_le (min_le_right (p n) (1 - p n))]
  have hδd : δ ^ d ≤ 1 := pow_le_one₀ hδ₀.le ((min_le_left _ _).trans hp₁)
  have hnδ : (n : ℝ) ^ a ≤ n * δ ^ d := calc
    (n : ℝ) ^ a = (n : ℝ) ^ (1 + -a * d) := by rw [had]
    _ = n * ((n : ℝ) ^ (-a)) ^ d := by
      rw [Real.rpow_one_add' hn'.le (by rw [had]; exact ha.ne'), ← Real.rpow_natCast,
        ← Real.rpow_mul hn'.le]
    _ ≤ n * δ ^ d := by
      gcongr
      rwa [Real.rpow_neg hn'.le, inv_le_iff_one_le_mul₀' (by positivity)]
  have hexp : Real.exp (-(n - d) * δ ^ d) ≤ Real.exp d * Real.exp (-1 * (n : ℝ) ^ a) := by
    rw [← Real.exp_add]
    gcongr
    nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg d) hδd]
  rw [Real.norm_of_nonneg (extensionError_nonneg hp₀ hp₁ d n),
    Real.norm_of_nonneg (by positivity), one_mul]
  calc extensionError d n (p n) ≤ (d + 1) * 2 ^ d * n ^ d * Real.exp (-(n - d) * δ ^ d) :=
        extensionError_le_exp hp₀ hp₁ d hn.ne'
    _ ≤ (d + 1) * 2 ^ d * n ^ d * (Real.exp d * Real.exp (-1 * (n : ℝ) ^ a)) := by gcongr
    _ = _ := by ring

end TauCeti

namespace SimpleGraph

variable {V : Type*} (p : I)

section Countable

variable [Countable V]

/-- **Witness events are independent.** In `G(V, p)` the events that the vertices witness a fixed
request are mutually independent: this is the independence of the witness indicators
(`SimpleGraph.iIndepFun_isExtensionWitness_binomialRandom`), stated for the events. -/
theorem iIndepSet_setOf_isExtensionWitness_binomialRandom (s t : Finset V) :
    iIndepSet (fun z => {G : SimpleGraph V | G.IsExtensionWitness s t z}) G(V, p) := by
  have h := iIndepFun_isExtensionWitness_binomialRandom p s t
  rw [iIndepFun_iff_iIndep] at h
  rw [iIndepSet_iff_iIndep]
  refine iIndep_of_iIndep_of_le h fun z => MeasurableSpace.generateFrom_le ?_
  rintro _ rfl
  exact ⟨{True}, measurableSet_singleton _, by ext; simp⟩

/-- The probability that no vertex of `C` witnesses a request is the product of the probabilities
that each fails to, by independence of the witness events. -/
private theorem binomialRandom_setOf_forall_not_isExtensionWitness_eq_prod (s t C : Finset V) :
    G(V, p) {G | ∀ z ∈ C, ¬ G.IsExtensionWitness s t z} =
      ∏ z ∈ C, G(V, p) {G | G.IsExtensionWitness s t z}ᶜ := by
  have h := (iIndepSet_iff_iIndep _ _).1 (iIndepSet_setOf_isExtensionWitness_binomialRandom p s t)
  rw [← h.meas_biInter fun z _ =>
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl]
  congr 1
  ext G
  simp

/-- **No witness.** For disjoint finite sets `s, t` and a finite candidate set `C` disjoint from
both, no vertex of `C` witnesses the request `(s, t)` in `G(V, p)` with probability
`(1 - p ^ |s| * (1 - p) ^ |t|) ^ |C|`. -/
theorem binomialRandom_setOf_forall_not_isExtensionWitness {s t C : Finset V}
    (hst : Disjoint s t) (hCs : Disjoint C s) (hCt : Disjoint C t) :
    G(V, p) {G | ∀ z ∈ C, ¬ G.IsExtensionWitness s t z} =
      (1 - (toNNReal p : ℝ≥0∞) ^ #s * (toNNReal (σ p) : ℝ≥0∞) ^ #t) ^ #C := by
  rw [binomialRandom_setOf_forall_not_isExtensionWitness_eq_prod, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [prob_compl_eq_one_sub (measurableSet_setOf_isExtensionWitness s t z),
    binomialRandom_setOf_isExtensionWitness hst (Finset.disjoint_left.1 hCs hz)
      (Finset.disjoint_left.1 hCt hz)]

end Countable

/-- **Unserved request.** On a finite vertex type, a disjoint request `(s, t)` has no witness in
`G(V, p)` with probability at most `(1 - p ^ |s| * (1 - p) ^ |t|) ^ (|V| - |s| - |t|)`: the
vertices outside `s ∪ t` are candidates that all fail. -/
theorem binomialRandom_real_setOf_not_exists_isExtensionWitness_le [Fintype V] {s t : Finset V}
    (hst : Disjoint s t) :
    G(V, p).real {G | ¬ ∃ z, G.IsExtensionWitness s t z} ≤
      (1 - (p : ℝ) ^ #s * (1 - p : ℝ) ^ #t) ^ (Fintype.card V - #s - #t) := by
  classical
  have hcard : #(s ∪ t)ᶜ = Fintype.card V - #s - #t := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hst, Nat.sub_sub]
  rw [← hcard, ← coe_witnessProbability,
    ← binomialRandom_real_setOf_forall_not_isExtensionWitness hst
    (disjoint_compl_left.mono_right Finset.subset_union_left)
    (disjoint_compl_left.mono_right Finset.subset_union_right)]
  exact measureReal_mono (fun G hG z _ hz => hG ⟨z, hz⟩) (measure_ne_top _ _)

/-- Every request witnessing the failure of bounded extension up to `d` is a pair `(s, u \ s)`
with `u` a set of `k ≤ d` vertices and `s ⊆ u` a set of `r ≤ k` of them. -/
private theorem setOf_not_hasExtensionPropertyUpTo_subset [Fintype V] [DecidableEq V] (d : ℕ) :
    {G : SimpleGraph V | ¬ G.HasExtensionPropertyUpTo d} ⊆
      ⋃ k ∈ Finset.range (d + 1), ⋃ r ∈ Finset.range (k + 1),
        ⋃ u ∈ Finset.powersetCard k (Finset.univ : Finset V), ⋃ s ∈ Finset.powersetCard r u,
          {G | ¬ ∃ z, G.IsExtensionWitness s (u \ s) z} := by
  intro G hG
  simp only [Set.mem_ofPred_eq, hasExtensionPropertyUpTo_iff_exists_isExtensionWitness] at hG
  push Not at hG
  obtain ⟨s, t, hst, hcard, hno⟩ := hG
  simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_powersetCard, Set.mem_ofPred_eq,
    exists_prop]
  refine ⟨#s + #t, by omega, #s, by omega, s ∪ t,
    ⟨Finset.subset_univ _, Finset.card_union_of_disjoint hst⟩, s,
    ⟨Finset.subset_union_left, rfl⟩, ?_⟩
  rw [Finset.union_sdiff_cancel_left hst]
  exact fun ⟨z, hz⟩ => hno z hz

/-- **Extension-failure bound.** On a finite vertex type with `n` vertices, `G(V, p)` fails the
bounded extension property up to `d` with probability at most `B_d(n, p)`
(`TauCeti.extensionError`). No relation between `n` and `d` is needed: requests larger than `n`
do not exist and their terms in `B_d(n, p)` vanish. -/
theorem binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le [Fintype V] (d : ℕ) :
    G(V, p).real {G | ¬ G.HasExtensionPropertyUpTo d} ≤
      TauCeti.extensionError d (Fintype.card V) p := by
  classical
  calc G(V, p).real {G | ¬ G.HasExtensionPropertyUpTo d}
      ≤ ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (k + 1),
          ∑ u ∈ Finset.powersetCard k (Finset.univ : Finset V), ∑ s ∈ Finset.powersetCard r u,
            G(V, p).real {G | ¬ ∃ z, G.IsExtensionWitness s (u \ s) z} := by
        refine (measureReal_mono (setOf_not_hasExtensionPropertyUpTo_subset d)
          (measure_ne_top _ _)).trans ?_
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        exact (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun u _ => measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (k + 1),
          ∑ u ∈ Finset.powersetCard k (Finset.univ : Finset V), ∑ s ∈ Finset.powersetCard r u,
            (1 - (p : ℝ) ^ r * (1 - p : ℝ) ^ (k - r)) ^ (Fintype.card V - k) := by
        gcongr with k _ r _ u hu s hs
        rw [Finset.mem_powersetCard] at hu hs
        have hsd : #(u \ s) = k - r := by rw [Finset.card_sdiff_of_subset hs.1, hu.2, hs.2]
        have hrk : r ≤ k := hs.2 ▸ hu.2 ▸ Finset.card_le_card hs.1
        refine (binomialRandom_real_setOf_not_exists_isExtensionWitness_le p
          Finset.disjoint_sdiff).trans_eq ?_
        rw [hsd, hs.2, show Fintype.card V - r - (k - r) = Fintype.card V - k by omega]
    _ = TauCeti.extensionError d (Fintype.card V) p := by
        rw [TauCeti.extensionError_def]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
        -- Each `k`-set `u` has `C(k, r)` subsets `s` of size `r`, and there are `C(n, k)` sets `u`.
        calc _ = ∑ _u ∈ Finset.powersetCard k (Finset.univ : Finset V),
              (k.choose r : ℝ) * (1 - (p : ℝ) ^ r * (1 - p : ℝ) ^ (k - r)) ^ (Fintype.card V - k) :=
              Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_powersetCard.1 hu).2]
          _ = _ := by simp [mul_assoc]

/-- **Summable failure probabilities.** For fixed `0 < p < 1` and budget `d`, the probabilities
that `G(n, p)` fails the bounded extension property up to `d` are summable in `n`. -/
theorem summable_binomialRandom_real_setOf_not_hasExtensionPropertyUpTo (hp₀ : 0 < p)
    (hp₁ : p < 1) (d : ℕ) :
    Summable fun n => G(Fin n, p).real {G | ¬ G.HasExtensionPropertyUpTo d} :=
  (TauCeti.summable_extensionError (coe_pos.2 hp₀) (coe_lt_one.2 hp₁) d).of_nonneg_of_le
    (fun _ => measureReal_nonneg) fun n =>
      (binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le p d).trans_eq
        (by rw [Fintype.card_fin])

/-- **Bounded extension holds asymptotically almost surely.** For fixed `0 < p < 1` and budget
`d`, the probability that `G(n, p)` has the bounded extension property up to `d` tends to `1`. -/
theorem tendsto_binomialRandom_real_setOf_hasExtensionPropertyUpTo (hp₀ : 0 < p) (hp₁ : p < 1)
    (d : ℕ) :
    Filter.Tendsto (fun n => G(Fin n, p).real {G | G.HasExtensionPropertyUpTo d}) Filter.atTop
      (nhds 1) := by
  have h := (summable_binomialRandom_real_setOf_not_hasExtensionPropertyUpTo p hp₀ hp₁ d)
    |>.tendsto_atTop_zero.const_sub 1
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, Set.compl_ofPred]
  simp only [not_not]

end SimpleGraph
