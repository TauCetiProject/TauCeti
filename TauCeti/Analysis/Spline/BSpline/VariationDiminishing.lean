/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.SignVariations
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Order.Fin.Tuple
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Spline.BSpline.KnotInsertion
import TauCeti.Data.List.SignVariations.ConvexCombination
import TauCeti.Data.List.SignVariations.Filling

/-!
# The variation-diminishing property of B-spline expansions

For a nondecreasing knot sequence `t`, coefficients `c₀, …, c_{n-1}` and strictly increasing sites
`τ 0 < ⋯ < τ (q - 1)`, the values of the spline `s = ∑_{i<n} cᵢ N_{i,k}` at the sites change sign
no more often than the coefficients:
`S⁻(s(τ 0), …, s(τ (q - 1))) ≤ S⁻(c₀, …, c_{n-1})`,
where `S⁻` is the number of sign changes after deleting the zero entries (`List.signVariations`).
In particular `s` changes sign at most `n - 1` times on any increasing sites.

In its strong form, an alternation `(-1)ʳ s(τ r) > 0` of the spline at the sites is carried by
coefficients: there are indices `ι 0 < ⋯ < ι (q - 1)` with `(-1)ʳ c_{ι r} > 0` and
`N_{ι r, k}(τ r) > 0`. Applied to `s - d` at two sites, with the partition of unity, this shows
that nondecreasing coefficients give a spline that is nondecreasing on `[t k, t n)`.

The proofs insert knots (`TauCeti.insertKnot`). Each insertion writes `s` in the B-splines of the
refined knots with coefficients that are convex combinations of neighbouring old ones
(`TauCeti.sum_mul_bSpline_eq_sum_insertKnot`), which do not have more sign changes
(`List.signVariations_convexCombination_le`); a refined coefficient of a given sign comes from an
old coefficient of that sign at the same index or the one before, whose B-spline is positive
wherever the refined one is (`TauCeti.bSpline_eq_boehm`). For each pair of sites `τ r < τ s` whose
later site `τ s` lies inside the knots, the proof inserts `τ s` as a knot `k + 1` times (sites
outside the knots give the value `0`). Afterwards `k + 1` knots lie in `(τ r, τ s]`, so no B-spline
of degree `k` is positive at two sites. Then every nonzero value of `s` at a site has the sign of a
coefficient whose B-spline is positive there, and these coefficients occur at increasing indices.

## Main results

* `TauCeti.signVariations_bSpline_sum_le`: the variation-diminishing property.
* `TauCeti.signVariations_bSpline_sum_le_sub_one`: the values of a spline with `n` coefficients
  change sign at most `n - 1` times.
* `Monotone.exists_strictMono_coeff_of_alternating`: the strong form, an alternation of the spline
  at increasing sites is carried by coefficients at increasing indices whose B-splines are
  positive at those sites.
* `Monotone.monotoneOn_bSpline_sum`: nondecreasing coefficients give a nondecreasing spline on
  `[t k, t n)`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  Theorem 10.1 and Corollary 10.2, p. 164.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.76, p. 178, Theorem 4.77, p. 179, and Exercises 4.74–4.75, pp. 177–178.
-/

public section

open Finset Set

namespace TauCeti

variable {t : ℕ → ℝ} {k q : ℕ} {τ : Fin q → ℝ}

/-- The variation-diminishing property for the knots `t`, the degree `k` and the sites `τ`, for
every number of coefficients. -/
private def VarDim (t : ℕ → ℝ) (k : ℕ) (τ : Fin q → ℝ) : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℝ),
    (List.ofFn fun r : Fin q ↦ ∑ j ∈ range n, c j * bSpline t k j (τ r)).signVariations ≤
      (List.ofFn fun j : Fin n ↦ c j).signVariations

/-- Knot insertion: the variation-diminishing property on the refined knots gives it on the
coarse knots, since the refined coefficients have no more sign variations. -/
private theorem varDim_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (h : VarDim (insertKnot t l u) k τ) : VarDim t k τ := by
  intro n c
  simp only [sum_mul_bSpline_eq_sum_insertKnot ht k l hu n c]
  exact (h (n + 1) _).trans (List.signVariations_convexCombination_le n c _
    fun j _ ↦ boehmWeight_mem_Icc ht k l (Ico_subset_Icc_self hu) j)

/-- If between any two sites `τ r < τ s`, the second of which lies inside the knots, there are
`k + 1` knots, then no B-spline of degree `k` is positive at two sites. Hence every nonzero value
of a spline at a site is carried by a coefficient of its sign whose B-spline is positive at the
site, and these coefficients occur at increasing indices. -/
private theorem exists_strictMonoOn_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s)
    (n : ℕ) (c : ℕ → ℝ) :
    ∃ ι : Fin q → ℕ,
      (∀ r, ∑ j ∈ range n, c j * bSpline t k j (τ r) ≠ 0 → ι r < n ∧
        0 < bSpline t k (ι r) (τ r) ∧
        SignType.sign (c (ι r)) = SignType.sign (∑ j ∈ range n, c j * bSpline t k j (τ r))) ∧
      StrictMonoOn ι {r | ∑ j ∈ range n, c j * bSpline t k j (τ r) ≠ 0} := by
  set v : Fin q → ℝ := fun r ↦ ∑ j ∈ range n, c j * bSpline t k j (τ r)
  -- A nonzero value comes from a coefficient of its sign whose B-spline is positive at the site.
  have hex : ∀ r, ∃ j, v r ≠ 0 → j < n ∧ 0 < bSpline t k j (τ r) ∧
      SignType.sign (c j) = SignType.sign (v r) := by
    intro r
    by_cases hr : v r = 0
    · exact ⟨0, fun h ↦ (h hr).elim⟩
    obtain ⟨j, hj, hb, hs⟩ :=
      exists_pos_sign_eq_of_sum_mul_ne_zero (fun j _ ↦ bSpline_nonneg ht k j (τ r)) hr
    exact ⟨j, fun _ ↦ ⟨mem_range.1 hj, hb, hs⟩⟩
  choose ι hι using hex
  refine ⟨ι, hι, ?_⟩
  -- A positive B-spline at a site has the site in its support.
  have hsupp : ∀ r, v r ≠ 0 → τ r ∈ Ico (t (ι r)) (t (ι r + k + 1)) := fun r hr ↦ by
    by_contra h
    exact (hι r hr).2.1.ne' (bSpline_eq_zero_of_notMem ht k (ι r) h)
  intro r hr s hs hrs
  by_contra hle
  replace hle : ι s ≤ ι r := not_lt.1 hle
  have hr' := hsupp r hr
  have hs' := hsupp s hs
  -- Both sites lie in the support of the B-spline `ι s`, between `k + 1` knots: impossible.
  obtain ⟨m, hm, hmk⟩ := hk r s hrs ((ht (Nat.zero_le _)).trans hs'.1) ⟨_, hs'.2⟩
  have hrm : ι s < m := by
    by_contra h
    exact (hm.trans_le (ht (not_lt.1 h))).not_ge ((ht hle).trans hr'.1)
  exact (hs'.2.trans_le' (hmk.trans' (ht (by omega)))).not_ge le_rfl

/-- If between any two sites `τ r < τ s`, the second of which lies inside the knots, there are
`k + 1` knots, then the variation-diminishing property holds. -/
private theorem varDim_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s) :
    VarDim t k τ := by
  intro n c
  obtain ⟨ι, hι, hmono⟩ := exists_strictMonoOn_of_knotsIn ht hk n c
  exact List.signVariations_ofFn_le_of_strictMonoOn (ι := ι)
    (fun r hr ↦ ⟨by simpa using (hι r hr).1, by simp [(hι r hr).2.2]⟩) hmono

/-- The strong form of the variation-diminishing property for the knots `t`, the degree `k` and
the sites `τ`, for every number of coefficients: an alternation of a spline at the sites is
carried by coefficients at increasing indices with the same signs, whose B-splines are positive at
the sites. -/
private def AltCoeffs (t : ℕ → ℝ) (k : ℕ) (τ : Fin q → ℝ) : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℝ),
    (∀ r : Fin q, 0 < (-1) ^ (r : ℕ) * ∑ j ∈ range n, c j * bSpline t k j (τ r)) →
    ∃ ι : Fin q → ℕ, StrictMono ι ∧
      ∀ r, ι r < n ∧ 0 < (-1) ^ (r : ℕ) * c (ι r) ∧ 0 < bSpline t k (ι r) (τ r)

/-- If between any two sites `τ r < τ s`, the second of which lies inside the knots, there are
`k + 1` knots, then the strong form of the variation-diminishing property holds. -/
private theorem altCoeffs_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s) :
    AltCoeffs t k τ := by
  intro n c halt
  obtain ⟨ι, hι, hmono⟩ := exists_strictMonoOn_of_knotsIn ht hk n c
  have hne : ∀ r, ∑ j ∈ range n, c j * bSpline t k j (τ r) ≠ 0 := fun r h ↦ by
    simpa [h] using halt r
  refine ⟨ι, fun r s hrs ↦ hmono (hne r) (hne s) hrs, fun r ↦ ?_⟩
  obtain ⟨hn, hb, hs⟩ := hι r (hne r)
  refine ⟨hn, ?_, hb⟩
  rw [← sign_eq_one_iff, sign_mul, hs, ← sign_mul, sign_eq_one_iff]
  exact halt r

/-- One step of the transfer of the strong form across knot insertion: a refined coefficient of
a given sign at index `j` is a convex combination of the coarse coefficients at `j` and `j - 1`,
one of which has that sign with a positive weight; by Boehm's formula the coarse B-spline of that
coefficient is positive wherever the refined B-spline `j` is. -/
private theorem exists_coeff_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) {n j : ℕ} (hj : j < n + 1) {c : ℕ → ℝ} {e x : ℝ}
    (hc : 0 < e * (boehmWeight t k l u j * (if j < n then c j else 0) +
      (1 - boehmWeight t k l u j) * (if j = 0 then 0 else c (j - 1))))
    (hb : 0 < bSpline (insertKnot t l u) k j x) :
    ∃ i, (i = j ∨ i + 1 = j) ∧ i < n ∧ 0 < e * c i ∧ 0 < bSpline t k i x := by
  obtain ⟨hω, hN⟩ := bSpline_eq_boehm ht k l hu
  have ht' := monotone_insertKnot ht (Ico_subset_Icc_self hu)
  set ω := boehmWeight t k l u
  have hsplit : e * (ω j * (if j < n then c j else 0) +
      (1 - ω j) * (if j = 0 then 0 else c (j - 1))) =
      ω j * (e * if j < n then c j else 0) +
        (1 - ω j) * (e * if j = 0 then 0 else c (j - 1)) := by ring
  rw [hsplit] at hc
  by_cases h₁ : 0 < ω j * (e * if j < n then c j else 0)
  · -- The coarse coefficient `j` has the sign, with the weight `ω j > 0`.
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₁ with ⟨hωj, hcj⟩ | ⟨hωj, -⟩
    · split_ifs at hcj with hjn
      · refine ⟨j, .inl rfl, hjn, hcj, ?_⟩
        rw [hN j x]
        have := mul_nonneg (sub_nonneg.2 (hω (j + 1)).2) (bSpline_nonneg ht' k (j + 1) x)
        nlinarith
      · simp at hcj
    · exact absurd (hω j).1 hωj.not_ge
  · -- Otherwise the coarse coefficient `j - 1` has the sign, with the weight `1 - ω j > 0`.
    have h₂ : 0 < (1 - ω j) * (e * if j = 0 then 0 else c (j - 1)) := by linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₂ with ⟨hωj, hcj⟩ | ⟨hωj, -⟩
    · split_ifs at hcj with hj0
      · simp at hcj
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero hj0)
        refine ⟨i, .inr rfl, by omega, by simpa using hcj, ?_⟩
        rw [hN i x]
        have := mul_nonneg (hω i).1 (bSpline_nonneg ht' k i x)
        nlinarith
    · linarith [(hω j).2]

/-- Knot insertion: the strong form of the variation-diminishing property on the refined knots
gives it on the coarse knots. Each index of the refined knots is replaced by itself or its
predecessor; two consecutive sites cannot receive the same index, since their coefficients have
opposite signs. -/
private theorem altCoeffs_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (h : AltCoeffs (insertKnot t l u) k τ) :
    AltCoeffs t k τ := by
  intro n c halt
  simp only [sum_mul_bSpline_eq_sum_insertKnot ht k l hu n c] at halt
  obtain ⟨ι', hι', hι'pos⟩ := h (n + 1) _ halt
  have hex (r : Fin q) : ∃ i, (i = ι' r ∨ i + 1 = ι' r) ∧ i < n ∧
      0 < (-1) ^ (r : ℕ) * c i ∧ 0 < bSpline t k i (τ r) :=
    exists_coeff_of_insertKnot ht hu (hι'pos r).1 (hι'pos r).2.1 (hι'pos r).2.2
  choose ι hι using hex
  refine ⟨ι, (strictMono_iff_forall_covBy ι).2 fun r s hrs ↦ ?_, fun r ↦ (hι r).2⟩
  -- Consecutive sites: the same index would carry coefficients of opposite signs.
  have hsr := (Nat.covBy_iff_add_one_eq.mp hrs.coe_fin).symm
  have hr := (hι r).1
  have hs := (hι s).1
  have hrs' := hι' hrs.lt
  refine lt_of_le_of_ne (by omega) fun hrs'' ↦ ?_
  have h₁ := (hι r).2.2.1
  have h₂ := (hι s).2.2.1
  rw [hsr, pow_succ, ← hrs''] at h₂
  linarith

/-- **Variation diminution** (Schoenberg). For a nondecreasing knot sequence and strictly
increasing sites `τ 0 < ⋯ < τ (q - 1)`, the values of the spline `∑_{i<n} c_i N_{i,k}` at the
sites change sign no more often than the coefficients `c`. -/
theorem signVariations_bSpline_sum_le (ht : Monotone t) (k n : ℕ) (c : Fin n → ℝ)
    (hτ : StrictMono τ) :
    (List.ofFn fun r : Fin q ↦ ∑ i : Fin n, c i * bSpline t k i (τ r)).signVariations ≤
      (List.ofFn c).signVariations := by
  have hvar : VarDim t k τ := insertKnot_induction k hτ
    (fun _ _ _ ht hu ↦ varDim_of_insertKnot ht hu) (fun _ ↦ varDim_of_knotsIn) ht
  let c' : ℕ → ℝ := fun j ↦ if h : j < n then c ⟨j, h⟩ else 0
  convert hvar n c' using 3
  · funext r
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ c' j * bSpline t k j (τ r))]
    simp [c']
  · simp [c']

/-- **Zeros of a spline.** The values of a spline `∑_{i<n} c_i N_{i,k}` at strictly increasing
sites change sign at most `n - 1` times. -/
theorem signVariations_bSpline_sum_le_sub_one (ht : Monotone t) (k n : ℕ) (c : Fin n → ℝ)
    (hτ : StrictMono τ) :
    (List.ofFn fun r : Fin q ↦ ∑ i : Fin n, c i * bSpline t k i (τ r)).signVariations ≤
      n - 1 :=
  (signVariations_bSpline_sum_le ht k n c hτ).trans
    (by simpa using (List.ofFn c).signVariations_le_length_sub_one)

/-- **Strong variation diminution** (Schoenberg; Karlin). If a spline `∑_{i<n} c_i N_{i,k}` on
nondecreasing knots alternates in sign at strictly increasing sites `τ 0 < ⋯ < τ (q - 1)`, starting
positive, then increasing indices `ι 0 < ⋯ < ι (q - 1)` carry coefficients with the same
alternating signs, and the B-spline `ι r` is positive at `τ r`. An alternation starting negative is
the case of `-c`. -/
theorem _root_.Monotone.exists_strictMono_coeff_of_alternating (ht : Monotone t) (k n : ℕ)
    (c : Fin n → ℝ) (hτ : StrictMono τ)
    (halt : ∀ r : Fin q, 0 < (-1) ^ (r : ℕ) * ∑ i : Fin n, c i * bSpline t k i (τ r)) :
    ∃ ι : Fin q → Fin n, StrictMono ι ∧
      ∀ r : Fin q, 0 < (-1) ^ (r : ℕ) * c (ι r) ∧ 0 < bSpline t k (ι r) (τ r) := by
  have halt' : AltCoeffs t k τ := insertKnot_induction k hτ
    (fun _ _ _ ht hu ↦ altCoeffs_of_insertKnot ht hu) (fun _ ↦ altCoeffs_of_knotsIn) ht
  let c' : ℕ → ℝ := fun j ↦ if h : j < n then c ⟨j, h⟩ else 0
  obtain ⟨ι, hι, hι'⟩ := halt' n c' fun r ↦ by
    convert halt r using 2
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ c' j * bSpline t k j (τ r))]
    simp [c']
  refine ⟨fun r ↦ ⟨ι r, (hι' r).1⟩, fun r s hrs ↦ hι hrs, fun r ↦ ?_⟩
  obtain ⟨hn, hc, hb⟩ := hι' r
  simp only [c', hn, dite_true] at hc
  exact ⟨hc, hb⟩

/-- **Shape preservation.** Nondecreasing coefficients `c 0 ≤ ⋯ ≤ c (n - 1)` give a spline
`∑_{i<n} c_i N_{i,k}` that is nondecreasing on `[t k, t n)`. -/
theorem _root_.Monotone.monotoneOn_bSpline_sum (ht : Monotone t) (k n : ℕ) {c : ℕ → ℝ}
    (hc : MonotoneOn c (Set.Iio n)) :
    MonotoneOn (fun x ↦ ∑ i ∈ range n, c i * bSpline t k i x) (Ico (t k) (t n)) := by
  set s := fun x ↦ ∑ i ∈ range n, c i * bSpline t k i x
  intro x hx y hy hxy
  by_contra hlt
  replace hlt : s y < s x := not_le.1 hlt
  replace hxy : x < y := hxy.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlt)
  -- By the partition of unity, `s - d` is a spline with coefficients `c i - d`, and it changes
  -- sign from `x` to `y` for a value `d` strictly between `s y` and `s x`.
  set d := (s x + s y) / 2
  have hsub (z : ℝ) (hz : z ∈ Ico (t k) (t n)) :
      ∑ i : Fin n, (c i - d) * bSpline t k i z = s z - d := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (c i - d) * bSpline t k i z)]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_bSpline_eq_one ht hz, mul_one, s]
  obtain ⟨ι, hι, hι'⟩ := ht.exists_strictMono_coeff_of_alternating k n (fun i ↦ c i - d)
    (τ := ![x, y]) (strictMono_vecEmpty.vecCons hxy)
    (Fin.forall_fin_two.2
      ⟨by norm_num [hsub x hx, d]; linarith, by norm_num [hsub y hy, d]; linarith⟩)
  have h₀ := (hι' 0).1
  have h₁ := (hι' 1).1
  norm_num at h₀ h₁
  have := hc (mem_Iio.2 (ι 0).isLt) (mem_Iio.2 (ι 1).isLt) (hι (show (0 : Fin 2) < 1 by decide)).le
  linarith

end TauCeti
