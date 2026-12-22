/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.Discrepancy
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.Nets
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases
import TauCeti.Algebra.Order.Floor.Digits

/-!
# Star discrepancy of Halton and Hammersley points

The first `n` Halton points in dimension `s` have star discrepancy `O((log n)^s / n)`.
In positive dimension the Hammersley bound saves a logarithm because cutting the first coordinate
just selects a prefix of a Halton sequence in dimension `s - 1`.

For Halton points we count indices in a fixed residue class modulo an auxiliary modulus
coprime to all the bases still to be processed. A base-`b` elementary interval imposes one
more congruence by `exists_modEq_iff_floor_pow_mul_radicalInverse_eq`. The Chinese remainder
theorem combines these, so each digit of a cut costs at most `b` applications of the
lower-dimensional estimate. Bracketing a closed cut by consecutive grid cuts handles
points on the boundary, including the origin.

The explicit count bounds `abs_card_filter_halton_le` and `abs_card_filter_hammersley_le`
use any depth `m` with `n ≤ 2 ^ m`. Choosing one more than the integer base-two logarithm
gives `starDiscrepancy_halton_le` and `starDiscrepancy_hammersley_le`.

## References

* R. E. Caflisch, Monte Carlo and quasi-Monte Carlo methods, Acta Numerica 7 (1998),
  §5, (5.23).
* J. Dick, F. Y. Kuo and I. H. Sloan, High-dimensional integration: the quasi-Monte Carlo
  way, Acta Numerica 22 (2013), Examples 2.4 and 2.5.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

open NumericalAnalysis

variable {b : ℕ}

/-- An elementary interval of depth `d` picks out a single residue class of indices of
the radical inverse modulo `b ^ d`. -/
theorem exists_modEq_iff_floor_pow_mul_radicalInverse_eq (hb : 2 ≤ b) {d a : ℕ}
    (ha : a < b ^ d) :
    ∃ r : ℕ, ∀ i : ℕ, i ≡ r [MOD b ^ d] ↔ ⌊(b : ℝ) ^ d * radicalInverse b i⌋₊ = a := by
  let f : ℕ → Fin (b ^ d) := fun i ↦
    ⟨⌊(b : ℝ) ^ d * radicalInverse b i⌋₊, floor_pow_mul_radicalInverse_lt hb d i⟩
  have hmod {i j : ℕ} (h : f i = f j) : i ≡ j [MOD b ^ d] :=
    mod_pow_eq_of_floor_pow_mul_radicalInverse_eq (by omega : 0 < b) (congrArg Fin.val h)
  have hinj : Function.Injective (fun i : Fin (b ^ d) ↦ f i) := by
    intro i j hij
    exact Fin.ext ((hmod hij).eq_of_lt_of_lt i.isLt j.isLt)
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨r, hr⟩ := hsurj ⟨a, ha⟩
  refine ⟨r, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hsurj (f i)
  dsimp only at hr hj
  have hji := hmod hj
  have heq : f i = f r ↔ ⌊(b : ℝ) ^ d * radicalInverse b i⌋₊ = a := by
    rw [hr, Fin.ext_iff]
  rw [← heq]
  refine ⟨fun h ↦ ?_, hmod⟩
  have hjr : j = r := Fin.ext ((hji.trans h).eq_of_lt_of_lt j.isLt r.isLt)
  rw [← hjr, hj]

/-- Imposing a digit condition in a fresh base refines the auxiliary residue class. -/
private theorem exists_modEq_iff_modEq_and_floor_radicalInverse_eq {q d a : ℕ}
    (hb : 2 ≤ b) (hc : q.Coprime b) (ha : a < b ^ d) (r : ℕ) :
    ∃ u : ℕ, ∀ i : ℕ, i ≡ u [MOD q * b ^ d] ↔
      i ≡ r [MOD q] ∧ ⌊(b : ℝ) ^ d * radicalInverse b i⌋₊ = a := by
  obtain ⟨v, hv⟩ := exists_modEq_iff_floor_pow_mul_radicalInverse_eq hb ha
  obtain ⟨u, huq, hub⟩ := Nat.chineseRemainder (hc.pow_right d) r v
  refine ⟨u, fun i ↦ ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_right d), ← hv]
  exact and_congr ⟨fun h ↦ h.trans huq, fun h ↦ h.trans huq.symm⟩
    ⟨fun h ↦ h.trans hub, fun h ↦ h.trans hub.symm⟩

/-- Count a prefix of the elementary intervals at depth `m`. Removing its final digit
leaves a coarser prefix and fewer than `b` individual intervals. -/
private theorem abs_card_filter_floor_radicalInverse_lt_le (hb : 0 < b) (T : Finset ℕ)
    {V E : ℝ} (hcell : ∀ d a : ℕ, a < b ^ d →
      |(#{i ∈ T | ⌊(b : ℝ) ^ d * radicalInverse b i⌋₊ = a} : ℝ) - V / b ^ d| ≤ E)
    (m a : ℕ) (ha : a ≤ b ^ m) :
    |(#{i ∈ T | ⌊(b : ℝ) ^ m * radicalInverse b i⌋₊ < a} : ℝ) - V * a / b ^ m| ≤
      ((m : ℝ) * b + 1) * E := by
  have hE := (abs_nonneg _).trans (hcell 0 0 (by simp))
  induction m generalizing a with
  | zero =>
    rw [pow_zero] at ha
    interval_cases a
    · simpa using hE
    · simpa [Nat.lt_one_iff] using hcell 0 0 (by simp)
  | succ m ih =>
    let f (i : ℕ) := ⌊(b : ℝ) ^ (m + 1) * radicalInverse b i⌋₊
    let L (k : ℕ) := (#{i ∈ T | f i < k} : ℝ) - V * k / b ^ (m + 1)
    have hstep (k : ℕ) (hk : k < a) : |L (k + 1) - L k| ≤ E := by
      have hd : Disjoint {i ∈ T | f i < k} {i ∈ T | f i = k} :=
        disjoint_filter.mpr fun _ _ hi ↦ hi.ne
      dsimp only [L]
      simp only [Nat.lt_succ_iff, le_iff_lt_or_eq (α := ℕ), filter_or,
        card_union_of_disjoint hd]
      push_cast
      refine le_of_eq_of_le (congrArg abs ?_) (hcell (m + 1) k (hk.trans_le ha))
      dsimp only [f]
      ring
    have hq : a / b ≤ b ^ m := Nat.div_le_of_le_mul (by rwa [← pow_succ'])
    have hbase : |L (b * (a / b))| ≤ ((m : ℝ) * b + 1) * E := by
      have heq (i : ℕ) : f i < b * (a / b) ↔ ⌊(b : ℝ) ^ m * radicalInverse b i⌋₊ < a / b := by
        rw [floor_pow_mul_eq_floor_pow_succ_mul_div _ hb.ne', Nat.div_lt_iff_lt_mul hb,
          mul_comm]
      dsimp only [L]
      simp_rw [heq]
      push_cast
      refine le_of_eq_of_le ?_ (ih _ hq)
      congr 2
      rw [pow_succ]
      field_simp
    have hsum : |L a - L (b * (a / b))| ≤ (b : ℝ) * E := by
      have h := dist_le_Ico_sum_of_dist_le (f := L) (Nat.mul_div_le a b)
        (d := fun _ ↦ E) fun {k} _ hk ↦ by
          rw [dist_comm, Real.dist_eq]
          exact hstep k hk
      rw [dist_comm, Real.dist_eq, sum_const, Nat.card_Ico, nsmul_eq_mul,
        ← Nat.mod_eq_sub_mul_div] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt a hb).le) hE)
    have h := abs_sub_le (L a) (L (b * (a / b))) 0
    simp only [sub_zero] at h
    refine h.trans ((add_le_add hsum hbase).trans (le_of_eq ?_))
    push_cast
    ring

/-- Pass from elementary intervals to a closed cut. At depth `m` the two bracketing
prefixes differ by at most one unit of expected count. -/
private theorem abs_card_filter_radicalInverse_le (hb : 2 ≤ b) (T : Finset ℕ)
    {V E x : ℝ} (hV : 0 ≤ V) (hE : 1 ≤ E) (hx : x ∈ Set.Icc 0 1)
    (hcell : ∀ d a : ℕ, a < b ^ d →
      |(#{i ∈ T | ⌊(b : ℝ) ^ d * radicalInverse b i⌋₊ = a} : ℝ) - V / b ^ d| ≤ E)
    (m : ℕ) (hm : V ≤ (b : ℝ) ^ m) :
    |(#{i ∈ T | radicalInverse b i ≤ x} : ℝ) - V * x| ≤ ((m : ℝ) * b + 2) * E := by
  let a := ⌊(b : ℝ) ^ m * x⌋₊
  let u := min (a + 1) (b ^ m)
  have hp : 0 < (b : ℝ) ^ m := by positivity
  have ha : (a : ℝ) ≤ (b : ℝ) ^ m * x := Nat.floor_le (mul_nonneg hp.le hx.1)
  have ha' : (a : ℝ) ≤ (b : ℝ) ^ m := ha.trans (mul_le_of_le_one_right hp.le hx.2)
  have hu : (u : ℝ) ≤ a + 1 := by exact_mod_cast min_le_left (a + 1) (b ^ m)
  have hprefix := abs_card_filter_floor_radicalInverse_lt_le (by omega : 0 < b) T hcell m
  have hlow := (abs_le.mp (hprefix a (by exact_mod_cast ha'))).1
  have hhigh := (abs_le.mp (hprefix u (min_le_right _ _))).2
  have hwidth : V / (b : ℝ) ^ m ≤ 1 := (div_le_one hp).mpr hm
  apply abs_le.mpr
  constructor
  · have hc : {i ∈ T | ⌊(b : ℝ) ^ m * radicalInverse b i⌋₊ < a} ⊆
        {i ∈ T | radicalInverse b i ≤ x} := by
      simp only [subset_iff, mem_filter]
      rintro i ⟨hiT, hi⟩
      refine ⟨hiT, ?_⟩
      exact le_of_not_gt fun h ↦ hi.not_ge (Nat.floor_mono (by gcongr))
    have hvol : V * x ≤ V * a / (b : ℝ) ^ m + V / (b : ℝ) ^ m := by
      rw [← add_div, le_div_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one ((b : ℝ) ^ m * x)).le hV]
    linarith [Nat.cast_le (α := ℝ) |>.mpr (card_le_card hc)]
  · have hc : {i ∈ T | radicalInverse b i ≤ x} ⊆
        {i ∈ T | ⌊(b : ℝ) ^ m * radicalInverse b i⌋₊ < u} := by
      simp only [subset_iff, mem_filter]
      rintro i ⟨hiT, hi⟩
      refine ⟨hiT, ?_⟩
      exact lt_min (Nat.lt_succ_of_le (Nat.floor_mono (by gcongr)))
        (floor_pow_mul_radicalInverse_lt hb m i)
    have hvol : V * u / (b : ℝ) ^ m ≤ V * x + V / (b : ℝ) ^ m := by
      rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
      linarith [mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left ha 1)) hV]
    linarith [Nat.cast_le (α := ℝ) |>.mpr (card_le_card hc)]

variable {s n m : ℕ}

open Classical in
/-- Count an anchored box on a subset of the coordinates, restricting indices to one
residue class whose modulus is coprime to the bases on those coordinates. -/
private theorem abs_card_filter_halton_modEq_le (hn : n ≤ 2 ^ m)
    {x : Fin s → ℝ} (hx : x ∈ Set.Icc 0 1) (J : Finset (Fin s)) {q : ℕ} (hq : 0 < q)
    (hcop : ∀ j ∈ J, q.Coprime (Nat.nth Nat.Prime j)) (r : ℕ) :
    |(#{i ∈ range n | i ≡ r [MOD q] ∧ ∀ j ∈ J, halton s i j ≤ x j} : ℝ) -
      n / (q : ℝ) * ∏ j ∈ J, x j| ≤ ∏ j ∈ J, ((m : ℝ) * Nat.nth Nat.Prime j + 2) := by
  induction J using Finset.induction_on generalizing q r with
  | empty =>
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty, mul_one]
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card (hr := hq)]
    have hlt : (n : ℝ) / q < ((n / q : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < q), add_mul, one_mul]
      exact_mod_cast Nat.lt_div_mul_add hq
    have hle : ((n / q : ℕ) : ℝ) ≤ n / (q : ℝ) := Nat.cast_div_le
    split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  | @insert j J hj ih =>
    let b := Nat.nth Nat.Prime j
    have hb : 2 ≤ b := (Nat.prime_nth_prime _).two_le
    have hprod : ∏ k ∈ J, x k ∈ Set.Icc (0 : ℝ) 1 :=
      unitInterval.prod_mem fun k _ ↦ ⟨hx.1 k, hx.2 k⟩
    have hV : n / (q : ℝ) * ∏ k ∈ J, x k ≤ (b : ℝ) ^ m := by
      refine (mul_le_of_le_one_right (by positivity) hprod.2).trans ?_
      refine (div_le_self (by positivity) (by exact_mod_cast hq)).trans ?_
      exact_mod_cast hn.trans (Nat.pow_le_pow_left hb m)
    let T := {i ∈ range n | i ≡ r [MOD q] ∧ ∀ k ∈ J, halton s i k ≤ x k}
    have hE : 1 ≤ ∏ k ∈ J, ((m : ℝ) * Nat.nth Nat.Prime k + 2) :=
      one_le_prod₀ fun k _ ↦ le_add_of_nonneg_of_le (by positivity) one_le_two
    suffices h : |(#{i ∈ T | radicalInverse b i ≤ x j} : ℝ) -
        n / (q : ℝ) * (∏ k ∈ J, x k) * x j| ≤ ((m : ℝ) * b + 2) *
          ∏ k ∈ J, ((m : ℝ) * Nat.nth Nat.Prime k + 2) by
      rw [prod_insert hj, prod_insert hj, mul_comm (x j), ← mul_assoc]
      simpa only [T, filter_filter, forall_mem_insert, halton_apply, b, and_assoc, and_left_comm,
        and_comm] using h
    refine abs_card_filter_radicalInverse_le hb T (mul_nonneg (by positivity) hprod.1)
      hE (x := x j) ⟨hx.1 j, hx.2 j⟩ ?_ m hV
    intro d a ha
    obtain ⟨u, hiff⟩ := exists_modEq_iff_modEq_and_floor_radicalInverse_eq hb
      (hcop j (mem_insert_self _ _)) ha r
    have hrest (k : Fin s) (hk : k ∈ J) : (q * b ^ d).Coprime (Nat.nth Nat.Prime k) := by
      refine Nat.coprime_mul_iff_left.mpr ⟨hcop k (mem_insert_of_mem hk), ?_⟩
      apply Nat.Coprime.pow_left
      apply (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mpr
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne
        (Fin.val_injective.ne (ne_of_mem_of_not_mem hk hj).symm)
    have h := ih (by positivity : 0 < q * b ^ d) hrest u
    push_cast at h
    rw [div_mul_eq_div_div, div_mul_eq_mul_div] at h
    simpa only [T, filter_filter, hiff, and_assoc, and_left_comm, and_comm] using h

open Classical in
/-- For any prefix of at most `2 ^ m` Halton points the count in a closed anchored box
differs from its expected count by at most `∏ j, (m * pⱼ + 2)`, where `pⱼ` is the base
of coordinate `j`. -/
theorem abs_card_filter_halton_le (hn : n ≤ 2 ^ m) {x : Fin s → ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(#{i ∈ range n | halton s i ∈ Set.Icc 0 x} : ℝ) - n * ∏ j, x j| ≤
      ∏ j : Fin s, ((m : ℝ) * Nat.nth Nat.Prime j + 2) := by
  have h0 (i : ℕ) : 0 ≤ halton s i := fun j ↦ (halton_mem_Ico s i j).1
  simpa [Set.mem_Icc, h0, Pi.le_def, Nat.modEq_one] using
    abs_card_filter_halton_modEq_le hn hx univ (q := 1) one_pos
      (fun _ _ ↦ Nat.coprime_one_left _) 0

/-- Convert the depth-dependent error into a logarithmic bound uniform over prefixes.
The same bound absorbs one unit of rounding error in the Hammersley construction. -/
private theorem exists_halton_prod_le (s : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (∏ j : Fin s, (((Nat.log 2 n : ℝ) + 1) * Nat.nth Nat.Prime j + 2)) ≤
        C * Real.log n ^ s := by
  refine ⟨∏ j : Fin s, (2 * (Nat.nth Nat.Prime j : ℝ) + 2) / Real.log 2, fun n hn ↦ ?_⟩
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : 1 ≤ Real.log n / Real.log 2 :=
    (one_le_div h2).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hm : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb n 2
  have heq : Real.log n ^ s = ∏ _ : Fin s, Real.log n := by simp
  rw [heq, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro j _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add hm hlog)
    (Nat.cast_nonneg (α := ℝ) (Nat.nth Nat.Prime j))]

/-- **Star discrepancy of the Halton sequence** (Caflisch, (5.23)). In dimension `s`
the first `n ≥ 2` points have star discrepancy at most `C(s) (log n)^s / n`. -/
theorem starDiscrepancy_halton_le (s : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      starDiscrepancy (fun i : Fin n ↦ halton s i) ≤
        ENNReal.ofReal (C * Real.log n ^ s / n) := by
  classical
  obtain ⟨C, hC⟩ := exists_halton_prod_le s
  refine ⟨C, fun n hn ↦ starDiscrepancy_le _ fun x hx ↦ ENNReal.ofReal_mono ?_⟩
  have hn' : (0 : ℝ) < n := by positivity
  rw [localDiscrepancy_eq_card_div_sub_prod, div_sub' hn'.ne', abs_div, abs_of_pos hn']
  refine div_le_div_of_nonneg_right (le_trans ?_ (hC n hn)) hn'.le
  have h := abs_card_filter_halton_le (Nat.lt_pow_succ_log_self one_lt_two n).le hx
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map] at h
  simpa only [Nat.cast_succ, Function.comp_apply, Fin.valEmbedding_apply] using h

open Classical in
/-- A closed cut on the first Hammersley coordinate selects a prefix of the Halton
sequence. The endpoint `1` selects the whole sample. -/
theorem card_filter_hammersley_eq {x : Fin (s + 1) → ℝ} (hx : 0 ≤ x 0) (n : ℕ) :
    #{i | hammersley (s + 1) n i ∈ Set.Icc 0 x} =
      #{i ∈ range (min n (⌊x 0 * n⌋₊ + 1)) | halton s i ∈ Set.Icc 0 (fun j ↦ x j.succ)} := by
  have hiff (i : Fin n) : hammersley (s + 1) n i ∈ Set.Icc 0 x ↔
      (i : ℕ) ∈ range (min n (⌊x 0 * n⌋₊ + 1)) ∧
        halton s i ∈ Set.Icc 0 (fun j ↦ x j.succ) := by
    have h0 : 0 ≤ hammersley (s + 1) n i := fun j ↦ (hammersley_mem_Ico _ _ i j).1
    have h0' : 0 ≤ halton s i := fun j ↦ (halton_mem_Ico _ _ j).1
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
    rw [Set.mem_Icc, and_iff_right h0, mem_range, lt_min_iff, and_iff_right i.isLt,
      Nat.lt_succ_iff, Nat.le_floor_iff (by positivity), Set.mem_Icc, and_iff_right h0',
      Pi.le_def, Fin.forall_fin_succ]
    rw [hammersley_apply_of_val_eq_zero i rfl, div_le_iff₀ hn]
    simp [Pi.le_def]
  refine card_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · simpa only [mem_filter, mem_univ, true_and] using fun i ↦ (hiff i).mp
  · intro i hi
    have hi' := mem_filter.mp hi
    have hin := (lt_min_iff.mp (mem_range.mp hi'.1)).1
    exact ⟨⟨i, hin⟩, mem_filter.mpr ⟨mem_univ _, (hiff _).mpr hi'⟩, rfl⟩

open Classical in
/-- The Hammersley count costs at most one extra unit beyond the Halton prefix estimate. -/
theorem abs_card_filter_hammersley_le (hn : n ≤ 2 ^ m)
    {x : Fin (s + 1) → ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(#{i | hammersley (s + 1) n i ∈ Set.Icc 0 x} : ℝ) - n * ∏ j, x j| ≤
      (∏ j : Fin s, ((m : ℝ) * Nat.nth Nat.Prime j + 2)) + 1 := by
  let k := min n (⌊x 0 * n⌋₊ + 1)
  let y (j : Fin s) := x j.succ
  have hy : y ∈ Set.Icc 0 1 := ⟨fun j ↦ hx.1 j.succ, fun j ↦ hx.2 j.succ⟩
  have hv : ∏ j, y j ∈ Set.Icc (0 : ℝ) 1 :=
    unitInterval.prod_mem fun j _ ↦ ⟨hy.1 j, hy.2 j⟩
  have hk : |(k : ℝ) - x 0 * n| ≤ 1 := by
    have hxn : x 0 * n ≤ n := mul_le_of_le_one_left (by positivity) (hx.2 0)
    have h0 : 0 ≤ x 0 * n := mul_nonneg (hx.1 0) (by positivity)
    simp only [k, Nat.cast_min, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_min hxn (Nat.lt_floor_add_one _).le))]
    linarith [min_le_right (n : ℝ) (⌊x 0 * n⌋₊ + (1 : ℝ)), Nat.floor_le h0]
  rw [card_filter_hammersley_eq (hx.1 0), Fin.prod_univ_succ, ← mul_assoc, mul_comm (n : ℝ)]
  refine (abs_sub_le _ ((k : ℝ) * ∏ j, y j) _).trans
    (add_le_add (abs_card_filter_halton_le ((min_le_left _ _).trans hn) hy) ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg hv.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hk

/-- **Star discrepancy of the Hammersley point set** (Dick–Kuo–Sloan, Example 2.5).
In dimension `s` its star discrepancy is at most `C(s) (log n)^(s - 1) / n` for `n ≥ 2`. -/
theorem starDiscrepancy_hammersley_le (s : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      starDiscrepancy (hammersley s n) ≤ ENNReal.ofReal (C * Real.log n ^ (s - 1) / n) := by
  classical
  cases s with
  | zero =>
    have heq (n : ℕ) : hammersley 0 n = fun i : Fin n ↦ halton 0 i := Subsingleton.elim _ _
    simp_rw [heq]
    exact starDiscrepancy_halton_le 0
  | succ s =>
    obtain ⟨C, hC⟩ := exists_halton_prod_le s
    refine ⟨2 * C, fun n hn ↦ starDiscrepancy_le _ fun x hx ↦ ENNReal.ofReal_mono ?_⟩
    have hn' : (0 : ℝ) < n := by positivity
    rw [localDiscrepancy_eq_card_div_sub_prod, div_sub' hn'.ne', abs_div, abs_of_pos hn',
      Nat.add_sub_cancel, mul_assoc, two_mul]
    have h := abs_card_filter_hammersley_le (Nat.lt_pow_succ_log_self one_lt_two n).le hx
    simp only [Nat.cast_succ] at h
    have h1 : 1 ≤ C * Real.log n ^ s :=
      le_trans (one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_of_le (by positivity) one_le_two)
        (hC n hn)
    exact div_le_div_of_nonneg_right (h.trans (add_le_add (hC n hn) h1)) hn'.le

end TauCeti
