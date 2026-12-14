/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.MeasureTheory.Constructions.UnitInterval.BinaryDigit
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Basic

/-!
# Paley–Walsh tests inside the Haar system

Every finite Paley–Walsh path is a finite cancellative Haar sum on the unit interval.
A deterministic multiplier of its increments becomes a Haar multiplier constant on each
generation. Consequently every uniform bound for finite Haar multipliers bounds the
Paley–Walsh tests with the same constant. This is the lower-bound direction in identifying
the unconditionality constant of the Haar system with the UMD constant.

The unnormalized Haar functions used here equal one on the left child and minus one on
the right child. Paley–Walsh increments use the opposite sign convention; the representing
Haar coefficients absorb that minus sign. The representation is pointwise, including at
the right endpoint of the interval, and requires no completeness assumption.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace TauCeti.unitInterval

/-- The active Haar function of a generation reads the corresponding binary digit,
with the opposite sign convention to a Paley–Walsh increment. -/
theorem haarFun_dyadicNum (k : ℕ) (x : I) :
    haarFun (dyadicNum k x) x = if binaryDigit k x then -1 else 1 := by
  have hn : 0 < dyadicNum k x := (Nat.two_pow_pos k).trans_le (two_pow_le_dyadicNum k x)
  have hdiv := dyadicNum_add_div k 1 x
  simp only [pow_one] at hdiv
  have hmem : x ∈ dyadicCell (dyadicNum (k + 1) x) := mem_dyadicCell_iff.mpr ⟨_, rfl⟩
  have hparity : dyadicNum (k + 1) x % 2 = cellIdx (2 ^ (k + 1)) x % 2 := by
    simp [dyadicNum_def, pow_succ, Nat.add_mod]
  split_ifs with h
  all_goals rw [binaryDigit_eq_true_iff] at h
  · have heq : dyadicNum (k + 1) x = 2 * dyadicNum k x + 1 := by omega
    rw [heq] at hmem
    exact haarFun_eq_neg_one hn hmem
  · have heq : dyadicNum (k + 1) x = 2 * dyadicNum k x := by omega
    rw [heq] at hmem
    exact haarFun_eq_one hn hmem

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem sum_generation (v : (k : ℕ) → (Fin k → Bool) → E)
    (z : ℕ → I) (hz : ∀ n, 0 < n → z n ∈ dyadicCell n) (k : ℕ) (x : I) :
    (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      haarFun n x • -v (Nat.log 2 n) (bitPrefix binaryDigit (Nat.log 2 n) (z n))) =
      paleyWalshIncrement binaryDigit v k x := by
  classical
  have hn : dyadicNum k x ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) :=
    Finset.mem_Ico.mpr ⟨two_pow_le_dyadicNum k x, dyadicNum_lt_two_pow_succ k x⟩
  rw [Finset.sum_eq_single_of_mem (dyadicNum k x) hn ?_]
  · have hpos := (Nat.two_pow_pos k).trans_le (two_pow_le_dyadicNum k x)
    have hp := bitPrefix_binaryDigit_eq_of_mem_dyadicCell (hz _ hpos)
      (mem_dyadicCell_iff.mpr ⟨k, rfl⟩)
    rw [log_dyadicNum] at hp ⊢
    rw [hp, haarFun_dyadicNum, paleyWalshIncrement_apply]
    cases binaryDigit k x <;> simp
  · intro n hn hne
    have hl := Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp hn).1
      (Finset.mem_Ico.mp hn).2
    have hpos := (Nat.two_pow_pos k).trans_le (Finset.mem_Ico.mp hn).1
    have hx : x ∉ dyadicCell n := by
      intro hx
      rw [mem_dyadicCell, hl] at hx
      exact hne hx.symm
    rw [haarFun_eq_zero hpos hx, zero_smul]

variable {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 E]

/-- A Paley–Walsh path on the binary digits is a cancellative Haar sum. One choice of
coefficients works for every horizon and every deterministic scalar multiplier: the
multiplier on a Haar function is the multiplier of its generation. -/
theorem exists_haar_sum_paleyWalshProcess
    (v : (k : ℕ) → (Fin k → Bool) → E) :
    ∃ a : ℕ → E, ∀ (c : ℕ → 𝕜) (N : ℕ) (x : I),
      paleyWalshProcess binaryDigit 0 (fun k e ↦ c k • v k e) N x =
        ∑ n ∈ Finset.Ico 1 (2 ^ N), haarFun n x • (c (Nat.log 2 n) • a n) := by
  classical
  have hex (n : ℕ) : ∃ z : I, 0 < n → z ∈ dyadicCell n := by
    by_cases hn : 0 < n
    · obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero (volume_dyadicCell_ne_zero hn)
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, by simp [hn]⟩
  choose z hz using hex
  refine ⟨fun n ↦ -v (Nat.log 2 n) (bitPrefix binaryDigit (Nat.log 2 n) (z n)), ?_⟩
  intro c N x
  induction N with
  | zero => simp
  | succ N ih =>
    have hgen := sum_generation (fun k e ↦ c k • v k e) z hz N x
    simp only [smul_neg] at hgen ih ⊢
    rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_two_pow) (Nat.pow_le_pow_right
      (by omega : 1 ≤ 2) (Nat.le_succ N)), hgen]
    simpa only [Nat.cast_add, Nat.cast_one, paleyWalshProcess_natCast_add_one,
      paleyWalshIncrement_apply] using
      congrArg (fun y ↦ y + paleyWalshIncrement binaryDigit (fun k e ↦ c k • v k e) N x) ih

end TauCeti.unitInterval

namespace TauCeti.UMD

open TauCeti.unitInterval

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- A common phase-multiplier bound for finite cancellative Haar sums controls all
Paley–Walsh cube tests with exactly the same constant. This direction holds for every
extended exponent and does not require completeness of the fibre. -/
theorem cubeBound_of_haar_multiplier_bound
    (h : ∀ (s : Finset ℕ), (∀ n ∈ s, 0 < n) → ∀ (a : ℕ → E) (c : ℕ → 𝕜),
      (∀ n ∈ s, ‖c n‖ = 1) →
      eLpNorm (fun x : I ↦ ∑ n ∈ s, haarFun n x • (c n • a n)) p volume ≤
        C * eLpNorm (fun x : I ↦ ∑ n ∈ s, haarFun n x • a n) p volume) :
    CubeBound 𝕜 E p C := by
  rw [cubeBound_iff]
  intro N v c hc
  obtain ⟨a, ha⟩ := exists_haar_sum_paleyWalshProcess (𝕜 := 𝕜) v
  have hplain : paleyWalshProcess binaryDigit 0 v N =
      (fun x : I ↦ ∑ n ∈ Finset.Ico 1 (2 ^ N), haarFun n x • a n) := by
    simpa only [one_smul] using funext (ha (fun _ ↦ 1) N)
  have hphase := funext (ha c N)
  have htest := h (Finset.Ico 1 (2 ^ N)) (fun n hn ↦ (Finset.mem_Ico.mp hn).1)
    a (fun n ↦ c (Nat.log 2 n)) (fun n _ ↦ hc _)
  rw [← hplain, ← hphase] at htest
  have hnorm (w : (k : ℕ) → (Fin k → Bool) → E) :=
    eLpNorm_paleyWalshProcess_eq_cube (μ := (volume : Measure I)) (r := binaryDigit)
      (0 : E) w N p (measurable_bitPrefix (fun k ↦ measurable_binaryDigit k)).aemeasurable
      (map_bitPrefix_binaryDigit N)
  rw [hnorm, hnorm] at htest
  exact htest

/-- The optimal UMD cube constant is no larger than any uniform finite cancellative
Haar phase-multiplier bound. -/
theorem beta_le_of_haar_multiplier_bound
    (h : ∀ (s : Finset ℕ), (∀ n ∈ s, 0 < n) → ∀ (a : ℕ → E) (c : ℕ → 𝕜),
      (∀ n ∈ s, ‖c n‖ = 1) →
      eLpNorm (fun x : I ↦ ∑ n ∈ s, haarFun n x • (c n • a n)) p volume ≤
        C * eLpNorm (fun x : I ↦ ∑ n ∈ s, haarFun n x • a n) p volume) :
    beta 𝕜 E p ≤ C :=
  (cubeBound_of_haar_multiplier_bound h).beta_le

end TauCeti.UMD

