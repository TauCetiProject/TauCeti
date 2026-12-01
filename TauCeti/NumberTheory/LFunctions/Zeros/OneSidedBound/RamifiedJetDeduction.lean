/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.ThetaLift.JetColumnBlocks
public import TauCeti.NumberTheory.ThetaLift.Direction.Congruences
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# The zero-exponent deduction at the ramified prime

At exponent zero the signed partner of a place is its negative. The two places cannot both
have long rows, nor can they both carry the large cutoff weight. In the two minima of the
jet deduction one can therefore use an ordinary column count and a short ordinary box count,
respectively. This controls the extra term, with valuation factor `1/2`, at the ramified prime.

The estimates correspond to `New.Data.min_longRow_add_lowColumns_add_min_lowBoxes_le` and the
ramified correction in `New.Data.sub_le_predictedDivisibility` in
[`New/UpperBound/Divisibility/JetExponent.lean`][jet-exponent] of lsernau/grh-lean.

[jet-exponent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/JetExponent.lean
-/

public section

open Finset Real

namespace TauCeti.OneSidedBound.AdmissibleData

open ThetaLift

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}

/-- The distinguished and ordinary column counts at a cyclotomic place label. -/
noncomputable def jetColumns (D : AdmissibleData P vacuumBound x) (j : ℕ)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : Option (Fin (j + 1)) → ℕ :=
  let r := (3 : ℕ) ^ D.e'
  jetColumnCount (r + 1 - 2 ^ D.e) (5 * r + 1)
    (if ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 then x * D.b else 0)
    (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) (r ^ 8)

/-- The distinguished block has long-row multiplicity at class-one places and is empty
elsewhere. The admissible initial rank is greater than one, so ordinary blocks do not
contribute any height-one columns. -/
@[simp] theorem jetColumns_none (D : AdmissibleData P vacuumBound x) (j : ℕ)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.jetColumns j τ none =
      if ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 then x * D.b else 0 := by
  have hm := D.chainLength_le_cutoff
  have hx : 1 < x := (show 1 < (2 : ℕ) ^ D.e by
    simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < 2) D.e_pos).trans_le hm
  have hxr : x < (3 : ℕ) ^ D.e' := (show x < x ^ 5 by
    simpa only [pow_one] using Nat.pow_lt_pow_right hx (by decide : 1 < 5)).trans_le D.rank_mem.1
  have hk : 1 < (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e := by omega
  rw [jetColumns, jetColumnCount_none, ite_eq_left (by omega)]

/-- The ordinary blocks use the two-cutoff weight. -/
theorem jetColumns_some (D : AdmissibleData P vacuumBound x) {j : ℕ}
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) (i : Fin (j + 1)) :
    let r := (3 : ℕ) ^ D.e'
    D.jetColumns j τ (some i) = jetColumnCount (r + 1 - 2 ^ D.e) (5 * r + 1) 0
      (if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁) (r ^ 8) (some i) := by
  simp only [jetColumns, jetColumnCount_some]

private theorem two_mul_d_mul_chainLength_le (D : AdmissibleData P vacuumBound x) :
    2 * P.d * 2 ^ D.e ≤ x := by
  have hd : (P.d : ℝ) ≤ log D.b := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (P.max_le_constantBound vacuumBound))).trans
    (P.constantBound_le_log vacuumBound D.constant_le)
  have hlog := D.sixty_four_le_log_b
  have hs : 4 * log D.b ≤ √(x : ℝ) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (sqrt_nonneg _)
    rw [sq_sqrt (Nat.cast_nonneg x)]
    calc
      _ ≤ log D.b ^ 4 := by
        calc
          _ = 16 * log D.b ^ 2 := by ring
          _ ≤ log D.b ^ 2 * log D.b ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hlog]) (sq_nonneg _)
          _ = _ := by ring
      _ ≤ _ := (pow_le_pow_right₀ (by linarith) (by decide : 4 ≤ 100)).trans D.log_b_pow_le
  exact_mod_cast (calc
    (2 : ℝ) * P.d * 2 ^ D.e ≤ 2 * log D.b * (2 * √(x : ℝ)) := by
      gcongr
      exact D.length_mem.2
    _ = (4 * log D.b) * √(x : ℝ) := by ring
    _ ≤ √(x : ℝ) ^ 2 := by rw [sq]; gcongr
    _ = x := sq_sqrt (Nat.cast_nonneg x))

private theorem jetColumnSlack_le (D : AdmissibleData P vacuumBound x) {j : ℕ}
    (hj : j ≤ x) : (2 * j + 3) * ((3 : ℕ) ^ D.e') ^ 8 ≤ D.x₁ := by
  have hx : 3 ≤ x := by
    have hL : 1 ≤ log D.b := by linarith [D.sixty_four_le_log_b]
    have hpow := pow_le_pow_right₀ hL (by decide : 1 ≤ 100)
    rw [pow_one] at hpow
    have := hpow.trans D.log_b_pow_le
    exact_mod_cast (show (3 : ℝ) ≤ x by linarith [D.sixty_four_le_log_b])
  calc
    _ ≤ (3 * x) * (3 * x ^ 5) ^ 8 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left D.rank_mem.2 8)
    _ = 3 ^ 9 * x ^ 41 := by ring
    _ ≤ x ^ 9 * x ^ 41 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx 9)
    _ = x ^ 50 := by rw [← pow_add]
    _ ≤ x ^ (10 ^ 6) := pow_le_pow_right₀ (by omega) (by decide)
    _ ≤ _ := D.pow_x_le_x₁

private theorem rank_mul_cutoff_le_secondCutoff (D : AdmissibleData P vacuumBound x) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) :
    let r := (3 : ℕ) ^ D.e'
    x * (r + 1 - 2 ^ D.e + j * (5 * r + 1)) ≤ D.x₁ := by
  intro r
  let m := (2 : ℕ) ^ D.e
  have hL : 1 ≤ log D.b := by linarith [D.sixty_four_le_log_b]
  have h₄ : (64 : ℝ) ^ 4 ≤ x := (pow_le_pow_left₀ (by norm_num) D.sixty_four_le_log_b 4).trans
    ((pow_le_pow_right₀ hL (by decide : 4 ≤ 100)).trans D.log_b_pow_le)
  have hx : (1 : ℝ) ≤ x := by linarith
  have hexp : exp 12 ≤ (x : ℝ) := calc
    _ = exp 1 ^ 12 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ (3 : ℝ) ^ 12 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 12
    _ ≤ _ := (by norm_num : (3 : ℝ) ^ 12 ≤ 64 ^ 4).trans h₄
  have hm₁ : √(x : ℝ) ≤ m := by simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.1
  have hm₂ : (m : ℝ) ≤ 2 * √(x : ℝ) := by
    simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.2
  have hfinal := (lastRank_mem_Icc D.x_pos hm₁ hm₂ D.rank_mem.1 D.rank_mem.2).2
  have hn : r + 1 - m + j * (5 * r + 1) ≤ x ^ 7 := by
    have hpow : (x : ℝ) ^ (11 / 2 : ℝ) ≤ (x : ℝ) ^ 6 := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hx (by norm_num)
    have hfinal' : ((r + 1 - m + m * (5 * r + 1) : ℕ) : ℝ) ≤ (x : ℝ) ^ 7 := calc
      _ ≤ _ := hfinal
      _ ≤ (x : ℝ) * (x : ℝ) ^ 6 := mul_le_mul hexp hpow (by positivity) (by positivity)
      _ = _ := (pow_succ' (x : ℝ) 6).symm
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _).trans (by exact_mod_cast hfinal')
  calc
    _ ≤ x * x ^ 7 := Nat.mul_le_mul_left _ hn
    _ = x ^ 8 := (pow_succ' x 7).symm
    _ ≤ x ^ (10 ^ 6) := pow_le_pow_right₀ D.x_pos (by decide)
    _ ≤ _ := D.pow_x_le_x₁

private theorem jetColumnCount_budgets (D : AdmissibleData P vacuumBound x) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let r := (3 : ℕ) ^ D.e'
    let n := r + 1 - 2 ^ D.e + j * (5 * r + 1)
    let c := ∑ i : Fin (j + 1), D.jetColumns j τ (some i)
    (P.d * 2 ^ D.e) * c ≤ x * D.b ∧
      (τ ∉ D.bPlaces → (P.d * 2 ^ D.e) * (n * c) ≤ x * D.b) := by
  intro r n c
  let a := x * D.b
  let u := P.d * 2 ^ D.e
  have hu : 2 * u ≤ x := by simpa only [u, mul_assoc] using D.two_mul_d_mul_chainLength_le
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) _).trans D.pow_x_le_x₁
  have hsq : D.x₁ ^ 2 ≤ D.b := (pow_le_pow_right₀ D.x₁_pos (by decide)).trans D.pow_x₁_le_b
  have hx₁b : D.x₁ ≤ D.b := (Nat.le_self_pow (by decide) _).trans hsq
  have hshort : D.x₁ ≤ a / D.x₁ := (Nat.le_div_iff_mul_le D.x₁_pos).mpr <| by
    rw [← sq]
    exact hsq.trans (Nat.le_mul_of_pos_left _ D.x_pos)
  have hc : c ≤ (if τ ∈ D.bPlaces then D.b else a / D.x₁) + D.x₁ := calc
    _ ≤ (if τ ∈ D.bPlaces then D.b else a / D.x₁) + (2 * j + 3) * r ^ 8 := by
      simpa only [c, jetColumns_some] using sum_jetColumnCount_le (j := j)
        (r + 1 - 2 ^ D.e) (5 * r + 1) 0 (if τ ∈ D.bPlaces then D.b else a / D.x₁) (r ^ 8)
    _ ≤ _ := Nat.add_le_add_left (D.jetColumnSlack_le (hj.trans D.chainLength_le_cutoff)) _
  have hw : (if τ ∈ D.bPlaces then D.b else a / D.x₁) ≤ D.b := by
    split_ifs
    · exact le_rfl
    · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hxx₁)
  refine ⟨?_, fun hτ ↦ ?_⟩
  · calc
      u * c ≤ u * (2 * D.b) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * u) * D.b := by ring
      _ ≤ a := Nat.mul_le_mul_right _ hu
  · rw [ite_eq_right hτ] at hc
    have hun : 2 * u * n ≤ D.x₁ :=
      (Nat.mul_le_mul_right n hu).trans (D.rank_mul_cutoff_le_secondCutoff hj)
    calc
      u * (n * c) ≤ u * (n * (2 * (a / D.x₁))) := by gcongr; omega
      _ = (a / D.x₁) * (2 * u * n) := by ring
      _ ≤ (a / D.x₁) * D.x₁ := Nat.mul_le_mul_left _ hun
      _ ≤ a := Nat.div_mul_le_self _ _

open Classical in
/-- The degree-one scaled deduction between a cyclotomic label and its negative, after
marking arbitrary places, costs at most `3a` after multiplication by `d m`. Here `a = xb`
and `m = 2 ^ e` is the chain length. Degree one is the Frobenius degree `d ^ 0` at exponent
zero, not the degree used at positive exponents. -/
theorem mul_directionDeductionCost_neg_le (D : AdmissibleData P vacuumBound x) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ)
    (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let r := (3 : ℕ) ^ D.e'
    (P.d * 2 ^ D.e) * directionDeductionCost (jetColumnHeight (r + 1 - 2 ^ D.e) (5 * r + 1))
      (D.jetColumns j τ) (D.jetColumns j (-τ)) 1 (decide (τ ∈ S)) (decide (-τ ∈ S)) ≤
        3 * (x * D.b) := by
  intro r
  let k := r + 1 - 2 ^ D.e
  let u := P.d * 2 ^ D.e
  let c (v : (ZMod (P.q₁ (22 * D.e)))ˣ) := ∑ i : Fin (j + 1), D.jetColumns j v (some i)
  let w (v : (ZMod (P.q₁ (22 * D.e)))ˣ) :=
    ∑ i : Fin (j + 1), D.jetColumns j v (some i) * jetColumnHeight k (5 * r + 1) i
  let t (v : (ZMod (P.q₁ (22 * D.e)))ˣ) := if v ∈ S then 0 else D.jetColumns j v none
  let : Fact (2 < P.q₀) := ⟨lt_of_lt_of_le (by decide) P.le_q₀⟩
  have hne : (-1 : (ZMod P.q₀)ˣ) ≠ 1 := fun h ↦
    ZMod.neg_one_ne_one (by simpa using congrArg Units.val h)
  have hneg : ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) (-τ) =
      -ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ := Units.map_neg _ _
  have hc (v) : u * c v ≤ x * D.b := (D.jetColumnCount_budgets hj v).1
  have hw (v) (hv : v ∉ D.bPlaces) : u * w v ≤ x * D.b := by
    refine (Nat.mul_le_mul_left _ ?_).trans ((D.jetColumnCount_budgets hj v).2 hv)
    dsimp only [w, c]
    rw [mul_comm (k + j * (5 * r + 1)), Finset.sum_mul]
    exact sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (jetColumnHeight_le k (5 * r + 1) i)
  have hfirst : u * min (t τ) (c (-τ) + t (-τ)) ≤ x * D.b := by
    by_cases hτ : ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1
    · have h : t (-τ) = 0 := by simp [t, hneg, hτ, hne]
      rw [h, add_zero]
      exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (hc (-τ))
    · simp [t, hτ]
  have hlast : u * min (w τ) (w (-τ)) ≤ x * D.b := by
    by_cases hτ : τ ∈ D.bPlaces
    · have h : -τ ∉ D.bPlaces := fun h ↦ hne <| by
        simpa only [hneg, D.bPlaces_class τ hτ, neg_neg] using (D.bPlaces_class (-τ) h).symm
      exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (hw (-τ) h)
    · exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (hw τ hτ)
  rw [directionDeductionCost_def]
  simpa only [one_mul, decide_eq_true_eq, t, c, w, k, u, mul_add,
    show ∀ n : ℕ, 3 * n = n + n + n from fun n ↦ by ring] using
    Nat.add_le_add (Nat.add_le_add hfirst (hc τ)) hlast

open Classical in
/-- The total zero-exponent correction to the predicted divisibility at the ramified
prime `d` is at most `3 f a / (2 d m)`. The factor `1/2` is the valuation of the local
uniformizer in units of the rational prime. -/
theorem sum_ramifiedJetDeduction_le (D : AdmissibleData P vacuumBound x) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (S : Finset (ZMod (P.q₁ (22 * D.e)))ˣ) :
    let r := (3 : ℕ) ^ D.e'
    let Φ := (ZMod (P.q₁ (22 * D.e)))ˣ
    (∑ τ : Φ, (directionDeductionCost (jetColumnHeight (r + 1 - 2 ^ D.e) (5 * r + 1))
      (D.jetColumns j τ) (D.jetColumns j (-τ)) 1 (decide (τ ∈ S)) (decide (-τ ∈ S)) : ℝ)) / 2 ≤
        3 * Fintype.card Φ * (x * (D.b : ℝ)) / (2 * P.d * 2 ^ D.e) := by
  intro r Φ
  have hd : (0 : ℝ) < P.d := Nat.cast_pos.mpr P.prime_d.pos
  have hden : (0 : ℝ) < P.d * 2 ^ D.e := mul_pos hd (by positivity)
  have hsum : (P.d : ℝ) * 2 ^ D.e * (∑ τ : Φ, (directionDeductionCost
      (jetColumnHeight (r + 1 - 2 ^ D.e) (5 * r + 1)) (D.jetColumns j τ) (D.jetColumns j (-τ))
      1 (decide (τ ∈ S)) (decide (-τ ∈ S)) : ℝ)) ≤ 3 * Fintype.card Φ * (x * (D.b : ℝ)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _τ : Φ, 3 * (x * (D.b : ℝ)) := sum_le_sum fun τ _ ↦ by
        exact_mod_cast D.mul_directionDeductionCost_neg_le hj S τ
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring
  rw [div_le_div_iff₀ (by norm_num) (by rw [mul_assoc]; exact mul_pos (by norm_num) hden)]
  nlinarith only [hsum]

end TauCeti.OneSidedBound.AdmissibleData
