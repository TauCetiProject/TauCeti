/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.ArithmeticFunction.Moebius

/-!
# Squarefree integers in arithmetic progressions

For each positive modulus and each coprime residue, the count up to a real cutoff has
a main term obtained by removing the Euler factors at primes dividing the modulus.
The error is at most four times the square root of the cutoff.

## References

* R. M. Nunes, *Squarefree numbers in arithmetic progressions*, Journal of Number
  Theory 153 (2015), §1.
-/

open scoped BigOperators
open Filter

namespace TauCeti

private noncomputable def recipNatSq : ℕ →*₀ ℝ where
  toFun n := 1 / (n : ℝ) ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by simp only [Nat.cast_mul, mul_pow, one_div, mul_inv]

private theorem recipNatSq_apply (n : ℕ) : recipNatSq n = 1 / (n : ℝ) ^ 2 := rfl

private theorem recipNatSq_nonneg (n : ℕ) : 0 ≤ recipNatSq n := by
  rw [recipNatSq_apply]
  positivity

private noncomputable def coprimeMoebiusTerm (q d : ℕ) : ℝ :=
  if d.Coprime q then (ArithmeticFunction.moebius d : ℝ) * recipNatSq d else 0

private theorem abs_coprimeMoebiusTerm_le (q n : ℕ) :
    |coprimeMoebiusTerm q n| ≤ recipNatSq n := by
  unfold coprimeMoebiusTerm
  split_ifs
  · rw [abs_mul, abs_of_nonneg (recipNatSq_nonneg n)]
    have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (recipNatSq_nonneg n)
  · simpa only [abs_zero] using recipNatSq_nonneg n

private theorem summable_norm_coprimeMoebiusTerm (q : ℕ) :
    Summable (fun n => ‖coprimeMoebiusTerm q n‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg (coprimeMoebiusTerm q n))
    (abs_coprimeMoebiusTerm_le q) hasSum_zeta_two.summable

private theorem coprimeMoebiusTerm_zero (q : ℕ) : coprimeMoebiusTerm q 0 = 0 := by
  simp [coprimeMoebiusTerm]

private theorem coprimeMoebiusTerm_one (q : ℕ) : coprimeMoebiusTerm q 1 = 1 := by
  simp [coprimeMoebiusTerm, recipNatSq_apply]

private theorem sum_moebius_filter_sq_dvd (n L : ℕ) (hn : n ≠ 0)
    (hL : ∀ d : ℕ, d ^ 2 ∣ n → d ≤ L) :
    (∑ d ∈ (Finset.range (L + 1)).filter (fun d => d ^ 2 ∣ n),
      (ArithmeticFunction.moebius d : ℝ)) = if Squarefree n then 1 else 0 := by
  have hfilter : ((Finset.range (L + 1)).filter (fun d => d ^ 2 ∣ n)) =
      n.divisors.filter (fun d => d ^ 2 ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    exact ⟨fun hd => ⟨⟨(dvd_pow_self d two_ne_zero).trans hd.2, hn⟩, hd.2⟩,
      fun hd => ⟨Nat.lt_succ_of_le (hL d hd.2), hd.2⟩⟩
  rw [hfilter, ArithmeticFunction.sum_divisors_filter_sq_dvd_moebius, ← Int.cast_pow,
    ArithmeticFunction.moebius_sq]
  split_ifs <;> norm_num

private theorem coprimeMoebiusTerm_mul {m n : ℕ} (q : ℕ) (h : m.Coprime n) :
    coprimeMoebiusTerm q (m * n) = coprimeMoebiusTerm q m * coprimeMoebiusTerm q n := by
  have hm :
      (ArithmeticFunction.moebius (m * n) : ℝ) =
        (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius n : ℝ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul]
  unfold coprimeMoebiusTerm
  have hcop := @Nat.coprime_mul_iff_left m n q
  by_cases hc : m.Coprime q ∧ n.Coprime q
  · rw [ite_eq_left (hcop.mpr hc), ite_eq_left hc.1, ite_eq_left hc.2, hm, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  · rw [ite_eq_right (hcop.not.mpr hc)]
    by_cases hm' : m.Coprime q
    · rw [ite_eq_right (fun hn => hc ⟨hm', hn⟩), mul_zero]
    · rw [ite_eq_right hm', zero_mul]

private theorem tsum_coprimeMoebiusTerm_prime_pow {q p : ℕ} (hq : 0 < q) (hp : p.Prime) :
    (∑' e : ℕ, coprimeMoebiusTerm q (p ^ e)) =
      if p ∈ q.primeFactors then 1 else 1 - recipNatSq p := by
  have hsmall : ∀ e ∉ Finset.range 2, coprimeMoebiusTerm q (p ^ e) = 0 := by
    intro e he
    simp only [Finset.mem_range, not_lt] at he
    have hm := ArithmeticFunction.moebius_apply_prime_pow hp (show e ≠ 0 by omega)
    simp [coprimeMoebiusTerm, hm, show e ≠ 1 by omega]
  rw [tsum_eq_sum hsmall, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    coprimeMoebiusTerm_one]
  have hcop : p.Coprime q ↔ p ∉ q.primeFactors := by
    simp [Nat.mem_primeFactors, hp, hq.ne', hp.coprime_iff_not_dvd]
  by_cases h : p ∈ q.primeFactors
  · simp [coprimeMoebiusTerm, hcop, h]
  · simp [coprimeMoebiusTerm, hcop, h, ArithmeticFunction.moebius_apply_prime hp, sub_eq_add_neg]

private theorem tsum_coprimeMoebiusTerm (q : ℕ) (hq : 0 < q) :
    (∑' d : ℕ, coprimeMoebiusTerm q d) =
      (6 / Real.pi ^ 2) * ∏ p ∈ q.primeFactors, (1 - recipNatSq p)⁻¹ := by
  have hF := EulerProduct.eulerProduct_hasProd_mulIndicator (coprimeMoebiusTerm_one q)
    (coprimeMoebiusTerm_mul q) (summable_norm_coprimeMoebiusTerm q) (coprimeMoebiusTerm_zero q)
  have hBasel : HasSum (fun n => recipNatSq n) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hgNorm : Summable (fun n => ‖recipNatSq n‖) := by
    simpa only [Real.norm_of_nonneg (recipNatSq_nonneg _)] using hBasel.summable
  have hG : HasProd (Set.mulIndicator {p : ℕ | p.Prime} fun p => (1 - recipNatSq p)⁻¹)
      (Real.pi ^ 2 / 6) :=
    hasProd_subtype_iff_mulIndicator.mp
      (hBasel.tsum_eq ▸
        EulerProduct.eulerProduct_completely_multiplicative_hasProd hgNorm)
  let H : ℕ → ℝ := fun p => if p ∈ q.primeFactors then (1 - recipNatSq p)⁻¹ else 1
  have hH : HasProd H (∏ p ∈ q.primeFactors, (1 - recipNatSq p)⁻¹) := by
    have h := hasProd_prod_of_ne_finset_one (s := q.primeFactors) (f := H)
      (L := SummationFilter.unconditional ℕ) (fun p hp => ite_eq_right hp)
    convert h using 1
    exact Finset.prod_congr rfl fun p hp => (ite_eq_left hp).symm
  have he : (fun p =>
      Set.mulIndicator {p : ℕ | p.Prime} (fun p => ∑' e : ℕ, coprimeMoebiusTerm q (p ^ e)) p *
      Set.mulIndicator {p : ℕ | p.Prime} (fun p => (1 - recipNatSq p)⁻¹) p) = H := by
    funext p
    by_cases hp : p.Prime
    · simp only [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp),
        tsum_coprimeMoebiusTerm_prime_pow hq hp, H]
      split_ifs
      · exact one_mul _
      · rw [mul_inv_cancel₀]
        have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hpow : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
        rw [recipNatSq_apply]
        exact sub_ne_zero.mpr (ne_of_gt ((div_lt_one (by positivity)).mpr hpow))
    · have hp' : p ∉ q.primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
      simp only [H, ite_eq_right hp', one_mul,
        Set.mulIndicator_of_notMem (show p ∉ {p : ℕ | p.Prime} from hp)]
  have h := (he ▸ hF.mul hG).unique hH
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  calc
    (∑' d : ℕ, coprimeMoebiusTerm q d) =
        (∏ p ∈ q.primeFactors, (1 - recipNatSq p)⁻¹) / (Real.pi ^ 2 / 6) :=
      (eq_div_iff hpi).mpr h
    _ = _ := by rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm]

private theorem exists_card_mod_mul_succ_eq_div {q : ℕ} (hq : 0 < q) (a u N : ℕ)
    (hu : u.Coprime q) :
    ∃ c < q, ((Finset.range N).filter (fun k => (u * (k + 1)) % q = a % q)).card =
      (N + c) / q := by
  let : NeZero q := ⟨hq.ne'⟩
  let v := ZMod.unitOfCoprime u hu
  let z : ZMod q := (↑v⁻¹ : ZMod q) * (a : ZMod q) - 1
  let b := z.val
  have hb : b < q := ZMod.val_lt z
  have hequiv (k : ℕ) : (u * (k + 1)) % q = a % q ↔ k % q = b := by
    have hzcast : (b : ZMod q) = z := ZMod.natCast_zmod_val z
    have hbmod : k % q = b ↔ (k : ZMod q) = z := by
      rw [← hzcast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb]
    rw [hbmod, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      ← ZMod.coe_unitOfCoprime u hu]
    change _ ↔ (k : ZMod q) = (↑v⁻¹ : ZMod q) * (a : ZMod q) - 1
    rw [eq_sub_iff_add_eq, Units.eq_inv_mul_iff_mul_eq]
  let c := q - 1 - b
  have hc : c < q := by dsimp only [c]; omega
  have hshift (k : ℕ) : k % q = b ↔ q ∣ (k + c) + 1 := by
    have hbc : b + (c + 1) = q := by dsimp only [c]; omega
    have hbz : b + (c + 1) ≡ 0 [MOD q] := by
      rw [hbc, Nat.modEq_zero_iff_dvd]
    calc
      k % q = b ↔ k ≡ b [MOD q] := by
        change _ ↔ k % q = b % q
        rw [Nat.mod_eq_of_lt hb]
      _ ↔ k + (c + 1) ≡ b + (c + 1) [MOD q] :=
        (Nat.ModEq.add_iff_right (a := k) (b := b) (c := c + 1) Nat.ModEq.rfl).symm
      _ ↔ k + (c + 1) ≡ 0 [MOD q] := ⟨fun h => h.trans hbz, fun h => h.trans hbz.symm⟩
      _ ↔ q ∣ (k + c) + 1 := by rw [Nat.modEq_zero_iff_dvd, ← Nat.add_assoc]
  refine ⟨c, hc, ?_⟩
  rw [← Nat.card_multiples]
  refine Finset.card_bij (fun k _ => k + c) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨Nat.add_lt_add_right hk.1 _, (hshift k).mp ((hequiv k).mp hk.2)⟩
  · intro k _ j _ h
    exact Nat.add_right_cancel h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hjq := Nat.le_of_dvd (Nat.succ_pos j) hj.2
    have hjc : j - c + c = j := Nat.sub_add_cancel (by omega)
    refine ⟨j - c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hjc⟩
    have hdvd : q ∣ (j - c + c) + 1 := by rw [hjc]; exact hj.2
    exact (hequiv _).mpr ((hshift _).mpr hdvd)

private theorem abs_card_mod_mul_succ_sub_div_le_one {q : ℕ} (hq : 0 < q) (a u : ℕ)
    (hu : u.Coprime q) {Y : ℝ} (hY : 0 ≤ Y) :
    |(((Finset.range ⌊Y⌋₊).filter (fun k => (u * (k + 1)) % q = a % q)).card : ℝ) -
      Y / q| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨c, hc, hcount⟩ := exists_card_mod_mul_succ_eq_div hq a u ⌊Y⌋₊ hu
  have hfloor : (⌊Y⌋₊ + c) / q = ⌊(Y + (c : ℝ)) / (q : ℝ)⌋₊ := by
    simpa only [div_mul_cancel₀ _ hqR.ne', Nat.floor_add_natCast hY c] using
      Nat.mul_cast_floor_div_cancel hq.ne' ((Y + (c : ℝ)) / (q : ℝ))
  rw [hcount, hfloor, abs_le]
  let t := (Y + (c : ℝ)) / (q : ℝ)
  have ht : 0 ≤ t := div_nonneg (add_nonneg hY (Nat.cast_nonneg _)) hqR.le
  have hte : t = Y / q + (c : ℝ) / q := add_div _ _ _
  have hc₀ : 0 ≤ (c : ℝ) / q := div_nonneg (Nat.cast_nonneg _) hqR.le
  have hc₁ : (c : ℝ) / q ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hc.le)
  change -(1 : ℝ) ≤ (⌊t⌋₊ : ℝ) - Y / ↑q ∧ (⌊t⌋₊ : ℝ) - Y / ↑q ≤ 1
  have hl := Nat.floor_le ht
  have hr := Nat.lt_floor_add_one t
  constructor <;> linarith only [hl, hr, hte, hc₀, hc₁]

private theorem abs_tsum_coprimeMoebiusTerm_sub_sum_le (q T : ℕ) (hT : 0 < T) :
    |(∑' d : ℕ, coprimeMoebiusTerm q d) -
      ∑ d ∈ Finset.range (T + 1), coprimeMoebiusTerm q d| ≤ 1 / (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hgShift : Summable (fun k : ℕ => recipNatSq (k + (T + 1))) :=
    (summable_nat_add_iff (T + 1)).mpr hasSum_zeta_two.summable
  have hTailG : (∑' k : ℕ, recipNatSq (k + (T + 1))) ≤ 1 / (T : ℝ) := by
    let w : ℕ → ℝ := fun k => 1 / ((k : ℝ) + (T : ℝ))
    have hTel (k : ℕ) : recipNatSq (k + (T + 1)) ≤ w k - w (k + 1) := by
      let r := (k : ℝ) + (T : ℝ)
      have hr : 0 < r := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hTpos
      have hr' : 0 < r + 1 := add_pos hr zero_lt_one
      simp only [recipNatSq_apply, w, Nat.cast_add, Nat.cast_one, ← add_assoc,
        add_right_comm (k : ℝ) 1 (T : ℝ)]
      change 1 / (r + 1) ^ 2 ≤ 1 / r - 1 / (r + 1)
      rw [div_sub_div _ _ hr.ne' hr'.ne', one_mul, mul_one, add_sub_cancel_left, pow_two]
      exact one_div_le_one_div_of_le (mul_pos hr hr')
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr'.le)
    apply hgShift.tsum_le_of_sum_range_le
    intro M
    calc
      _ ≤ ∑ k ∈ Finset.range M, (w k - w (k + 1)) := Finset.sum_le_sum fun k _ => hTel k
      _ = w 0 - w M := Finset.sum_range_sub' _ _
      _ ≤ _ := by
        have h0 : w 0 = 1 / (T : ℝ) := by simp only [w, Nat.cast_zero, zero_add]
        have hM : 0 ≤ w M := by dsimp only [w]; positivity
        exact (sub_le_self _ hM).trans_eq h0
  let D := Finset.range (T + 1)
  have hTailF : |(∑' d : ℕ, coprimeMoebiusTerm q d) -
      ∑ d ∈ D, coprimeMoebiusTerm q d| ≤ 1 / (T : ℝ) := by
    have he := (summable_norm_coprimeMoebiusTerm q).of_norm.sum_add_tsum_nat_add (T + 1)
    change (∑ d ∈ D, coprimeMoebiusTerm q d) +
      (∑' k : ℕ, coprimeMoebiusTerm q (k + (T + 1))) = ∑' d : ℕ, coprimeMoebiusTerm q d at he
    rw [← he, add_sub_cancel_left]
    exact (tsum_of_norm_bounded (f := fun k : ℕ => coprimeMoebiusTerm q (k + (T + 1)))
      hgShift.hasSum (fun k => abs_coprimeMoebiusTerm_le q (k + (T + 1)))).trans hTailG
  exact hTailF

private noncomputable def residueInterval (q a : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => n % q = a % q)

private theorem mem_residueInterval {q a n : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    n ∈ residueInterval q a X ↔ 0 < n ∧ (n : ℝ) ≤ X ∧ n % q = a % q := by
  simp only [residueInterval, Finset.mem_filter, Finset.mem_Ioc, Nat.le_floor_iff hX, and_assoc]

private theorem card_residueInterval_filter_dvd {q a u : ℕ} {X : ℝ}
    (hX : 0 ≤ X) (hu : 0 < u) :
    ((residueInterval q a X).filter (fun n => u ∣ n)).card =
      ((Finset.range ⌊X / (u : ℝ)⌋₊).filter (fun k => (u * (k + 1)) % q = a % q)).card := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hScale (k : ℕ) : k < ⌊X / (u : ℝ)⌋₊ ↔ ((u * (k + 1) : ℕ) : ℝ) ≤ X := by
    change k + 1 ≤ ⌊X / (u : ℝ)⌋₊ ↔ _
    rw [Nat.le_floor_iff (div_nonneg hX huR.le), le_div_iff₀ huR, Nat.cast_mul, mul_comm (u : ℝ)]
  symm
  refine Finset.card_bij (fun k _ => u * (k + 1)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_filter.mpr ⟨(mem_residueInterval hX).mpr
      ⟨Nat.mul_pos hu (Nat.succ_pos k), (hScale k).mp hk.1, hk.2⟩, dvd_mul_right _ _⟩
  · intro k _ l _ h
    exact Nat.add_right_cancel (Nat.mul_left_cancel hu h)
  · intro n hn
    obtain ⟨hs, k, rfl⟩ := Finset.mem_filter.mp hn
    have hp := (mem_residueInterval hX).mp hs
    cases k with
    | zero => simp at hp
    | succ k =>
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hScale k).mpr hp.2.1), hp.2.2⟩, rfl⟩

private theorem abs_weighted_card_sub_le_one {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    {X : ℝ} (hX₀ : 0 ≤ X) (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ) *
        ((residueInterval q a X).filter (fun n => d ^ 2 ∣ n)).card -
      (X / q) * coprimeMoebiusTerm q d| ≤ 1 := by
  let S := residueInterval q a X
  let A : ℕ → ℝ := fun d => ((S.filter (fun n => d ^ 2 ∣ n)).card : ℝ)
  have hS (n : ℕ) : n ∈ S ↔ 0 < n ∧ (n : ℝ) ≤ X ∧ n % q = a % q :=
    mem_residueInterval hX₀
  change |(ArithmeticFunction.moebius d : ℝ) * A d - (X / q) * coprimeMoebiusTerm q d| ≤ 1
  rcases eq_or_ne d 0 with rfl | hd
  · simp [coprimeMoebiusTerm_zero]
  by_cases hcop : d.Coprime q
  · let u := d ^ 2
    have hu : 0 < u := Nat.pow_pos (Nat.pos_of_ne_zero hd)
    let Y := X / (u : ℝ)
    have hY : 0 ≤ Y := div_nonneg hX₀ (by exact_mod_cast hu.le)
    have hCard := congrArg (fun m : ℕ => (m : ℝ))
      (card_residueInterval_filter_dvd hX₀ hu (q := q) (a := a))
    have he : (X / q) * coprimeMoebiusTerm q d = (ArithmeticFunction.moebius d : ℝ) * (Y / q) := by
      rw [coprimeMoebiusTerm, ite_eq_left hcop, recipNatSq_apply]
      dsimp only [Y, u]
      rw [Nat.cast_pow]
      ring
    change |(ArithmeticFunction.moebius d : ℝ) * ↑((S.filter (fun n => u ∣ n)).card) -
      (X / q) * coprimeMoebiusTerm q d| ≤ 1
    rw [hCard, he, ← mul_sub, abs_mul]
    have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    simpa only [one_mul] using mul_le_mul hm
      (abs_card_mod_mul_succ_sub_div_le_one hq a u (hcop.pow_left 2) hY)
      (abs_nonneg _) zero_le_one
  · have hEmpty : S.filter (fun n => d ^ 2 ∣ n) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn hdn
      have hcong : n ≡ a [MOD q] := ((hS n).mp hn).2.2
      have hn' : n.Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, hcong.gcd_eq]
        exact ha
      exact hcop (hn'.of_dvd_left ((dvd_pow_self d (by decide : 2 ≠ 0)).trans hdn))
    simp only [A, hEmpty, show coprimeMoebiusTerm q d = 0 from ite_eq_right hcop, Finset.card_empty,
      Nat.cast_zero, mul_zero, sub_zero, abs_zero, zero_le_one]

private theorem abs_squarefree_card_sub_sum_le {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    {X : ℝ} (hX₀ : 0 ≤ X) :
    |(((residueInterval q a X).filter Squarefree).card : ℝ) -
      (X / q) * ∑ d ∈ Finset.range (⌊Real.sqrt X⌋₊ + 1), coprimeMoebiusTerm q d| ≤
      (⌊Real.sqrt X⌋₊ : ℕ) + 1 := by
  classical
  let T := ⌊Real.sqrt X⌋₊
  let D := Finset.range (T + 1)
  let S := residueInterval q a X
  let A : ℕ → ℝ := fun d => ((S.filter (fun n => d ^ 2 ∣ n)).card : ℝ)
  have hS (n : ℕ) : n ∈ S ↔ 0 < n ∧ (n : ℝ) ≤ X ∧ n % q = a % q := by
    exact mem_residueInterval hX₀
  have hDvd (n : ℕ) (hn : n ∈ S) (d : ℕ) (hd : d ^ 2 ∣ n) : d ≤ T := by
    have hn' := (hS n).mp hn
    have hdn : d ^ 2 ≤ n := Nat.le_of_dvd hn'.1 hd
    have hdR : (d : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hdn
    exact (Nat.le_floor_iff (Real.sqrt_nonneg X)).mpr (Real.le_sqrt_of_sq_le (hdR.trans hn'.2.1))
  -- Insert the squarefree indicator and reverse the two finite sums.
  have hExpand : ((S.filter Squarefree).card : ℝ) =
      ∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) * A d := by
    calc
      _ = ∑ n ∈ S, (if Squarefree n then 1 else 0 : ℝ) := Finset.natCast_card_filter _ _
      _ = ∑ n ∈ S, ∑ d ∈ D, (if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← Finset.sum_filter]
        exact (sum_moebius_filter_sq_dvd n T (ne_of_gt ((hS n).mp hn).1)
          (fun d => hDvd n hn d)).symm
      _ = ∑ d ∈ D, ∑ n ∈ S, (if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hExpand, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ D, |(ArithmeticFunction.moebius d : ℝ) * A d - (X / q) * coprimeMoebiusTerm q d| :=
    Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ D, (1 : ℝ) := Finset.sum_le_sum fun d _ => abs_weighted_card_sub_le_one hq ha hX₀ d
    _ = _ := by simp [D, T, Finset.sum_const, nsmul_eq_mul, Nat.cast_add]

private theorem div_floor_sqrt_le_two_mul_sqrt {q : ℕ} (hq : 0 < q) {X : ℝ} (hX : 1 ≤ X) :
    (X / (q : ℝ)) * (1 / (⌊Real.sqrt X⌋₊ : ℝ)) ≤ 2 * Real.sqrt X := by
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  let T := ⌊Real.sqrt X⌋₊
  have hT : 1 ≤ T := (Nat.one_le_floor_iff _).mpr (Real.one_le_sqrt.mpr hX)
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := zero_lt_one.trans_le hTR
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have hXq := div_le_self hX₀ hq₁
  have hup : Real.sqrt X < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hratio : Real.sqrt X / (T : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hTpos).mpr
    linarith only [hup, hTR]
  calc
    _ ≤ X * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_right hXq (by positivity)
    _ = Real.sqrt X * (Real.sqrt X / (T : ℝ)) := by
      rw [← mul_div_assoc, mul_one, ← mul_div_assoc, Real.mul_self_sqrt hX₀]
    _ ≤ _ := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg X)

public section

/-- The count of positive squarefree natural numbers up to `X` in a residue class
coprime to `q` differs from its density times `X` by at most `4 * Real.sqrt X`. -/
theorem abs_squarefree_residue_count_sub_le {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    {X : ℝ} (hX : 1 ≤ X) :
    |(({n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n % q = a % q}.ncard : ℝ) -
      ((6 / Real.pi ^ 2) / q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * X)| ≤
      4 * Real.sqrt X := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  let T := ⌊Real.sqrt X⌋₊
  let D := Finset.range (T + 1)
  let S := residueInterval q a X
  have hSet : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Squarefree n ∧ n % q = a % q} =
      (↑(S.filter Squarefree) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, S,
      mem_residueInterval hX₀, and_assoc]
    tauto
  have hsqrt : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hT : 1 ≤ T := (Nat.one_le_floor_iff _).mpr hsqrt
  let M := (X / (q : ℝ)) * (∑ d ∈ D, coprimeMoebiusTerm q d)
  let Z := (X / (q : ℝ)) * (∑' d : ℕ, coprimeMoebiusTerm q d)
  have hTailError : |M - Z| ≤ (X / (q : ℝ)) * (1 / (T : ℝ)) := by
    have hXq : 0 ≤ X / (q : ℝ) := div_nonneg hX₀ hqR.le
    dsimp only [M, Z]
    rw [← mul_sub, abs_mul, abs_of_nonneg hXq, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_tsum_coprimeMoebiusTerm_sub_sum_le q T hT) hXq
  have hMain : Z = ((6 / Real.pi ^ 2) / q *
      ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) * X := by
    dsimp only [Z]
    rw [tsum_coprimeMoebiusTerm q hq]
    simp only [recipNatSq_apply]
    ring
  rw [hSet, Set.ncard_coe_finset, ← hMain]
  have hTle : (T : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  calc
    _ ≤ |((S.filter Squarefree).card : ℝ) - M| + |M - Z| := abs_sub_le _ _ _
    _ ≤ (T : ℝ) + 1 + 2 * Real.sqrt X := add_le_add (abs_squarefree_card_sub_sum_le hq ha hX₀)
      (hTailError.trans (div_floor_sqrt_le_two_mul_sqrt hq hX))
    _ ≤ _ := by linarith only [hTle, hsqrt]

end

end TauCeti
