/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import TauCeti.Data.ZMod.Units
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.NumberTheory.Harmonic.Progressions
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# The logarithmic cost of short signed Frobenius orbits

Small order on a host containing a real dyadic cyclotomic layer forces the underlying prime
into two residue classes at a reduced dyadic level. Summing `log p / p` over these classes gives
an estimate uniform in the host, the set of discarded primes, and the upper search cutoff.

This is the short-orbit part of the loss bound of Levent Alpöge's
`Formalism.RankGapBounds.WeightedMeanData.Data.LoP` in
[`MeanBoundSecondForm.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
-/

public section

open Filter Finset Real
open IsCyclotomicExtension.Rat (galEquivZMod)
open TauCeti.IsCyclotomicExtension.Rat
  (realCyclotomicSubfield unitsMap_eq_one_or_neg_one_of_odd_orderOf_restrictNormal)

namespace TauCeti.FrobeniusRiesz

open _root_.ZMod (castHom unitsMap unitFive)

private theorem sum_log_div_le_log_mul_one_add_log {s : Finset ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hhi : ∀ p ∈ s, (p : ℝ) ≤ X) : ∑ p ∈ s, log p / p ≤ log X * (1 + log X) := by
  have hlog := log_nonneg hX
  rw [← sum_filter_of_ne (p := fun p ↦ 0 < p)]
  · calc
      _ ≤ ∑ j ∈ Ioc 0 ⌊X⌋₊, log X * (j : ℝ)⁻¹ := by
        have hsub : s.filter (0 < ·) ⊆ Ioc 0 ⌊X⌋₊ := fun j hj ↦
          mem_Ioc.mpr ⟨(mem_filter.mp hj).2, Nat.le_floor (hhi j (mem_filter.mp hj).1)⟩
        refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans'
          (sum_le_sum fun j hj ↦ ?_)
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (log_le_log (by exact_mod_cast (mem_filter.mp hj).2)
          (hhi j (mem_filter.mp hj).1)) (by positivity)
      _ = log X * (harmonic ⌊X⌋₊ : ℝ) := by rw [← mul_sum, cast_harmonic_eq_sum_Ioc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log X hX) hlog
  · intro j _ hj
    exact Nat.pos_of_ne_zero (fun hz ↦ hj (by simp [hz]))

-- Charge the two disjoint sign classes separately with the shifted harmonic bound.
private theorem sum_log_div_le_of_dyadic_sign_classes {s : Finset ℕ} {t : ℕ} {X : ℝ}
    (hX : 1 ≤ X) (hhi : ∀ p ∈ s, (p : ℝ) ≤ X)
    (hs : ∀ p ∈ s, (p : ZMod (2 ^ t)) = 1 ∨ (p : ZMod (2 ^ t)) = -1) :
    ∑ p ∈ s, log p / p ≤ 4 * log X * (1 + log X) / (2 : ℝ) ^ t := by
  let q : ℕ := 2 ^ t
  let S := s.filter (2 ≤ ·)
  have hlog := log_nonneg hX
  have hS (p : ℕ) (hp : p ∈ S) : 2 ≤ p ∧ p ≤ ⌊X⌋₊ :=
    ⟨(mem_filter.mp hp).2, Nat.le_floor (hhi p (mem_filter.mp hp).1)⟩
  have hf : ∑ p ∈ S, log p / p = ∑ p ∈ s, log p / p := by
    refine sum_filter_of_ne fun p _ hp ↦ ?_
    by_contra! h
    interval_cases p <;> simp at hp
  have hplus := sum_natCast_div_le_two_mul_harmonic_of_dvd_add
    (S := S.filter fun p ↦ (p : ZMod q) = 1) (m := q) (B := ⌊X⌋₊) (δ := -1)
    (by norm_num) fun p hp ↦ by
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      exact ⟨(hS p hp).1, (hS p hp).2, (_root_.ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simp [h])⟩
  have hminus := sum_natCast_div_le_two_mul_harmonic_of_dvd_add
    (S := S.filter fun p ↦ (p : ZMod q) ≠ 1) (m := q) (B := ⌊X⌋₊) (δ := 1)
    (by norm_num) fun p hp ↦ by
      obtain ⟨hp, h⟩ := mem_filter.mp hp
      have he := (hs p (mem_filter.mp hp).1).resolve_left h
      exact ⟨(hS p hp).1, (hS p hp).2, (_root_.ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by simp [he])⟩
  have hrecip : ∑ p ∈ S, (q : ℝ) / p ≤ 4 * (harmonic ⌊X⌋₊ : ℝ) := by
    rw [← sum_filter_add_sum_filter_not S (fun p ↦ (p : ZMod q) = 1)]
    linarith
  rw [← hf, ← show (q : ℝ) = (2 : ℝ) ^ t by simp [q], le_div_iff₀ (by dsimp [q]; positivity),
    sum_mul]
  calc
    _ ≤ ∑ p ∈ S, log X * ((q : ℝ) / p) := by
      refine sum_le_sum fun p hp ↦ ?_
      have hp₀ : (0 : ℝ) < p := by exact_mod_cast zero_lt_two.trans_le (hS p hp).1
      calc
        _ = log p * ((q : ℝ) / p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (log_le_log hp₀ (hhi p (mem_filter.mp hp).1))
          (by positivity)
    _ ≤ log X * (4 * (harmonic ⌊X⌋₊ : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hrecip hlog
    _ = 4 * log X * (harmonic ⌊X⌋₊ : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log X hX) (by positivity)

-- Killing a coordinate in `ZMod (2^n)` by `2^k` makes it zero modulo `2^(n-k)`.
private theorem dyadic_dvd_val_of_nsmul_eq_zero {n k : ℕ} {x : ZMod (2 ^ n)}
    (hx : (2 ^ k : ℕ) • x = 0) : 2 ^ (n - k) ∣ x.val := by
  by_cases hkn : k ≤ n
  swap
  · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ k)]
  have hm : 2 ^ n ∣ 2 ^ k * x.val := by
    apply (_root_.ZMod.natCast_eq_zero_iff _ _).mp
    rwa [Nat.cast_mul, _root_.ZMod.natCast_zmod_val, ← nsmul_eq_mul]
  have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) k) (hpow.symm.dvd.trans hm)

private theorem ordProj_two_dvd_pow_of_lt_or_odd {r k : ℕ} (hr : 0 < r)
    (h : r < 2 ^ (k + 1) ∨ Odd r) : ordProj[2] r ∣ 2 ^ k := by
  rcases h with hlt | hodd
  · have hj := (Nat.le_of_dvd hr (Nat.ordProj_dvd r 2)).trans_lt hlt
    exact pow_dvd_pow 2 (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hj))
  · simp [Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat]

-- Use the sign and cyclic coordinates of the dyadic unit group. Reducing the latter
-- discards precisely the powers of five whose exponents are multiples of `2^(n-k)`.
private theorem natCast_eq_sign_of_short_or_odd_restriction {N n k p : ℕ} [NeZero N] {L : Type*}
    [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L]
    (h : 2 ^ (n + 2) ∣ N) (E : IntermediateField ℚ L) [Normal ℚ E]
    (hE : realCyclotomicSubfield h ≤ E) (σ : Gal(L/ℚ))
    (hp : (unitsMap h (galEquivZMod N L σ) : ZMod (2 ^ (n + 2))) = -(p : ZMod _))
    (hr : orderOf (σ.restrictNormal E) < 2 ^ (k + 1) ∨ Odd (orderOf (σ.restrictNormal E))) :
    (p : ZMod (2 ^ (n - k + 2))) = 1 ∨ (p : ZMod (2 ^ (n - k + 2))) = -1 := by
  let r := orderOf (σ.restrictNormal E)
  let u := unitsMap h (galEquivZMod N L σ)
  -- Take out the 2-part of the restriction order, then apply the odd-order result on main.
  let m := ordProj[2] r
  have hm : m ∣ r := Nat.ordProj_dvd r 2
  have hr₀ : 0 < r := orderOf_pos _
  have hodd : Odd (orderOf ((σ ^ m).restrictNormal E)) := by
    rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, map_pow,
      AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, orderOf_pow_of_dvd (show m ≠ 0 from
        (Nat.ordProj_pos r 2).ne') hm]
    exact Nat.coprime_two_right.mp (Nat.coprime_ordCompl Nat.prime_two hr₀.ne').symm
  have hu : u ^ m = 1 ∨ u ^ m = -1 := by
    simpa only [u, map_pow] using
      unitsMap_eq_one_or_neg_one_of_odd_orderOf_restrictNormal h E hE (σ ^ m) hodd
  let e := TauCeti.ZMod.unitsTwoPowEquiv n
  let x := (e u).toAdd
  have hx : m • x.2 = 0 := by
    rcases hu with he | he <;>
      simpa [e, x, map_pow, toAdd_pow] using congrArg (fun v ↦ (e v).toAdd.2) he
  obtain ⟨a, ha⟩ := ordProj_two_dvd_pow_of_lt_or_odd hr₀ hr
  have hd := dyadic_dvd_val_of_nsmul_eq_zero (x := x.2) (k := k) (by
    rw [ha, Nat.mul_comm m a, ← smul_smul, hx, smul_zero])
  have hu' : u = (-1) ^ x.1.val * unitFive ^ x.2.val := by
    simpa only [x, e, ofAdd_toAdd, MulEquiv.symm_apply_apply] using
      (TauCeti.ZMod.unitsTwoPowEquiv_symm_apply n x)
  let hdvd : 2 ^ (n - k + 2) ∣ 2 ^ (n + 2) := pow_dvd_pow 2 (by omega)
  have h5 : (unitFive : (ZMod (2 ^ (n - k + 2)))ˣ) ^ x.2.val = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    simpa only [_root_.ZMod.orderOf_unitFive, Nat.add_sub_cancel_right] using hd
  have hred : unitsMap hdvd u = 1 ∨ unitsMap hdvd u = -1 := by
    rw [hu', map_mul, map_pow, map_pow, _root_.ZMod.unitsMap_unitFive, h5, mul_one,
      _root_.ZMod.unitsMap_neg, map_one]
    rcases Nat.even_or_odd x.1.val with he | he
    · exact Or.inl (Even.neg_one_pow he)
    · exact Or.inr (Odd.neg_one_pow he)
  have hv : (unitsMap hdvd u : ZMod (2 ^ (n - k + 2))) = -(p : ZMod (2 ^ (n - k + 2))) := by
    simpa [u, _root_.ZMod.unitsMap_def, -_root_.ZMod.castHom_apply] using
      congrArg (castHom hdvd (ZMod (2 ^ (n - k + 2)))) hp
  simpa only [Units.ext_iff, Units.val_neg, Units.val_one, hv, neg_eq_iff_eq_neg, neg_neg,
    or_comm] using hred

/-- The logarithmic weight of integers whose signed Artin lifts have short or odd order
on `E` is at most `T * log X * (1 + log X) / 2^n`, where `T` is the order cutoff and
`X` bounds the integers. Only the dyadic cyclotomic exponent of each lift is prescribed,
so the estimate can also be used for lifts at primes ramified in the odd part. -/
theorem sum_log_div_short_signed_frobenius_le {N n : ℕ} [NeZero N] {L : Type*}
    [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L]
    (h : 2 ^ (n + 2) ∣ N) (E : IntermediateField ℚ L) [Normal ℚ E]
    (hE : realCyclotomicSubfield h ≤ E) {s : Finset ℕ} {T X : ℝ}
    (hT : 1 ≤ T) (hX : 1 ≤ X) (hhi : ∀ p ∈ s, (p : ℝ) ≤ X)
    (hs : ∀ p ∈ s, ∃ σ : Gal(L/ℚ),
      (ZMod.unitsMap h (galEquivZMod N L σ) : ZMod (2 ^ (n + 2))) = -(p : ZMod _) ∧
      ((orderOf (σ.restrictNormal E) : ℝ) < T ∨ Odd (orderOf (σ.restrictNormal E)))) :
    ∑ p ∈ s, log p / p ≤ T * log X * (1 + log X) / (2 : ℝ) ^ n := by
  have : 0 ≤ log X := log_nonneg hX
  by_cases hTn : T ≤ (2 : ℝ) ^ n
  swap
  · refine (sum_log_div_le_log_mul_one_add_log hX hhi).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (2 : ℝ) ^ n * log X * (1 + log X) := by ring
      _ ≤ _ := by gcongr; exact le_of_not_ge hTn
  let k := Nat.log 2 ⌊T⌋₊
  have hk : 2 ^ k ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2
    (Nat.ne_of_gt (Nat.floor_pos.mpr hT))
  have hkT : (2 : ℝ) ^ k ≤ T := (by exact_mod_cast hk : (2 : ℝ) ^ k ≤ ⌊T⌋₊).trans
    (Nat.floor_le (by linarith))
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by exact_mod_cast hkT.trans hTn : 2 ^ k ≤ 2 ^ n)
  have hTk : T < (2 : ℝ) ^ (k + 1) := (Nat.lt_floor_add_one T).trans_le (by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊T⌋₊)
  let t := n - k + 2
  have ht : t + k = n + 2 := by dsimp [t]; omega
  have hsign (p : ℕ) (hp : p ∈ s) : (p : ZMod (2 ^ t)) = 1 ∨ (p : ZMod (2 ^ t)) = -1 := by
    obtain ⟨σ, hσ, horder⟩ := hs p hp
    exact natCast_eq_sign_of_short_or_odd_restriction h E hE σ hσ
      (horder.imp (fun hp' ↦ by exact_mod_cast hp'.trans hTk) id)
  have hpow : (2 : ℝ) ^ t * 2 ^ k = 4 * 2 ^ n := by rw [← pow_add, ht, pow_add]; ring
  calc
    _ ≤ 4 * log X * (1 + log X) / (2 : ℝ) ^ t :=
      sum_log_div_le_of_dyadic_sign_classes hX hhi hsign
    _ = (2 : ℝ) ^ k * log X * (1 + log X) / 2 ^ n := by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      linear_combination -(log X * (1 + log X)) * hpow
    _ ≤ _ := by gcongr

/-- If the real dyadic layer has degree at least `x²`, the logarithmic weight of the
short and odd-order signed Frobenius exceptions is at most `1/x` for all large `x`.
Here short means order less than `x^δ`, and the search cutoff has logarithm at most
`A * x^β`. For nonnegative exponents the condition is `δ + 2 * β < 1`.
The threshold is independent of the host and the cutoff. -/
theorem eventually_sum_log_div_short_signed_frobenius_le (A : ℝ) {δ β : ℝ}
    (hexp : max δ 0 + 2 * max β 0 < 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {N n : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
        [IsCyclotomicExtension {N} ℚ L] (h : 2 ^ (n + 2) ∣ N)
        (E : IntermediateField ℚ L) [Normal ℚ E], realCyclotomicSubfield h ≤ E →
        x ^ 2 ≤ (2 : ℝ) ^ n → ∀ {s : Finset ℕ} {X : ℝ},
        log X ≤ A * x ^ β → (∀ p ∈ s, (p : ℝ) ≤ X) →
        (∀ p ∈ s, ∃ σ : Gal(L/ℚ),
          (ZMod.unitsMap h (galEquivZMod N L σ) : ZMod (2 ^ (n + 2))) = -(p : ZMod _) ∧
          ((orderOf (σ.restrictNormal E) : ℝ) < x ^ δ ∨ Odd (orderOf (σ.restrictNormal E)))) →
        ∑ p ∈ s, log p / p ≤ 1 / x := by
  let d := max δ 0
  let b := max β 0
  let C := max A 0
  have hpos : 0 < 1 - (d + 2 * b) := sub_pos.mpr hexp
  have hscale := (tendsto_rpow_atTop hpos).eventually_ge_atTop (C * (1 + C))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hscale] with x hx hlarge
  intro N n _ L _ _ _ h E _ hE hn s X hlog hhi hs
  have hx₀ : 0 < x := by positivity
  by_cases hX : 1 ≤ X
  swap
  · have hz : ∑ p ∈ s, log p / p = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      have hp₀ : p = 0 := by
        by_contra! hn
        exact hX ((by exact_mod_cast Nat.pos_of_ne_zero hn : (1 : ℝ) ≤ p).trans (hhi p hp))
      simp [hp₀]
    rw [hz]
    positivity
  have : 0 ≤ log X := log_nonneg hX
  have hδ : x ^ δ ≤ x ^ d := rpow_le_rpow_of_exponent_le hx (le_max_left ..)
  have hlog' : log X ≤ C * x ^ b :=
    (hlog.trans (mul_le_mul_of_nonneg_right (le_max_left A 0) (by positivity))).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx (le_max_left β 0))
        (le_max_right A 0))
  have hlog'' : 1 + log X ≤ (1 + C) * x ^ b := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_rpow hx (le_max_right ..)) hlog'
  calc
    _ ≤ x ^ d * log X * (1 + log X) / (2 : ℝ) ^ n := by
      have hT : 1 ≤ x ^ d := one_le_rpow hx (le_max_right δ 0)
      refine sum_log_div_short_signed_frobenius_le h E hE hT hX hhi ?_
      intro p hp
      obtain ⟨σ, hσ, hr⟩ := hs p hp
      exact ⟨σ, hσ, hr.imp (fun hlt ↦ hlt.trans_le hδ) id⟩
    _ ≤ x ^ d * (C * x ^ b) * ((1 + C) * x ^ b) / x ^ 2 := by gcongr
    _ = C * (1 + C) * x ^ (d + 2 * b) / x ^ 2 := by
      calc
        _ = C * (1 + C) * (x ^ d * x ^ b * x ^ b) / x ^ 2 := by ring
        _ = _ := by rw [← rpow_add hx₀, ← rpow_add hx₀]; ring_nf
    _ ≤ x ^ (1 - (d + 2 * b)) * x ^ (d + 2 * b) / x ^ 2 := by gcongr
    _ = 1 / x := by
      rw [← rpow_add hx₀, sub_add_cancel, rpow_one, pow_two]
      field_simp

end TauCeti.FrobeniusRiesz
