/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.FrobeniusRiesz.GainComparison
import TauCeti.NumberTheory.FrobeniusRiesz.LargePrimeTail
import TauCeti.NumberTheory.FrobeniusRiesz.Unserved
import TauCeti.RepresentationTheory.LinearCharacter.QuadraticCoset

/-!
# From local gain bounds to the Frobenius Riesz inequality

The loss in comparing a capped Frobenius prime sum with the net divisibility gain has three
parts: the inert primes up to the gain cutoff, the inert tail, and the exceptional ramified
prime. Below the cutoff the unserved tops are charged in full; this includes a dropped prime
by taking all its tops to be unserved. The tail and exceptional prime each cost at most the
base weight per top and lift.

The primewise decomposition follows Levent Alpöge's
`Formalism.RankGapBounds.WeightedMeanData.Data.LoP` in
[`MeanBoundSecondForm.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
-/

public section

open Finset Filter

namespace Finset

open scoped Classical in
/-- Sum a local gain comparison for odd prime-power ramps. At each prime in `P`, the
comparison charges the entire ramps on `missed p` in addition to the local loss.
Only these charged ramps need the size and sign bounds. The weighted count of charged
ramps and the weighted sum of the local losses give separate bounds for the two costs. -/
theorem sum_log_mul_frobenius_deficits_le {ι κ : Type*} (P : Finset ℕ) (J : Finset ι) (T : Finset κ)
    (missed : ℕ → Finset κ) (cutoff : ℕ → ℕ) (a : κ → ℝ) (w : ℕ → ι → κ → ℕ → ℝ)
    (gain loss : ℕ → ℝ) {x b B C : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b)
    (ha : ∀ p ∈ P, ∀ t ∈ missed p, a t ≤ (x + 1) * b)
    (hw : ∀ p ∈ P, ∀ j ∈ J, ∀ t ∈ missed p, ∀ k ∈ (Icc 1 (cutoff p)).filter Odd,
      0 ≤ w p j t k) :
    let ramp := fun (p : ℕ) j t ↦ ∑ k ∈ (Icc 1 (cutoff p)).filter Odd,
      max (a t / (p : ℝ) ^ k - w p j t k) 0
    (∀ p ∈ P, (∑ j ∈ J, ∑ t ∈ T, ramp p j t) - gain p ≤
      loss p + ∑ j ∈ J, ∑ t ∈ missed p, ramp p j t) →
    (∑ p ∈ P, (2 * Real.log p) * loss p) ≤ C * (J.card * T.card * b) →
    (∑ p ∈ P, (Real.log p / p) * (missed p).card) ≤ B * T.card / x →
    (∑ p ∈ P, (2 * Real.log p) * ((∑ j ∈ J, ∑ t ∈ T, ramp p j t) - gain p)) ≤
      (C + (16 / 3) * B) * (J.card * T.card * b) := by
  intro ramp hlocal hloss hcount
  have hm := P.sum_unserved_frobenius_ramps_le J missed cutoff a w (A := (x + 1) * b)
    (by positivity) ha hw
  have hB : 0 ≤ B * T.card / x := (sum_nonneg fun p _ ↦ by positivity).trans hcount
  calc
    _ ≤ (∑ p ∈ P, (2 * Real.log p) * loss p) +
        ∑ p ∈ P, (2 * Real.log p) * ∑ j ∈ J, ∑ t ∈ missed p, ramp p j t := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun p hp ↦ by rw [← mul_add]; gcongr; exact hlocal p hp
    _ ≤ C * (J.card * T.card * b) +
        (8 / 3 : ℝ) * J.card * ((x + 1) * b) * (B * T.card / x) :=
      add_le_add hloss (hm.trans (mul_le_mul_of_nonneg_left hcount (by positivity)))
    _ ≤ _ := by
      rw [add_mul C]
      apply add_le_add_right
      calc
        _ ≤ (8 / 3 : ℝ) * J.card * ((2 * x) * b) * (B * T.card / x) := by gcongr; linarith
        _ = _ := by field_simp [ne_of_gt (zero_lt_one.trans_le hx)]; ring

end Finset

namespace TauCeti

open scoped Classical in
/-- Under split ramification, bound the doubled off-kernel Riesz sum minus the logarithmic
net gain. The cutoff in the scale `x` is uniform in the cyclotomic quotient, lift and top sets,
and all caps. The inert primes up to `X` have local deficits bounded by an error `loss p`
plus the entire contribution from `missed p`, a subset of the tops `T`. The summed weighted
error budget is `C` per top and lift in units of `b`; the weighted count of missed tops costs
at most `B * #T / x`. On a dropped prime set `gain p = loss p = 0` and `missed p = T`.
Gain is counted only at the inert primes up to `X` (the set `low`): it vanishes at every other
prime up to `M`, including `d`, the split primes, the primes ramified into `q.ker`, and all primes
beyond `X`. -/
theorem eventually_sum_frobeniusRieszSum_sub_netGain_le (L : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {N : ℕ} [NeZero N] {G K ι κ : Type*} [Group G] [Fintype G] [CommRing K] [IsDomain K]
        (f : (ZMod N)ˣ →* G) (q : G →* Kˣ), q * q = 1 →
      ∀ {M d : ℕ}, d.Prime → ∀ (g : ℕ → G),
      (∀ {p} (hp : p.Prime), p ≤ M → g p ∈ f.frobeniusCoset hp 1) →
      ∀ {σ : G}, (f.cyclotomicInertia d : Set G) = {1, σ} → q σ ≠ 1 →
      (∀ p ∈ Nat.primesLE M, p ≠ d → f.cyclotomicInertia p ≠ ⊥ →
        f.cyclotomicInertia p ≤ q.ker ∧ q (g p) = 1) →
      ∀ (J : Finset ι) (T : Finset κ) (a : κ → ℝ) (w : ι → κ → G → ℝ)
        (gain loss : ℕ → ℝ) (missed : ℕ → Finset κ) {X b B C : ℝ},
      x ≤ X → Real.log (2 * X) ≤ L * x ^ δ → x ^ 2 ≤ (d : ℝ) → 0 ≤ b →
      (∀ t ∈ T, a t ≤ (x + 1) * b) →
      (∀ j ∈ J, ∀ t ∈ T, ∀ z, q z ≠ 1 → 0 < w j t z) →
      (∀ j ∈ J, ∀ t ∈ T, ∀ z, q z ≠ 1 → ⌊a t / w j t z⌋₊ ≤ M) →
      let inert := (Nat.primesLE M).filter fun p ↦ f.cyclotomicInertia p = ⊥ ∧ q (g p) ≠ 1
      let low := inert.filter fun p : ℕ ↦ (p : ℝ) ≤ X
      let ramp := fun (p : ℕ) j t ↦ ∑ k ∈ (Icc 1 (p.log M)).filter Odd,
        max (a t / (p : ℝ) ^ k - w j t (g p ^ k)) 0
      (∀ p ∈ Nat.primesLE M, p ∉ low → gain p = 0) →
      (∀ p ∈ inert, X < (p : ℝ) → ∀ j ∈ J, ∀ t ∈ T,
        ∀ k ∈ (Icc 1 (p.log M)).filter Odd, x * b / X ≤ w j t (g p ^ k)) →
      (∀ p ∈ low, missed p ⊆ T) →
      (∀ p ∈ low, (∑ j ∈ J, ∑ t ∈ T, ramp p j t) - gain p ≤
        loss p + ∑ j ∈ J, ∑ t ∈ missed p, ramp p j t) →
      (∑ p ∈ low, (2 * Real.log p) * loss p) ≤ C * (J.card * T.card * b) →
      (∑ p ∈ low, (Real.log p / p) * (missed p).card) ≤ B * T.card / x →
      (∑ j ∈ J, ∑ t ∈ T, 2 * f.frobeniusRieszSum (univ.filter fun z ↦ q z ≠ 1) (w j t) (a t)) -
        (∑ p ∈ Nat.primesLE M, (2 * Real.log p) * gain p) ≤
        (C + (16 / 3) * B + 2) * (J.card * T.card * b) := by
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    TauCeti.eventually_sum_prime_power_max_div_sub_zero_tail_le L hδ zero_lt_one] with x hx htail
  intro N _ G K ι κ _ _ _ _ f q hq M d hd g hg σ hI hσ hsplit J T a w gain loss missed
    X b B C hX hlog hdsize hb ha hw hM inert low ramp hgain hcap hsub hlocal hloss hcount
  have hpair := f.sum_frobeniusRieszSum_sub_netGain_eq q hq hd g hg hI hσ hsplit (J ×ˢ T)
    (fun i ↦ w i.1 i.2) (fun i ↦ a i.2)
    (fun i hi ↦ hw i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2)
    (fun i hi ↦ hM i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2) gain
    (fun p hp hn ↦ hgain p hp fun hm ↦ hn (mem_filter.mp (mem_filter.mp hm).1).2)
  simp only [sum_product, Nat.cast_pow] at hpair
  have hodd (p : ℕ) (hp : p ∈ inert) (k : ℕ) (hk : Odd k) : q (g p ^ k) ≠ 1 := by
    have hn := (mem_filter.mp hp).2.2
    have he := (q.apply_eq_one_or_eq_neg_one_of_mul_self_eq_one hq (g p)).resolve_left hn
    simpa only [map_pow, he, hk.neg_one_pow] using hn
  have hbelow := low.sum_log_mul_frobenius_deficits_le J T missed (fun p ↦ p.log M) a
    (fun p j t k ↦ w j t (g p ^ k)) gain loss (by linarith) hb
    (fun p hp t ht ↦ ha t (hsub p hp ht))
    (fun p hp j hj t ht k hk ↦ (hw j hj t (hsub p hp ht) _
      (hodd p (mem_filter.mp hp).1 k (mem_filter.mp hk).2)).le) hlocal hloss hcount
  have hhigh : (∑ p ∈ (inert.filter fun p : ℕ ↦ X < (p : ℝ)), (2 * Real.log p) *
      ((∑ j ∈ J, ∑ t ∈ T, ramp p j t) - gain p)) ≤ J.card * T.card * b := by
    calc
      _ = ∑ p ∈ inert.filter (fun p : ℕ ↦ X < (p : ℝ)), ∑ j ∈ J, ∑ t ∈ T,
            (2 * Real.log p) * ramp p j t := by
        refine sum_congr rfl fun p hp ↦ ?_
        simp only [hgain p (mem_filter.mp (mem_filter.mp hp).1).1
          (fun h ↦ (mem_filter.mp hp).2.not_ge (mem_filter.mp h).2), sub_zero, mul_sum]
      _ = ∑ j ∈ J, ∑ t ∈ T, ∑ p ∈ inert.filter (fun p : ℕ ↦ X < (p : ℝ)),
            (2 * Real.log p) * ramp p j t := by
        rw [sum_comm (t := J)]
        exact sum_congr rfl fun _ _ ↦ sum_comm
      _ ≤ ∑ _j ∈ J, ∑ _t ∈ T, b := by
        refine sum_le_sum fun j hj ↦ sum_le_sum fun t ht ↦ ?_
        have hS : (Nat.primesLE M).filter (fun p : ℕ ↦ p ∈ inert ∧ X < (p : ℝ)) =
            inert.filter (fun p : ℕ ↦ X < (p : ℝ)) := by ext; simp [inert, and_assoc, and_left_comm]
        simpa only [hS, ramp, Nat.cast_pow, one_mul] using
          htail inert M (fun p k ↦ w j t (g p ^ k)) hX hlog hb
            ((ha t ht).trans_eq (by field_simp [ne_of_gt (by linarith : 0 < x)]))
            (fun p _ hp hpx k hk ho ↦ hcap p hp hpx j hj t ht k (mem_filter.mpr ⟨hk, ho⟩))
      _ = _ := by simp [mul_assoc]
  have hexception := J.sum_exceptional_frobenius_ramps_le T (d.log M) a
    (fun j t k ↦ w j t (if q (g d ^ k) = 1 then g d ^ k * σ else g d ^ k)) hx hdsize hb ha
    (fun j hj t ht k _ ↦ (hw j hj t ht _ (by
      split_ifs with he
      · simpa only [map_mul, he, one_mul] using hσ
      · exact he)).le)
  rw [hpair, ← sum_filter_add_sum_filter_not inert (fun p : ℕ ↦ (p : ℝ) ≤ X)]
  simp only [not_le]
  linarith only [hbelow, hhigh, hexception]

end TauCeti
