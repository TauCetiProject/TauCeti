/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Coprime.Lemmas

import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.LocalRing

/-!
# Simultaneous units of two affine forms

For integer forms a + ut and b + vt, the number of admissible residue classes modulo g
factors over the prime powers dividing g. A prime dividing a slope or the determinant
removes one class. Every other prime removes two.

The prime-power step uses `ZMod.isUnit_prime_pow_iff_castHom_ne_zero` and
`ZMod.mul_card_filter_natCast_val`. The factorization uses `ZMod.equivPi` and
`ZMod.card_filter_forall_natCast_val`.
-/

public section

namespace DuffinSchaeffer

private theorem affine_ne_iff {K : Type*} [Field K] (a u t : K) (hu : u ≠ 0) :
    a + u * t ≠ 0 ↔ t ≠ -a / u := by
  have h : a + u * t = 0 ↔ t = -a / u := by
    rw [eq_div_iff hu, mul_comm t u]
    exact add_eq_zero_iff_eq_neg'
  exact not_congr h

/-- Local multiplicity for a pair of affine forms over the residue field. -/
private theorem card_prime_affine_units {p : ℕ} [Fact p.Prime] (a b u v : ZMod p)
    (huv : u ≠ 0 ∨ v ≠ 0) (ha : u = 0 → a ≠ 0) (hb : v = 0 → b ≠ 0) :
    (Finset.univ.filter (fun t : ZMod p ↦ a + u * t ≠ 0 ∧ b + v * t ≠ 0)).card =
      p - (if u * v * (a * v - b * u) = 0 then 1 else 2) := by
  classical
  by_cases hu : u = 0
  · have hv := huv.resolve_left (not_not.mpr hu)
    simp only [hu, zero_mul, add_zero, eq_true (ha hu), true_and, affine_ne_iff b v _ hv,
      Finset.filter_ne']
    simp [Finset.card_erase_of_mem]
  by_cases hv : v = 0
  · simp only [hv, zero_mul, add_zero, eq_true (hb hv), and_true, affine_ne_iff a u _ hu,
      Finset.filter_ne']
    simp [Finset.card_erase_of_mem]
  simp only [affine_ne_iff a u _ hu, affine_ne_iff b v _ hv]
  rw [← Finset.filter_filter, Finset.filter_ne', Finset.filter_ne']
  have hroot : -b / v = -a / u ↔ a * v - b * u = 0 := by
    rw [div_eq_div_iff hv hu, sub_eq_zero]
    simp [eq_comm]
  rw [Finset.card_erase_eq_ite]
  by_cases hd : a * v - b * u = 0 <;>
    simp [hu, hv, hd, Finset.card_erase_of_mem, hroot, Nat.sub_sub]

/-- Each admissible residue modulo p has exactly p^(k-1) lifts. -/
private theorem card_prime_pow_affine_units {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k ≠ 0)
    (a b u v : ZMod (p ^ k)) :
    let f := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
    (f u ≠ 0 ∨ f v ≠ 0) → (f u = 0 → f a ≠ 0) → (f v = 0 → f b ≠ 0) →
    (Finset.univ.filter (fun t ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card =
      (p - (if f (u * v * (a * v - b * u)) = 0 then 1 else 2)) * p ^ (k - 1) := by
  intro f huv ha hb
  have H := ZMod.mul_card_filter_natCast_val (m := p) (n := p ^ k) (dvd_pow_self p hk)
    (fun t ↦ f a + f u * t ≠ 0 ∧ f b + f v * t ≠ 0)
  have he : (Finset.univ.filter (fun t ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))) =
      Finset.univ.filter (fun t : ZMod (p ^ k) ↦
        f a + f u * (t.val : ZMod p) ≠ 0 ∧ f b + f v * (t.val : ZMod p) ≠ 0) := by
    ext t
    simp only [Finset.mem_filter, ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k hk,
      map_add, map_mul, f, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [he]
  refine Nat.eq_of_mul_eq_mul_left (NeZero.pos p) ?_
  rw [H, card_prime_affine_units _ _ _ _ huv ha hb, map_mul, map_mul, map_sub, map_mul,
    map_mul, mul_left_comm p, mul_pow_sub_one hk p, mul_comm]

private theorem card_prime_power_integer {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k ≠ 0)
    {a b u v : ℤ} (huv : IsCoprime u v) (hau : IsCoprime a u) (hbv : IsCoprime b v) :
    (Finset.univ.filter (fun t : ZMod (p ^ k) ↦
      IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card =
      (p - (if (p : ℤ) ∣ u * v * (a * v - b * u) then 1 else 2)) * p ^ (k - 1) := by
  have h := card_prime_pow_affine_units (p := p) k hk a b u v
  apply Eq.trans (h (by
    simpa using (huv.map (Int.castRingHom (ZMod p))).ne_zero_or_ne_zero) (by
    simpa using ((hau.map (Int.castRingHom (ZMod p))).ne_zero_or_ne_zero).resolve_right)
    (by simpa using ((hbv.map (Int.castRingHom (ZMod p))).ne_zero_or_ne_zero).resolve_right))
  simp [CharP.intCast_eq_zero_iff, ← Int.cast_mul, ← Int.cast_sub]

/-- Count the common unit values of two primitive integer affine forms with coprime slopes. -/
theorem card_integer_affine_units (g : ℕ) [NeZero g] {a b u v : ℤ}
    (huv : IsCoprime u v) (hau : IsCoprime a u) (hbv : IsCoprime b v) :
    (Finset.univ.filter (fun t : ZMod g ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card =
      ∏ p : g.primeFactors,
        (p.val - (if (p.val : ℤ) ∣ u * v * (a * v - b * u) then 1 else 2)) *
          p.val ^ (g.factorization p.val - 1) := by
  classical
  let m := fun p : g.primeFactors ↦ p.val ^ g.factorization p.val
  let e := ZMod.equivPi g (NeZero.ne g)
  let Q (p : g.primeFactors) (t : ZMod (m p)) := IsUnit (a + u * t) ∧ IsUnit (b + v * t)
  let (p : g.primeFactors) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let (p : g.primeFactors) : NeZero (m p) := by unfold m; infer_instance
  have hval (t : ZMod g) (p : g.primeFactors) : e t p = (t.val : ZMod (m p)) := by
    simp only [e, ZMod.equivPi_apply, ZMod.castHom_apply, ZMod.cast_eq_val]
  have he : (Finset.univ.filter (fun t : ZMod g ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))) =
      Finset.univ.filter (fun t : ZMod g ↦ ∀ p, Q p (t.val : ZMod (m p))) := by
    apply Finset.filter_congr
    intro t _
    rw [← isUnit_map_iff e (a + u * t), ← isUnit_map_iff e (b + v * t)]
    simp only [map_add, map_mul, map_intCast, Pi.isUnit_iff, Pi.add_apply, Pi.mul_apply,
      Pi.intCast_apply, hval, Q, forall_and]
  let count (n : ℕ) [NeZero n] :=
    (Finset.univ.filter fun t : ZMod n ↦ ∀ p, Q p (t.val : ZMod (m p))).card
  have hc : count g = count (∏ p, m p) := by
    congr 1
    exact Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne g)
  rw [he]
  refine hc.trans ((ZMod.card_filter_forall_natCast_val m
    g.pairwise_coprime_pow_primeFactors_factorization Q).trans ?_)
  apply Finset.prod_congr rfl
  intro p _
  exact card_prime_power_integer (p := p.val) (g.factorization p.val)
    (Nat.Prime.factorization_pos_of_dvd Fact.out (NeZero.ne g)
      (Nat.dvd_of_mem_primeFactors p.property)).ne' huv hau hbv

end DuffinSchaeffer
