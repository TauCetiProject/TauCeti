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
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Simultaneous units of two affine forms

For integer forms a + ut and b + vt, the number of admissible residue classes modulo g
factors over the prime powers dividing g. A prime dividing a slope or the determinant
removes one class. Every other prime removes two.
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
    have H : (Finset.univ.filter (fun t : ZMod p ↦ a + u * t ≠ 0 ∧ b + v * t ≠ 0)) =
        Finset.univ.erase (-b / v) := by
      ext t
      simp [hu, ha hu, affine_ne_iff b v t hv]
    rw [H]; simp [hu, Finset.card_erase_of_mem]
  by_cases hv : v = 0
  · have H : (Finset.univ.filter (fun t : ZMod p ↦ a + u * t ≠ 0 ∧ b + v * t ≠ 0)) =
        Finset.univ.erase (-a / u) := by
      ext t
      simp [hv, hb hv, affine_ne_iff a u t hu]
    rw [H]; simp [hv, Finset.card_erase_of_mem]
  have H : (Finset.univ.filter (fun t : ZMod p ↦ a + u * t ≠ 0 ∧ b + v * t ≠ 0)) =
      (Finset.univ.erase (-a / u)).erase (-b / v) := by
    ext t
    simp [affine_ne_iff a u t hu, affine_ne_iff b v t hv, and_comm]
  have hroot : -b / v = -a / u ↔ a * v - b * u = 0 := by
    rw [div_eq_div_iff hv hu, sub_eq_zero]
    simp [eq_comm]
  rw [H, Finset.card_erase_eq_ite]
  by_cases hd : a * v - b * u = 0 <;>
    simp [hu, hv, hd, Finset.card_erase_of_mem, hroot, Nat.sub_sub]

/-- Every residue modulo a divisor has the same number of lifts. -/
private theorem card_cast_preimage {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (s : Finset (ZMod m)) :
    (Finset.univ.filter (fun t : ZMod n ↦ ZMod.castHom h (ZMod m) t ∈ s)).card =
      s.card * (n / m) := by
  classical
  let f := (ZMod.castHom h (ZMod m)).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective h
  have hker : Nat.card f.ker = n / m := by
    have H := AddSubgroup.card_ker_mul_card_of_surjective hf
    simpa [Nat.card_eq_fintype_card, Nat.mul_div_cancel _ (NeZero.pos m)] using
      congrArg (· / m) H
  let pre := Finset.univ.filter fun t : ZMod n ↦ f t ∈ s
  have H (b : ZMod m) (hb : b ∈ s) :
      (pre.filter (fun t ↦ f t = b)).card = n / m := by
    have he : pre.filter (fun t ↦ f t = b) = Finset.univ.filter (fun t ↦ f t = b) := by
      ext t
      simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun heq ↦ heq.symm ▸ hb
    rw [he, ← Fintype.card_subtype]
    have e := AddMonoidHom.fiberEquivKerOfSurjective hf b
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr e).trans hker
  change pre.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := pre) (t := s)
    (fun _ hx ↦ (Finset.mem_filter.mp hx).2)]
  calc
    _ = ∑ _b ∈ s, n / m := Finset.sum_congr rfl H
    _ = _ := by simp

/-- Local unit testing reduces modulo the residue characteristic. -/
private theorem isUnit_iff_reduce_ne_zero {p : ℕ} [hp : Fact p.Prime] (k : ℕ)
    (x : ZMod (p ^ (k + 1))) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) x ≠ 0 := by
  have h := ZMod.isUnit_natCast_iff_not_dvd_pow (a := x.val) (d := k + 1) hp.out (Nat.succ_pos k)
  rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]
  exact h.trans (not_congr (ZMod.natCast_eq_zero_iff x.val p)).symm

/-- Exact prime-power multiplicity, including the case of one nonunit slope. -/
private theorem card_prime_pow_affine_units {p : ℕ} [Fact p.Prime] (k : ℕ)
    (a b u v : ZMod (p ^ (k + 1))) :
    let f := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
    (f u ≠ 0 ∨ f v ≠ 0) → (f u = 0 → f a ≠ 0) → (f v = 0 → f b ≠ 0) →
    (Finset.univ.filter (fun t ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card =
      (p - (if f (u * v * (a * v - b * u)) = 0 then 1 else 2)) * p ^ k := by
  intro f huv ha hb
  let s := Finset.univ.filter fun t : ZMod p ↦ f a + f u * t ≠ 0 ∧ f b + f v * t ≠ 0
  have H : (Finset.univ.filter (fun t ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))) =
      Finset.univ.filter (fun t ↦ f t ∈ s) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, isUnit_iff_reduce_ne_zero k,
      f, map_add, map_mul]
  rw [H, card_cast_preimage, card_prime_affine_units _ _ _ _ huv ha hb]
  simp [f, pow_succ, Nat.mul_div_cancel _ (NeZero.pos p)]

/-- Counting simultaneous unit values of two affine forms commutes with CRT decomposition. -/
private theorem card_affine_units_crt {ι : Type*} [Fintype ι] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hc : Pairwise (fun i j ↦ (m i).Coprime (m j))) [NeZero (∏ i, m i)]
    (a b u v : ZMod (∏ i, m i)) :
    let e := ZMod.prodEquivPi m hc
    (Finset.univ.filter (fun t ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card =
      ∏ i, (Finset.univ.filter (fun t : ZMod (m i) ↦
        IsUnit (e a i + e u i * t) ∧ IsUnit (e b i + e v i * t))).card := by
  classical
  intro e
  let P (t : ZMod (∏ i, m i)) := IsUnit (a + u * t) ∧ IsUnit (b + v * t)
  let Q (i : ι) (t : ZMod (m i)) := IsUnit (e a i + e u i * t) ∧ IsUnit (e b i + e v i * t)
  have H (t : ZMod (∏ i, m i)) : P t ↔ ∀ i, Q i (e t i) := by
    change (IsUnit (a + u * t) ∧ IsUnit (b + v * t)) ↔ _
    rw [← isUnit_map_iff e (a + u * t), ← isUnit_map_iff e (b + v * t)]
    simp only [map_add, map_mul, Pi.isUnit_iff, Pi.add_apply, Pi.mul_apply, Q, forall_and]
  have E : {t // P t} ≃ ∀ i, {x // Q i x} :=
    (e.toEquiv.subtypeEquiv H).trans Equiv.subtypePiEquivPi
  simpa only [Fintype.card_pi, Fintype.card_subtype, P, Q] using Fintype.card_congr E

/-- Local density product for simultaneous affine units over a product of prime powers. -/
private theorem card_prime_power_product_affine_units {ι : Type*} [Fintype ι] (p k : ι → ℕ)
    [∀ i, Fact (p i).Prime]
    (hc : Pairwise fun i j ↦ (p i ^ (k i + 1)).Coprime (p j ^ (k j + 1)))
    [NeZero (∏ i, p i ^ (k i + 1))] (a b u v : ZMod (∏ i, p i ^ (k i + 1))) :
    let e := ZMod.prodEquivPi (fun i ↦ p i ^ (k i + 1)) hc
    let f := fun i ↦ ZMod.castHom (dvd_pow_self (p i) (Nat.succ_ne_zero (k i))) (ZMod (p i))
    (∀ i, f i (e u i) ≠ 0 ∨ f i (e v i) ≠ 0) →
    (∀ i, f i (e u i) = 0 → f i (e a i) ≠ 0) →
    (∀ i, f i (e v i) = 0 → f i (e b i) ≠ 0) →
    (Finset.univ.filter (fun t ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card =
      ∏ i, (p i - (if f i (e (u * v * (a * v - b * u)) i) = 0 then 1 else 2)) * p i ^ k i := by
  intro e f huv ha hb
  rw [card_affine_units_crt _ hc]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [map_mul, map_sub, Pi.mul_apply, Pi.sub_apply] using
    card_prime_pow_affine_units (k i) (e a i) (e b i) (e u i) (e v i) (huv i) (ha i) (hb i)

private theorem integer_affine_product {ι : Type*} [Fintype ι] (p k : ι → ℕ)
    [∀ i, Fact (p i).Prime]
    (hc : Pairwise fun i j ↦ (p i ^ (k i + 1)).Coprime (p j ^ (k j + 1)))
    [NeZero (∏ i, p i ^ (k i + 1))] {a b u v : ℤ}
    (huv : IsCoprime u v) (hau : IsCoprime a u) (hbv : IsCoprime b v) :
    (Finset.univ.filter (fun t : ZMod (∏ i, p i ^ (k i + 1)) ↦
      IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card =
      ∏ i, (p i - (if (p i : ℤ) ∣ u * v * (a * v - b * u) then 1 else 2)) * p i ^ k i := by
  have H := card_prime_power_product_affine_units p k hc a b u v
  apply Eq.trans (H (fun i ↦ by
    simpa [ZMod.prodEquivPi_apply] using
      (huv.map (Int.castRingHom (ZMod (p i)))).ne_zero_or_ne_zero) (fun i ↦ by
    simpa [ZMod.prodEquivPi_apply] using
      ((hau.map (Int.castRingHom (ZMod (p i)))).ne_zero_or_ne_zero).resolve_right)
    (fun i ↦ by
    simpa [ZMod.prodEquivPi_apply] using
      ((hbv.map (Int.castRingHom (ZMod (p i)))).ne_zero_or_ne_zero).resolve_right))
  apply Finset.prod_congr rfl
  intro i _
  simp [ZMod.prodEquivPi_apply, CharP.intCast_eq_zero_iff, ← Int.cast_mul, ← Int.cast_sub]

/-- Count the common unit values of two primitive integer affine forms with coprime slopes. -/
theorem card_integer_affine_units (g : ℕ) [NeZero g] {a b u v : ℤ}
    (huv : IsCoprime u v) (hau : IsCoprime a u) (hbv : IsCoprime b v) :
    (Finset.univ.filter (fun t : ZMod g ↦ IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card =
      ∏ p : g.primeFactors,
        (p.val - (if (p.val : ℤ) ∣ u * v * (a * v - b * u) then 1 else 2)) *
          p.val ^ (g.factorization p.val - 1) := by
  let k := fun p : g.primeFactors ↦ g.factorization p.val - 1
  let (p : g.primeFactors) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hk (p : g.primeFactors) : k p + 1 = g.factorization p.val :=
    Nat.sub_add_cancel (Nat.Prime.factorization_pos_of_dvd (Fact.out) (NeZero.ne g)
      (Nat.dvd_of_mem_primeFactors p.property))
  have hc : Pairwise fun i j : g.primeFactors ↦
      (i.val ^ (k i + 1)).Coprime (j.val ^ (k j + 1)) := by
    simpa only [hk] using g.pairwise_coprime_pow_primeFactors_factorization
  have hprod : ∏ i : g.primeFactors, i.val ^ (k i + 1) = g := by
    simpa only [hk] using (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne g)).symm
  let : NeZero (∏ i : g.primeFactors, i.val ^ (k i + 1)) := ⟨by rw [hprod]; exact NeZero.ne g⟩
  have H := integer_affine_product (fun p : g.primeFactors ↦ p.val) k hc huv hau hbv
  let C (n : ℕ) := Nat.card {t : ZMod n // IsUnit (a + u * t) ∧ IsUnit (b + v * t)}
  have count (n : ℕ) [NeZero n] : C n = (Finset.univ.filter (fun t : ZMod n ↦
      IsUnit (a + u * t) ∧ IsUnit (b + v * t))).card := by
    simp only [C, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    _ = C g := (count g).symm
    _ = C (∏ i : g.primeFactors, i.val ^ (k i + 1)) := congrArg C hprod.symm
    _ = _ := (count _).trans H

end DuffinSchaeffer
