/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.FiniteSum
public import Mathlib.NumberTheory.JacobiSum.Basic

/-!
# Greene's finite hypergeometric function and its comparison with `S_q`

This file begins HypergeometricMotives §4.12.  For a finite field `F`, Greene's binomial
coefficient is `(A over B) = B(-1)/q · J(A, B⁻¹)`, and Greene's `_{n+1}F_n` is the character
sum over `m ∈ ℤ/(q - 1)`.  The main theorem identifies it with the Katz sum `S_q` of §4.3:

`_{n+1}F_n(ω^a; ω^b | x) = ω(-1)^{Σ b_j} · q^{1-(n+1)} · (∏ g(a_i - (0::b)_i))⁻¹ · S_q(a, 0::b | x)`

for `x ≠ 0`, with `a` and `b` nonzero and disjoint modulo `q - 1`.
-/

public section

namespace TauCeti.Hypergeometric

variable {F : Type*} [Field F] [Fintype F]

/-- `q - 1`, the number of nonzero elements of `F`. -/
noncomputable abbrev qm (F : Type*) : ℕ := Nat.card F - 1

/-- `g(m) = gaussSum (ω ^ m) ψ` for `m : ℤ`. -/
noncomputable def gaussSumPow (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (m : ℤ) : ℂ :=
  gaussSum (ω ^ m) ψ

/-- Greene's binomial coefficient `(A over B) = B(-1)/q · J(A, B⁻¹)` (Definition 2.4). -/
noncomputable def greeneBinom (A B : MulChar F ℂ) : ℂ :=
  B (-1) / (Nat.card F : ℂ) * jacobiSum A B⁻¹

/-- Greene's `_{n+1}F_n(A_0, …, A_n; B_1, …, B_n | x)` (Definition 3.10), the sum over all
characters written as `ω^m`, `m ∈ ℤ/(q - 1)`. -/
noncomputable def greeneF (ω : MulChar F ℂ) {n : ℕ} (A : Fin (n + 1) → MulChar F ℂ)
    (B : Fin n → MulChar F ℂ) (x : F) : ℂ :=
  (Nat.card F : ℂ) / (qm F : ℂ) * ∑ m ∈ Finset.range (qm F),
    greeneBinom (A 0 * ω ^ m) (ω ^ m) *
      (∏ i : Fin n, greeneBinom (A i.succ * ω ^ m) (B i * ω ^ m)) * (ω ^ m) x

omit [Fintype F] in
private theorem mulChar_zpow_apply_of_ne_zero (ω : MulChar F ℂ) (z : ℤ) {x : F}
    (hx : x ≠ 0) : (ω ^ z) x = (ω x) ^ z := by
  let u : Fˣ := Units.mk0 x hx
  have hu : (u : F) = x := rfl
  rw [← hu, MulChar.zpow_apply_coe]
  rw [show ω ((u ^ z : Fˣ) : F) = (ω.toUnitHom (u ^ z) : ℂ) by rw [MulChar.coe_toUnitHom]]
  rw [map_zpow, Units.val_zpow_eq_zpow_val, MulChar.coe_toUnitHom, hu]

omit [Fintype F] in
private theorem mulChar_pow_apply_of_ne_zero (ω : MulChar F ℂ) (m : ℕ) {x : F}
    (hx : x ≠ 0) : (ω ^ m) x = (ω x) ^ m := by
  simpa using mulChar_zpow_apply_of_ne_zero ω (m : ℤ) hx

private theorem greeneBinom_pow (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hω : orderOf ω = qm F) (u v : ℤ)
    (huv : ((u - v : ℤ) : ZMod (qm F)) ≠ 0) :
    greeneBinom (ω ^ u) (ω ^ v) =
      (ω ^ v) (-1) / (Nat.card F : ℂ) *
        (gaussSumPow ω ψ u * gaussSumPow ω ψ (-v) / gaussSumPow ω ψ (u - v)) := by
  have hnot : ¬ (((orderOf ω : ℕ) : ℤ) ∣ (u - v)) := by
    rw [hω]
    intro h
    exact huv ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) (qm F)).mpr h)
  have hpow : ω ^ (u - v) ≠ 1 := by
    intro h
    exact hnot ((orderOf_dvd_iff_zpow_eq_one).mpr h)
  have hmul : ω ^ u * ω ^ (-v) = ω ^ (u - v) := by
    rw [← zpow_add, sub_eq_add_neg]
  have hJ := jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum (F := F) (F' := ℂ)
    (by simp) (χ := ω ^ u) (φ := ω ^ (-v))
    (by rw [hmul]; exact hpow) hψ
  rw [greeneBinom, ← zpow_neg]
  change (ω ^ v) (-1) / (Nat.card F : ℂ) * jacobiSum (ω ^ u) (ω ^ (-v)) = _
  rw [hJ, hmul, Nat.card_eq_fintype_card]
  simp only [gaussSumPow]

private theorem prod_zpow_const {ι : Type*} (s : Finset ι) (y : ℂ) (hy : y ≠ 0)
    (f : ι → ℤ) : (∏ i ∈ s, y ^ f i) = y ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hy]

private theorem greene_prod_expand (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hω : orderOf ω = qm F) {n : ℕ} (a b' : Fin (n + 1) → ℤ)
    (hne : ∀ i, ((a i - b' i : ℤ) : ZMod (qm F)) ≠ 0) (m : ℕ) :
    (∏ i : Fin (n + 1), greeneBinom (ω ^ (a i + m)) (ω ^ (b' i + m))) =
      ((∏ i : Fin (n + 1), (ω (-1)) ^ b' i) * (ω (-1)) ^ (m * (n + 1)) /
          (Fintype.card F : ℂ) ^ (n + 1)) *
        ((∏ i : Fin (n + 1), gaussSum (ω ^ (m + a i)) ψ) *
            (∏ i : Fin (n + 1), gaussSum (ω ^ (-m - b' i)) ψ) /
          (∏ i : Fin (n + 1), gaussSum (ω ^ (a i - b' i)) ψ)) := by
  have hbinom : ∀ i : Fin (n + 1),
      greeneBinom (ω ^ (a i + m)) (ω ^ (b' i + m)) =
        (ω (-1)) ^ b' i * (ω (-1)) ^ m / (Fintype.card F : ℂ) *
          (gaussSum (ω ^ (m + a i)) ψ * gaussSum (ω ^ (-m - b' i)) ψ /
            gaussSum (ω ^ (a i - b' i)) ψ) := by
    intro i
    have hu : ((a i + m - (b' i + m) : ℤ) : ZMod (qm F)) = (a i - b' i : ℤ) := by
      congr 1
      ring
    rw [greeneBinom_pow ω ψ hψ hω (a i + m) (b' i + m) (by rw [hu]; exact hne i)]
    have hB : ω ^ (b' i + m) = ω ^ b' i * ω ^ m := by
      rw [zpow_add, zpow_natCast]
    have hsign : (ω ^ b' i * ω ^ m) (-1) = (ω (-1)) ^ b' i * (ω (-1)) ^ m := by
      have hy : ω (-1) ≠ 0 :=
        MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
      calc
        (ω ^ b' i * ω ^ m) (-1) = (ω ^ (b' i + (m : ℤ))) (-1) := by rw [← hB]
        _ = (ω (-1)) ^ (b' i + (m : ℤ)) :=
          mulChar_zpow_apply_of_ne_zero ω (b' i + (m : ℤ)) (neg_ne_zero.mpr one_ne_zero)
        _ = (ω (-1)) ^ b' i * (ω (-1)) ^ m := by
          rw [zpow_add₀ hy, zpow_natCast]
    rw [hB, hsign, Nat.card_eq_fintype_card]
    simp only [gaussSumPow]
    rw [show a i + (m : ℤ) = (m : ℤ) + a i by ring,
      show -(b' i + (m : ℤ)) = -(m : ℤ) - b' i by ring,
      show (m : ℤ) + a i - (b' i + (m : ℤ)) = a i - b' i by ring]
  rw [Finset.prod_congr rfl (fun i _ => hbinom i)]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [prod_zpow_const _ _ (MulChar.apply_ne_zero_iff.mpr
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)))]
  have hpow : ((ω (-1)) ^ m) ^ (n + 1) = (ω (-1)) ^ (m * (n + 1)) := by
    rw [← pow_mul]
  rw [hpow]

private theorem greeneF_eq_sum (ω : MulChar F ℂ) {n : ℕ} (a : Fin (n + 1) → ℤ)
    (b : Fin n → ℤ) (x : F) :
    greeneF ω (fun i => ω ^ a i) (fun j => ω ^ b j) x =
      ((Fintype.card F : ℂ) / ((Fintype.card F - 1 : ℕ) : ℂ)) *
        ∑ m ∈ Finset.range (Fintype.card F - 1),
          (∏ i : Fin (n + 1),
            greeneBinom (ω ^ (a i + m)) (ω ^ ((Fin.cons (0 : ℤ) b : Fin (n + 1) → ℤ) i + m))) *
            (ω ^ m) x := by
  rw [greeneF]
  simp only [qm, Nat.card_eq_fintype_card]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [Fin.prod_univ_succ]
  have hA0 : ω ^ a 0 * ω ^ (m : ℤ) = ω ^ (a 0 + (m : ℤ)) := by
    rw [← zpow_add]
  rw [← zpow_natCast ω m]
  simp only [Fin.cons_zero, zero_add]
  rw [hA0]
  apply congrArg (fun z : ℂ => z * (ω ^ (m : ℤ)) x)
  apply congrArg (fun z : ℂ =>
    greeneBinom (ω ^ (a 0 + (m : ℤ))) (ω ^ (m : ℤ)) * z)
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fin.cons_succ]
  have hA : ω ^ a i.succ * ω ^ (m : ℤ) = ω ^ (a i.succ + (m : ℤ)) := by
    rw [← zpow_add]
  have hB : ω ^ b i * ω ^ (m : ℤ) = ω ^ (b i + (m : ℤ)) := by
    rw [← zpow_add]
  rw [hA, hB]

omit [Fintype F] in
private theorem greene_scalar (ω : MulChar F ℂ) {n m : ℕ} (x : F) :
    (ω (-1)) ^ (m * (n + 1)) * (ω x) ^ m = ω ((-1) ^ (n + 1) * x) ^ m := by
  rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_comm (n + 1) m]

private theorem greene_summand (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hω : orderOf ω = qm F) {n : ℕ} (a b' : Fin (n + 1) → ℤ)
    (hne : ∀ i, ((a i - b' i : ℤ) : ZMod (qm F)) ≠ 0) (x : F) (hx : x ≠ 0) (B : ℂ)
    (hB : (∏ i : Fin (n + 1), (ω (-1)) ^ b' i) = B) (m : ℕ) :
    (∏ i : Fin (n + 1), greeneBinom (ω ^ (a i + m)) (ω ^ (b' i + m))) * (ω ^ m) x =
      B * (Fintype.card F : ℂ) ^ (-(n + 1 : ℤ)) *
        ((∏ i : Fin (n + 1), gaussSum (ω ^ (a i - b' i)) ψ)⁻¹) *
        ((∏ i : Fin (n + 1), gaussSum (ω ^ (m + a i)) ψ) *
          (∏ i : Fin (n + 1), gaussSum (ω ^ (-m - b' i)) ψ) *
            ω ((-1) ^ (n + 1) * x) ^ m) := by
  rw [greene_prod_expand ω ψ hψ hω a b' hne m, hB, mulChar_pow_apply_of_ne_zero ω m hx]
  have hpow : (Fintype.card F : ℂ) ^ (-(n + 1 : ℤ)) =
      ((Fintype.card F : ℂ) ^ (n + 1))⁻¹ := by
    rw [zpow_neg, show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := F)).ne'
  rw [hpow]
  field_simp [hq0]
  rw [← greene_scalar ω x]
  ring

/-- **4.12**, Greene's comparison with the Katz sum `S_q`. -/
theorem greeneF_eq_katzSum (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hω : orderOf ω = qm F) {n : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin n → ℤ)
    (_hb : ∀ j, ((b j : ℤ) : ZMod (qm F)) ≠ 0) (ha : ∀ i, ((a i : ℤ) : ZMod (qm F)) ≠ 0)
    (hab : ∀ i j, ((a i : ℤ) : ZMod (qm F)) ≠ ((b j : ℤ) : ZMod (qm F)))
    (x : F) (hx : x ≠ 0) :
    greeneF ω (fun i => ω ^ a i) (fun j => ω ^ b j) x =
      (ω ^ (∑ j, b j)) (-1) * (Nat.card F : ℂ) ^ (1 - (n + 1 : ℤ)) *
        ((∏ i : Fin (n + 1), gaussSumPow ω ψ (a i - (Fin.cons (0 : ℤ) b : Fin (n + 1) → ℤ) i))⁻¹) *
        katzSum ω ψ (Multiset.map a Finset.univ.val)
          (Multiset.map (Fin.cons (0 : ℤ) b : Fin (n + 1) → ℤ) Finset.univ.val) x := by
  classical
  let b' : Fin (n + 1) → ℤ := Fin.cons 0 b
  have hb'ne : ∀ i : Fin (n + 1), ((a i - b' i : ℤ) : ZMod (qm F)) ≠ 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [b', Fin.cons_zero, sub_zero] using ha 0
    · intro j
      simpa [b', Fin.cons_succ, sub_eq_zero] using hab j.succ j
  have hsum_b' : (∑ i : Fin (n + 1), b' i) = ∑ j, b j := by
    rw [Fin.sum_univ_succ]
    simp [b', Fin.cons_zero, Fin.cons_succ]
  have hB : (∏ i : Fin (n + 1), (ω (-1)) ^ b' i) = (ω ^ (∑ j, b j)) (-1) := by
    rw [prod_zpow_const _ _ (MulChar.apply_ne_zero_iff.mpr
      (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))), hsum_b',
      mulChar_zpow_apply_of_ne_zero ω (∑ j, b j) (neg_ne_zero.mpr one_ne_zero)]
  rw [greeneF_eq_sum, katzSum_def]
  simp only [Multiset.map_map, Function.comp_def, Multiset.card_map,
    Nat.card_eq_fintype_card, Finset.prod_map_val]
  rw [Finset.sum_congr rfl (fun m _ => greene_summand ω ψ hψ hω a b' hb'ne x hx _ hB m)]
  rw [← Finset.mul_sum]
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := F)).ne'
  have hqm0 : ((Fintype.card F - 1 : ℕ) : ℂ) ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    exact_mod_cast (show Fintype.card F - 1 ≠ 0 by omega)
  have hz : (Fintype.card F : ℂ) ^ (1 - (n + 1 : ℤ)) =
      (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (-(n + 1 : ℤ)) := by
    rw [show (1 : ℤ) - (n + 1 : ℤ) = 1 + (-(n + 1 : ℤ)) by ring, zpow_add₀ hq0, zpow_one]
  rw [hz]
  field_simp [hq0, hqm0]
  simp only [b', gaussSumPow]
  have hcard : (Finset.univ : Finset (Fin (n + 1))).val.card = n + 1 := by simp
  rw [hcard]
  rw [mul_comm ((-1) ^ (n + 1)) x]

end TauCeti.Hypergeometric
