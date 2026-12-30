/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.FiniteSum
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Periodic
import TauCeti.NumberTheory.MulChar.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Shift and swap symmetries of finite hypergeometric sums

This file proves the shift and swap symmetries of the finite hypergeometric sums of
`FiniteSum.lean`. For a finite field `F`, multiplicative and additive characters `ω`, `ψ`,
integer parameter multisets `a`, `b` of equal cardinality `d` and `t ∈ Fˣ`, these sums satisfy
the shift

`ω((-1)^d t)^μ · S_q(a + μ, b + μ | t) = S_q(a, b | t)`

and the swap

`H_q(a, b | t) = H_q(-b, -a | 1/t)`.

The shift uses the periodicity of `ω((-1)^d t)^m` modulo `q - 1`, reindexing `m ↦ m - μ`; the
swap reindexes `m ↦ -m` and the normalizing product `∏ᵢ g(aᵢ) g(-bᵢ)` is invariant under
`(a, b) ↦ (-b, -a)`.  The sign in the shift is the corrected form of Beukers–Cohen–Mellit
Theorem 3.4 (for `d μ` odd the printed `ω(t)^μ` is not correct).
-/

public section

namespace TauCeti.Hypergeometric

open Finset

variable {F : Type*} [Field F] [Fintype F]

/-! ### Periodic sums over `Finset.range n` -/

/-- A sum over `range n` of a function with period `n` is invariant under an integer shift. -/
private theorem sum_range_periodic {n : ℕ} [NeZero n] (f : ℤ → ℂ)
    (hf : Function.Periodic f (n : ℤ)) (μ : ℤ) :
    ∑ m ∈ Finset.range n, f ((m : ℤ) + μ) = ∑ m ∈ Finset.range n, f (m : ℤ) := by
  obtain ⟨g, hg⟩ := Function.periodic_natCast_iff_exists_zmod.1 hf
  have hshift : ∀ x : ZMod n, f ((x.val : ℤ) + μ) = g (x + (μ : ZMod n)) := fun x => by
    rw [hg, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hbase : ∀ x : ZMod n, f (x.val : ℤ) = g x := fun x => by
    rw [hg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← ZMod.sum_val_eq_sum_range (fun i : ℕ => f ((i : ℤ) + μ)),
    ← ZMod.sum_val_eq_sum_range (fun i : ℕ => f (i : ℤ))]
  simp only [hshift, hbase]
  exact Equiv.sum_comp (Equiv.addRight (μ : ZMod n)) g

/-- A sum over `range n` of a periodic function is invariant under negation of the index. -/
private theorem sum_range_neg_periodic {n : ℕ} [NeZero n] (f : ℤ → ℂ)
    (hf : Function.Periodic f (n : ℤ)) :
    ∑ m ∈ Finset.range n, f (-(m : ℤ)) = ∑ m ∈ Finset.range n, f (m : ℤ) := by
  obtain ⟨g, hg⟩ := Function.periodic_natCast_iff_exists_zmod.1 hf
  have hneg : ∀ x : ZMod n, f (-(x.val : ℤ)) = g (-x) := fun x => by
    rw [hg, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hbase : ∀ x : ZMod n, f (x.val : ℤ) = g x := fun x => by
    rw [hg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← ZMod.sum_val_eq_sum_range (fun i : ℕ => f (-(i : ℤ))),
    ← ZMod.sum_val_eq_sum_range (fun i : ℕ => f (i : ℤ))]
  simp only [hneg, hbase]
  exact Equiv.sum_comp (Equiv.neg (ZMod n)) g

/-! ### Periodicity of characters -/

/-- The integer powers of a character are periodic with period `#F - 1`. -/
private theorem mulChar_zpow_card_sub_one {ω : MulChar F ℂ} :
    Function.Periodic (fun k : ℤ => ω ^ k) ((Fintype.card F - 1 : ℕ) : ℤ) := by
  intro k
  change ω ^ (k + ((Fintype.card F - 1 : ℕ) : ℤ)) = ω ^ k
  rw [zpow_add, zpow_natCast, ω.pow_card_sub_one_eq_one, mul_one]

private theorem mulChar_apply_pow_card_sub_one {ω : MulChar F ℂ}
    {x : F} (hx : x ≠ 0) : (ω x) ^ (Fintype.card F - 1) = 1 := by
  rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one]

private theorem mulChar_apply_zpow_periodic {ω : MulChar F ℂ}
    {x : F} (hx : x ≠ 0) (k : ℤ) :
    (ω x) ^ (k + ((Fintype.card F - 1 : ℕ) : ℤ)) = (ω x) ^ k := by
  have hx' : ω x ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hx)
  rw [zpow_add₀ hx', zpow_natCast, mulChar_apply_pow_card_sub_one hx, mul_one]

private noncomputable def katzSummand (ω : MulChar F ℂ) (ψ : AddChar F ℂ)
    (a b : Multiset ℤ) (x : F) (k : ℤ) : ℂ :=
  (a.map fun aᵢ => gaussSum (ω ^ (k + aᵢ)) ψ).prod *
    (b.map fun bᵢ => gaussSum (ω ^ (-k - bᵢ)) ψ).prod * (ω x) ^ k

private theorem katzSummand_periodic (ω : MulChar F ℂ) (ψ : AddChar F ℂ)
    (a b : Multiset ℤ) {x : F} (hx : x ≠ 0) :
    Function.Periodic (katzSummand ω ψ a b x) ((Fintype.card F - 1 : ℕ) : ℤ) := by
  intro k
  have hA : ∀ aᵢ : ℤ, gaussSum (ω ^ (k + (Fintype.card F - 1 : ℕ) + aᵢ)) ψ =
      gaussSum (ω ^ (k + aᵢ)) ψ := by
    intro aᵢ
    congr 1
    rw [show k + (Fintype.card F - 1 : ℕ) + aᵢ =
      (k + aᵢ) + ((Fintype.card F - 1 : ℕ) : ℤ) by ring]
    exact mulChar_zpow_card_sub_one (ω := ω) (k + aᵢ)
  have hB : ∀ bᵢ : ℤ, gaussSum (ω ^ (-(k + (Fintype.card F - 1 : ℕ)) - bᵢ)) ψ =
      gaussSum (ω ^ (-k - bᵢ)) ψ := by
    intro bᵢ
    congr 1
    rw [show -(k + (Fintype.card F - 1 : ℕ)) - bᵢ =
      (-k - bᵢ) - ((Fintype.card F - 1 : ℕ) : ℤ) by ring]
    exact (mulChar_zpow_card_sub_one (ω := ω)).sub_eq (-k - bᵢ)
  have hmapA : (a.map fun aᵢ => gaussSum (ω ^ (k + (Fintype.card F - 1 : ℕ) + aᵢ)) ψ) =
      a.map fun aᵢ => gaussSum (ω ^ (k + aᵢ)) ψ :=
    Multiset.map_congr rfl fun aᵢ _ => hA aᵢ
  have hmapB : (b.map fun bᵢ => gaussSum (ω ^ (-(k + (Fintype.card F - 1 : ℕ)) - bᵢ)) ψ) =
      b.map fun bᵢ => gaussSum (ω ^ (-k - bᵢ)) ψ :=
    Multiset.map_congr rfl fun bᵢ _ => hB bᵢ
  have hscalar : (ω x) ^ (k + ((Fintype.card F - 1 : ℕ) : ℤ)) = (ω x) ^ k :=
    mulChar_apply_zpow_periodic hx k
  dsimp [katzSummand]
  rw [hmapA, hmapB, hscalar]

/-! ### The shift `katzSum_shift` -/

private theorem katzSum_shift_term (ω : MulChar F ℂ) (ψ : AddChar F ℂ)
    (a b : Multiset ℤ) {x : F} (hx : x ≠ 0) (μ : ℤ) (m : ℕ) :
    ω x ^ μ * (((a.map (· + μ)).map (fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ)).prod *
      ((b.map (· + μ)).map (fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ)).prod *
        (ω x) ^ m) = katzSummand ω ψ a b x ((m : ℤ) + μ) := by
  dsimp [katzSummand]
  have hmapA : (a.map (· + μ)).map (fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ) =
      a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ + μ)) ψ := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro aᵢ _
    simp only [Function.comp_apply]
    congr 1
    congr 1
    ring
  have hmapB : (b.map (· + μ)).map (fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ) =
      b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ - μ)) ψ := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro bᵢ _
    simp only [Function.comp_apply]
    congr 1
    congr 1
    ring
  have hA : (a.map fun aᵢ => gaussSum (ω ^ (((m : ℤ) + μ) + aᵢ)) ψ) =
      a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ + μ)) ψ := by
    apply Multiset.map_congr rfl
    intro aᵢ _
    congr 1
    congr 1
    ring
  have hB : (b.map fun bᵢ => gaussSum (ω ^ (-((m : ℤ) + μ) - bᵢ)) ψ) =
      b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ - μ)) ψ := by
    apply Multiset.map_congr rfl
    intro bᵢ _
    congr 1
    congr 1
    ring
  have hscalar : ω x ^ μ * (ω x) ^ (m : ℤ) = (ω x) ^ ((m : ℤ) + μ) := by
    rw [zpow_add₀ (MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hx))]
    exact mul_comm _ _
  rw [hmapA, hmapB, hA, hB, ← hscalar]
  ac_rfl

theorem katzSum_shift (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : Multiset ℤ)
    (μ : ℤ) (t : F) (ht : t ≠ 0) :
    ω ((-1) ^ Multiset.card a * t) ^ μ * katzSum ω ψ (a.map (· + μ)) (b.map (· + μ)) t =
      katzSum ω ψ a b t := by
  let n : ℕ := Fintype.card F - 1
  let x : F := (-1) ^ Multiset.card a * t
  have hn : 0 < n := by
    have := Fintype.one_lt_card (α := F)
    dsimp [n]
    omega
  have : NeZero n := ⟨hn.ne'⟩
  have hx : x ≠ 0 := by
    dsimp [x]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ht
  let R : ℕ → ℂ := fun m =>
    ((a.map (· + μ)).map (fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ)).prod *
      ((b.map (· + μ)).map (fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ)).prod *
        (ω x) ^ m
  have hR : ∀ m : ℕ, ω x ^ μ * R m = katzSummand ω ψ a b x ((m : ℤ) + μ) := by
    intro m
    dsimp [R]
    exact katzSum_shift_term ω ψ a b hx μ m
  have hper := katzSummand_periodic ω ψ a b hx
  rw [katzSum_def, katzSum_def]
  simp only [Multiset.card_map]
  change ω x ^ μ * (((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
      ∑ m ∈ Finset.range n, R m) =
    ((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
      ∑ m ∈ Finset.range n, katzSummand ω ψ a b x (m : ℤ)
  calc
    ω x ^ μ * (((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
        ∑ m ∈ Finset.range n, R m)
        = ((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
            ∑ m ∈ Finset.range n, ω x ^ μ * R m := by
          rw [mul_left_comm, Finset.mul_sum]
    _ = ((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
            ∑ m ∈ Finset.range n, katzSummand ω ψ a b x ((m : ℤ) + μ) := by
          rw [Finset.sum_congr rfl (fun m _ => hR m)]
    _ = ((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
            ∑ m ∈ Finset.range n, katzSummand ω ψ a b x (m : ℤ) := by
          rw [sum_range_periodic (n := n) (f := fun k : ℤ => katzSummand ω ψ a b x k)
            (hf := hper) μ]

omit [Fintype F] in
private theorem negOnePow_mul_inv (d : ℕ) {t : F} (ht : t ≠ 0) :
    ((-1 : F) ^ d * t) * ((-1) ^ d * t⁻¹) = 1 := by
  have hsq : ((-1 : F) ^ d) * ((-1) ^ d) = 1 := by
    rw [← pow_add, show d + d = 2 * d by ring, pow_mul, neg_one_sq, one_pow]
  calc
    ((-1) ^ d * t) * ((-1) ^ d * t⁻¹)
        = (((-1) ^ d) * ((-1) ^ d)) * (t * t⁻¹) := by ac_rfl
    _ = 1 := by rw [hsq, one_mul, mul_inv_cancel₀ ht]

omit [Fintype F] in
private theorem mulChar_inv_pow_eq_zpow_neg (ω : MulChar F ℂ) {x y : F}
    (hxy : x * y = 1) (m : ℕ) : (ω y) ^ m = (ω x) ^ (-(m : ℤ)) := by
  have hωxy : ω x * ω y = 1 := by rw [← map_mul, hxy, MulChar.map_one]
  have hωy : ω y = (ω x)⁻¹ := eq_inv_of_mul_eq_one_right hωxy
  rw [hωy, ← zpow_natCast, inv_zpow']

private theorem katzSum_swap_term (ω : MulChar F ℂ) (ψ : AddChar F ℂ)
    (a b : Multiset ℤ) {x y : F} (hYZ : ∀ m : ℕ, (ω y) ^ m = (ω x) ^ (-(m : ℤ)))
    (m : ℕ) :
    ((b.map Neg.neg).map (fun bᵢ => gaussSum (ω ^ ((m : ℤ) + bᵢ)) ψ)).prod *
      ((a.map Neg.neg).map (fun aᵢ => gaussSum (ω ^ (-(m : ℤ) - aᵢ)) ψ)).prod *
        (ω y) ^ m = katzSummand ω ψ a b x (-(m : ℤ)) := by
  dsimp [katzSummand]
  have hb : (b.map Neg.neg).map (fun bᵢ => gaussSum (ω ^ ((m : ℤ) + bᵢ)) ψ) =
      b.map fun bᵢ => gaussSum (ω ^ (-(-(m : ℤ)) - bᵢ)) ψ := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro bᵢ _
    simp only [Function.comp_apply, Neg.neg]
    congr 1
    congr 1
    change (m : ℤ) + (-bᵢ) = -(-(m : ℤ)) - bᵢ
    ring
  have ha : (a.map Neg.neg).map (fun aᵢ => gaussSum (ω ^ (-(m : ℤ) - aᵢ)) ψ) =
      a.map fun aᵢ => gaussSum (ω ^ (-(m : ℤ) + aᵢ)) ψ := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro aᵢ _
    simp only [Function.comp_apply, Neg.neg]
    congr 1
    congr 1
    change -(m : ℤ) - (-aᵢ) = -(m : ℤ) + aᵢ
    ring
  rw [hb, ha, hYZ m]
  ac_rfl

theorem katzSum_swap (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : Multiset ℤ)
    (hab : Multiset.card a = Multiset.card b) (t : F) (ht : t ≠ 0) :
    katzSum ω ψ a b t = katzSum ω ψ (b.map Neg.neg) (a.map Neg.neg) t⁻¹ := by
  let n : ℕ := Fintype.card F - 1
  let x : F := (-1) ^ Multiset.card a * t
  let y : F := (-1) ^ Multiset.card a * t⁻¹
  have hn : 0 < n := by
    have := Fintype.one_lt_card (α := F)
    dsimp [n]
    omega
  have : NeZero n := ⟨hn.ne'⟩
  have hx : x ≠ 0 := by
    dsimp [x]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ht
  have hxy : x * y = 1 := negOnePow_mul_inv (Multiset.card a) ht
  have hYZ : ∀ m : ℕ, (ω y) ^ m = (ω x) ^ (-(m : ℤ)) :=
    mulChar_inv_pow_eq_zpow_neg ω hxy
  let g : ℤ → ℂ := fun k => katzSummand ω ψ a b x k
  have hg : Function.Periodic g (n : ℤ) := katzSummand_periodic ω ψ a b hx
  rw [katzSum_def, katzSum_def]
  simp only [Multiset.card_map, ← hab]
  change ((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range n, g m =
    ((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
      ∑ m ∈ Finset.range n,
        ((b.map Neg.neg).map (fun bᵢ => gaussSum (ω ^ ((m : ℤ) + bᵢ)) ψ)).prod *
          ((a.map Neg.neg).map (fun aᵢ => gaussSum (ω ^ (-(m : ℤ) - aᵢ)) ψ)).prod *
            (ω y) ^ m
  congr 1
  calc
    ∑ m ∈ Finset.range n, g m = ∑ m ∈ Finset.range n, g (-(m : ℤ)) :=
      (sum_range_neg_periodic (n := n) (f := g) (hf := hg)).symm
    _ = ∑ m ∈ Finset.range n,
        ((b.map Neg.neg).map (fun bᵢ => gaussSum (ω ^ ((m : ℤ) + bᵢ)) ψ)).prod *
          ((a.map Neg.neg).map (fun aᵢ => gaussSum (ω ^ (-(m : ℤ) - aᵢ)) ψ)).prod *
            (ω y) ^ m :=
      Finset.sum_congr rfl fun m _ => (katzSum_swap_term ω ψ a b hYZ m).symm

/-- **Beukers–Cohen–Mellit, Theorem 3.5**, the swap:
`H_q(a, b | t) = H_q(-b, -a | 1/t)`. -/
theorem hypergeometricSum_swap (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (a b : Multiset ℤ)
    (hab : Multiset.card a = Multiset.card b) (t : F) (ht : t ≠ 0) :
    hypergeometricSum ω ψ a b t =
      hypergeometricSum ω ψ (b.map Neg.neg) (a.map Neg.neg) t⁻¹ := by
  have hK :
      ((b.map Neg.neg).map fun bᵢ => gaussSum (ω ^ bᵢ) ψ).prod *
        ((a.map Neg.neg).map fun aᵢ => gaussSum (ω ^ (-aᵢ)) ψ).prod =
      (a.map fun aᵢ => gaussSum (ω ^ aᵢ) ψ).prod *
        (b.map fun bᵢ => gaussSum (ω ^ (-bᵢ)) ψ).prod := by
    have hb : (b.map Neg.neg).map (fun bᵢ => gaussSum (ω ^ bᵢ) ψ) =
        b.map fun bᵢ => gaussSum (ω ^ (-bᵢ)) ψ := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro bᵢ _
      simp only [Function.comp_apply]
    have ha : (a.map Neg.neg).map (fun aᵢ => gaussSum (ω ^ (-aᵢ)) ψ) =
        a.map fun aᵢ => gaussSum (ω ^ aᵢ) ψ := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro aᵢ _
      simp only [Function.comp_apply, neg_neg]
    rw [hb, ha, mul_comm]
  rw [hypergeometricSum_def, hypergeometricSum_def,
    katzSum_swap ω ψ a b hab t ht, hK, mul_comm]

end TauCeti.Hypergeometric
