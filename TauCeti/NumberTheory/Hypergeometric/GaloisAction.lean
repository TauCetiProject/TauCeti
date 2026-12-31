/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.FiniteSum
public import TauCeti.NumberTheory.GaussSum.Galois
public import TauCeti.NumberTheory.GaussSum.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Dependence on the characters and the Galois action

This file begins HypergeometricMotives §4.4.  For a finite field `F`, characters
`ω : MulChar F ℂ`, `ψ : AddChar F ℂ` and equal-cardinality parameter multisets `a`, `b`:

* replacing `ψ` by `ψ.mulShift c` (for `c ∈ Fˣ`) does not change `H_q`;
* replacing `ω` by `ω^u` (for `u` coprime to `q - 1`) reindexes `a, b` by `u`;
* a ring automorphism `σ` of `ℂ` sending `ω` to `ω^u` sends `H_q` to the `u`-reindexed sum.

The first two are proved here; the Galois and conjugation statements follow from them.
-/

public section

namespace TauCeti.Hypergeometric

variable {F : Type*} [Field F] [Fintype F]

/-! ### Auxiliary product and character-power lemmas -/

private theorem mulChar_zpow_card_sub_one {ω : MulChar F ℂ} (k : ℤ) :
    ω ^ (k + ((Fintype.card F - 1 : ℕ) : ℤ)) = ω ^ k := by
  rw [zpow_add, zpow_natCast, MulChar.pow_card_sub_one_eq_one, mul_one]

private theorem mulChar_apply_zpow_periodic {ω : MulChar F ℂ} {x : F} (hx : x ≠ 0) (k : ℤ) :
    (ω x) ^ (k + ((Fintype.card F - 1 : ℕ) : ℤ)) = (ω x) ^ k := by
  have hx' : ω x ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hx)
  rw [zpow_add₀ hx', zpow_natCast, ← map_pow, FiniteField.pow_card_sub_one_eq_one x hx,
    map_one, mul_one]

private theorem prod_map_zpow_add (y : ℂ) (hy : y ≠ 0) (a : Multiset ℤ) (m : ℤ) :
    (a.map fun z => y ^ (m + z)).prod = y ^ (m * a.card) * (a.map fun z => y ^ z).prod := by
  rw [show (a.map fun z => y ^ (m + z)) = a.map fun z => y ^ m * y ^ z from
    Multiset.map_congr rfl fun z _ => zpow_add₀ hy m z,
    Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← zpow_natCast,
    zpow_mul]

private theorem prod_map_zpow_neg_add (y : ℂ) (hy : y ≠ 0) (a : Multiset ℤ) (m : ℤ) :
    (a.map fun z => y ^ (-(m + z))).prod =
      y ^ (-(m * a.card)) * (a.map fun z => y ^ (-z)).prod := by
  rw [show (a.map fun z => y ^ (-(m + z))) = a.map fun z => y ^ (-m) * y ^ (-z) from
    Multiset.map_congr rfl fun z _ => by rw [← zpow_add₀ hy, neg_add],
    Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← zpow_natCast,
    ← zpow_mul, show -m * (a.card : ℤ) = -(m * a.card) by ring]

private noncomputable def normFactor (ω : MulChar F ℂ) (ψ : AddChar F ℂ)
    (a b : Multiset ℤ) : ℂ :=
  (a.map fun aᵢ => gaussSum (ω ^ aᵢ) ψ).prod *
    (b.map fun bᵢ => gaussSum (ω ^ (-bᵢ)) ψ).prod

omit [Fintype F] in
private theorem sum_range_mul_coprime {n : ℕ} [NeZero n] (u : ℕ) (hu : Nat.Coprime u n)
    (f : ℤ → ℂ) (hf : Function.Periodic f n) :
    ∑ m ∈ Finset.range n, f (u * m) = ∑ m ∈ Finset.range n, f m := by
  have hg : Function.Periodic (fun m : ℕ => f m) n := fun k => by
    simpa [Nat.cast_add] using hf (k : ℤ)
  rw [← hu.sum_range_mul_mod (fun m : ℕ => f m)]
  exact Finset.sum_congr rfl fun m _ => (hg.map_mod_nat (u * m)).symm

/-! ### Independence of the additive character -/

/-- **4.4 (i).** Replacing `ψ` by `ψ.mulShift c` (with `c ∈ Fˣ`) does not change the normalized
hypergeometric sum `H_q`; the `m`-dependent factors cancel because `a` and `b` have the same
cardinality. -/
private noncomputable def kappa (ω : MulChar F ℂ) (c : Fˣ) (a b : Multiset ℤ) : ℂ :=
  (a.map fun aᵢ => (ω (c : F)) ^ (-aᵢ)).prod *
    (b.map fun bᵢ => (ω (c : F)) ^ bᵢ).prod

private theorem prod_gaussSum_mulShift (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (e : ℤ → ℤ) (a : Multiset ℤ) :
    (a.map fun z => gaussSum (ω ^ e z) (ψ.mulShift (c : F))).prod =
      (a.map fun z => (ω (c : F)) ^ (-e z)).prod *
        (a.map fun z => gaussSum (ω ^ e z) ψ).prod := by
  calc
    (a.map fun z => gaussSum (ω ^ e z) (ψ.mulShift (c : F))).prod
        = (a.map fun z => ((ω ^ e z)⁻¹) (c : F) * gaussSum (ω ^ e z) ψ).prod := by
          apply congrArg Multiset.prod
          apply Multiset.map_congr rfl
          intro z _
          exact gaussSum_mulShift_eq (ω ^ e z) ψ c
    _ = (a.map fun z => ((ω ^ e z)⁻¹) (c : F)).prod *
          (a.map fun z => gaussSum (ω ^ e z) ψ).prod := by
          rw [Multiset.prod_map_mul]
    _ = (a.map fun z => (ω (c : F)) ^ (-e z)).prod *
          (a.map fun z => gaussSum (ω ^ e z) ψ).prod := by
          congr 1
          apply congrArg Multiset.prod
          apply Multiset.map_congr rfl
          intro z _
          rw [← zpow_neg, MulChar.zpow_apply_coe_eq_zpow]

private theorem prod_gaussSum_mulShift_pos (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (a : Multiset ℤ) :
    (a.map fun aᵢ => gaussSum (ω ^ aᵢ) (ψ.mulShift (c : F))).prod =
      (a.map fun aᵢ => (ω (c : F)) ^ (-aᵢ)).prod *
        (a.map fun aᵢ => gaussSum (ω ^ aᵢ) ψ).prod := by
  simpa using prod_gaussSum_mulShift ω ψ c id a

private theorem prod_gaussSum_mulShift_neg (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (b : Multiset ℤ) :
    (b.map fun bᵢ => gaussSum (ω ^ (-bᵢ)) (ψ.mulShift (c : F))).prod =
      (b.map fun bᵢ => (ω (c : F)) ^ bᵢ).prod *
        (b.map fun bᵢ => gaussSum (ω ^ (-bᵢ)) ψ).prod := by
  simpa using prod_gaussSum_mulShift ω ψ c (fun z => -z) b

private theorem normFactor_mulShift (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (a b : Multiset ℤ) :
    normFactor ω (ψ.mulShift (c : F)) a b = kappa ω c a b * normFactor ω ψ a b := by
  dsimp [normFactor, kappa]
  rw [prod_gaussSum_mulShift_pos, prod_gaussSum_mulShift_neg]
  ac_rfl

private theorem summand_mulShift_pos (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (a : Multiset ℤ) (m : ℤ) :
    (a.map fun aᵢ => gaussSum (ω ^ (m + aᵢ)) (ψ.mulShift (c : F))).prod =
      (ω (c : F)) ^ (-(m * a.card)) * (a.map fun aᵢ => (ω (c : F)) ^ (-aᵢ)).prod *
        (a.map fun aᵢ => gaussSum (ω ^ (m + aᵢ)) ψ).prod := by
  have hy : ω (c : F) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr c.ne_zero)
  rw [prod_gaussSum_mulShift ω ψ c (fun z => m + z) a,
    prod_map_zpow_neg_add (ω (c : F)) hy a m]

private theorem summand_mulShift_neg (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (b : Multiset ℤ) (m : ℤ) :
    (b.map fun bᵢ => gaussSum (ω ^ (-m - bᵢ)) (ψ.mulShift (c : F))).prod =
      (ω (c : F)) ^ (m * b.card) * (b.map fun bᵢ => (ω (c : F)) ^ bᵢ).prod *
        (b.map fun bᵢ => gaussSum (ω ^ (-m - bᵢ)) ψ).prod := by
  have hy : ω (c : F) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr c.ne_zero)
  rw [prod_gaussSum_mulShift ω ψ c (fun z => -m - z) b,
    show (b.map fun z => (ω (c : F)) ^ (-(-m - z))) =
      b.map fun z => (ω (c : F)) ^ (m + z) from
        Multiset.map_congr rfl fun z _ => by rw [show -(-m - z) = m + z by ring],
    prod_map_zpow_add (ω (c : F)) hy b m]

private theorem summand_mulShift (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (a b : Multiset ℤ) (hab : Multiset.card a = Multiset.card b) (t : F) (m : ℕ) :
    (a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) (ψ.mulShift (c : F))).prod *
      (b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) (ψ.mulShift (c : F))).prod *
        ω ((-1) ^ Multiset.card a * t) ^ m =
      kappa ω c a b * ((a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ).prod *
        (b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ).prod *
          ω ((-1) ^ Multiset.card a * t) ^ m) := by
  rw [summand_mulShift_pos, summand_mulShift_neg]
  have hcard : (m : ℤ) * b.card = (m : ℤ) * a.card := by rw [hab]
  rw [hcard]
  have hy : ω (c : F) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr c.ne_zero)
  have hcancel : (ω (c : F)) ^ (-((m : ℤ) * a.card)) * (ω (c : F)) ^ ((m : ℤ) * a.card) = 1 := by
    rw [← zpow_add₀ hy, neg_add_cancel, zpow_zero]
  dsimp [kappa]
  calc
    ((ω (c : F)) ^ (-((m : ℤ) * a.card)) * (a.map fun aᵢ => (ω (c : F)) ^ (-aᵢ)).prod *
        (a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ).prod) *
      ((ω (c : F)) ^ ((m : ℤ) * a.card) * (b.map fun bᵢ => (ω (c : F)) ^ bᵢ).prod *
        (b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ).prod) *
        ω ((-1) ^ Multiset.card a * t) ^ m
        = ((ω (c : F)) ^ (-((m : ℤ) * a.card)) * (ω (c : F)) ^ ((m : ℤ) * a.card)) *
          ((a.map fun aᵢ => (ω (c : F)) ^ (-aᵢ)).prod * (b.map fun bᵢ => (ω (c : F)) ^ bᵢ).prod *
            ((a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ).prod *
              (b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ).prod *
                ω ((-1) ^ Multiset.card a * t) ^ m)) := by ac_rfl
    _ = ((a.map fun aᵢ => (ω (c : F)) ^ (-aᵢ)).prod * (b.map fun bᵢ => (ω (c : F)) ^ bᵢ).prod) *
          ((a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ).prod *
            (b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ).prod *
              ω ((-1) ^ Multiset.card a * t) ^ m) := by rw [hcancel, one_mul]

private theorem katzSum_mulShift (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (a b : Multiset ℤ) (hab : Multiset.card a = Multiset.card b) (t : F) :
    katzSum ω (ψ.mulShift (c : F)) a b t = kappa ω c a b * katzSum ω ψ a b t := by
  rw [katzSum_def, katzSum_def]
  calc
    ((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
        ∑ m ∈ Finset.range (Fintype.card F - 1),
          (a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) (ψ.mulShift (c : F))).prod *
            (b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) (ψ.mulShift (c : F))).prod *
              ω ((-1) ^ Multiset.card a * t) ^ m
        = ((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
            ∑ m ∈ Finset.range (Fintype.card F - 1),
              kappa ω c a b * ((a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ).prod *
                (b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ).prod *
                  ω ((-1) ^ Multiset.card a * t) ^ m) := by
          rw [Finset.sum_congr rfl (fun m _ => summand_mulShift ω ψ c a b hab t m)]
    _ = kappa ω c a b * (((Fintype.card F - 1 : ℕ) : ℂ)⁻¹ *
          ∑ m ∈ Finset.range (Fintype.card F - 1),
            (a.map fun aᵢ => gaussSum (ω ^ ((m : ℤ) + aᵢ)) ψ).prod *
              (b.map fun bᵢ => gaussSum (ω ^ (-(m : ℤ) - bᵢ)) ψ).prod *
                ω ((-1) ^ Multiset.card a * t) ^ m) := by
          simp_rw [Finset.mul_sum, mul_left_comm]

/-- **4.4 (i).** Replacing `ψ` by `ψ.mulShift c` (`c ∈ Fˣ`) does not change `H_q`; the
`m`-dependent factors cancel because `a` and `b` have the same cardinality. -/
theorem hypergeometricSum_mulShift (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (c : Fˣ)
    (a b : Multiset ℤ) (hab : Multiset.card a = Multiset.card b) (t : F) :
    hypergeometricSum ω (ψ.mulShift (c : F)) a b t = hypergeometricSum ω ψ a b t := by
  have hy : ω (c : F) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr c.ne_zero)
  have hκ : kappa ω c a b ≠ 0 := by
    dsimp [kappa]
    refine mul_ne_zero (Multiset.prod_ne_zero ?_) (Multiset.prod_ne_zero ?_)
    · intro h0
      rw [Multiset.mem_map] at h0
      obtain ⟨z, _, hz⟩ := h0
      exact zpow_ne_zero _ hy hz
    · intro h0
      rw [Multiset.mem_map] at h0
      obtain ⟨z, _, hz⟩ := h0
      exact zpow_ne_zero _ hy hz
  have hK := normFactor_mulShift ω ψ c a b
  have hS := katzSum_mulShift ω ψ c a b hab t
  rw [hypergeometricSum_def, hypergeometricSum_def]
  change -(normFactor ω (ψ.mulShift (c : F)) a b)⁻¹ * katzSum ω (ψ.mulShift (c : F)) a b t =
    -(normFactor ω ψ a b)⁻¹ * katzSum ω ψ a b t
  rw [hK, hS]
  field_simp [hκ]

omit [Fintype F] in
private theorem mulChar_pow_nat_zpow (ω : MulChar F ℂ) (u : ℕ) (z : ℤ) :
    (ω ^ u) ^ z = ω ^ ((u : ℤ) * z) := by
  rw [← zpow_natCast ω u, ← zpow_mul]

/-- **4.4 (ii).** Replacing `ω` by `ω^u` (`u > 0`, coprime to `q - 1`) reindexes the parameters
by `u`. -/
private theorem normFactor_pow (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (u : ℕ)
    (a b : Multiset ℤ) :
    normFactor (ω ^ u) ψ a b =
      normFactor ω ψ (a.map fun z => (u : ℤ) * z) (b.map fun z => (u : ℤ) * z) := by
  dsimp [normFactor]
  congr 1
  · apply congrArg Multiset.prod
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro z _
    simp only [Function.comp_apply]
    rw [mulChar_pow_nat_zpow]
  · apply congrArg Multiset.prod
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro z _
    simp only [Function.comp_apply]
    rw [mulChar_pow_nat_zpow]
    congr 1
    congr 1
    ring

private noncomputable def powSummand (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (u : ℕ)
    (a b : Multiset ℤ) (y : ℂ) (k : ℤ) : ℂ :=
  (a.map fun z => gaussSum (ω ^ (k + (u : ℤ) * z)) ψ).prod *
    (b.map fun z => gaussSum (ω ^ (-k - (u : ℤ) * z)) ψ).prod * y ^ k

private theorem powSummand_periodic (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (u : ℕ)
    (a b : Multiset ℤ) {y : ℂ}
    (hperY : ∀ k : ℤ, y ^ (k + ((Fintype.card F - 1 : ℕ) : ℤ)) = y ^ k) :
    ∀ k : ℤ, powSummand ω ψ u a b y (k + ((Fintype.card F - 1 : ℕ) : ℤ)) =
      powSummand ω ψ u a b y k := by
  intro k
  have hA : ∀ z : ℤ, gaussSum (ω ^ (k + ((Fintype.card F - 1 : ℕ) : ℤ) + (u : ℤ) * z)) ψ =
      gaussSum (ω ^ (k + (u : ℤ) * z)) ψ := by
    intro z; congr 1
    rw [show k + ((Fintype.card F - 1 : ℕ) : ℤ) + (u : ℤ) * z =
      (k + (u : ℤ) * z) + ((Fintype.card F - 1 : ℕ) : ℤ) by ring,
      mulChar_zpow_card_sub_one]
  have hB : ∀ z : ℤ,
      gaussSum (ω ^ (-(k + ((Fintype.card F - 1 : ℕ) : ℤ)) - (u : ℤ) * z)) ψ =
        gaussSum (ω ^ (-k - (u : ℤ) * z)) ψ := by
    intro z; congr 1
    have hneg : ω ^ (-((Fintype.card F - 1 : ℕ) : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, MulChar.pow_card_sub_one_eq_one, inv_one]
    rw [show -(k + ((Fintype.card F - 1 : ℕ) : ℤ)) - (u : ℤ) * z =
      (-k - (u : ℤ) * z) + (-((Fintype.card F - 1 : ℕ) : ℤ)) by ring,
      zpow_add, hneg, mul_one]
  dsimp [powSummand]
  rw [Multiset.map_congr rfl (fun z _ => hA z), Multiset.map_congr rfl (fun z _ => hB z), hperY k]

private theorem powSummand_shift (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (u : ℕ)
    (a b : Multiset ℤ) {x : F} {y : ℂ} (hxu : (ω ^ u) x = y ^ u) (m : ℕ) :
    (a.map fun z => gaussSum ((ω ^ u) ^ ((m : ℤ) + z)) ψ).prod *
      (b.map fun z => gaussSum ((ω ^ u) ^ (-(m : ℤ) - z)) ψ).prod *
        ((ω ^ u) x) ^ m = powSummand ω ψ u a b y ((u : ℤ) * m) := by
  have hA : ∀ z : ℤ, gaussSum ((ω ^ u) ^ ((m : ℤ) + z)) ψ =
      gaussSum (ω ^ ((u : ℤ) * m + (u : ℤ) * z)) ψ := by
    intro z; rw [mulChar_pow_nat_zpow]; congr 1; congr 1; ring
  have hB : ∀ z : ℤ, gaussSum ((ω ^ u) ^ (-(m : ℤ) - z)) ψ =
      gaussSum (ω ^ (-((u : ℤ) * m) - (u : ℤ) * z)) ψ := by
    intro z; rw [mulChar_pow_nat_zpow]; congr 1; congr 1; ring
  have hscalar : ((ω ^ u) x) ^ m = y ^ ((u : ℤ) * m) := by
    have h1 : (y ^ u) ^ m = y ^ ((u * m : ℕ) : ℤ) := by
      rw [← pow_mul, zpow_natCast]
    rw [hxu, h1]
    congr 1
  dsimp [powSummand]
  rw [Multiset.map_congr rfl (fun z _ => hA z), Multiset.map_congr rfl (fun z _ => hB z), hscalar]

private theorem katzSum_pow (ω : MulChar F ℂ) (ψ : AddChar F ℂ) (u : ℕ)
    (hu0 : 0 < u) (hu : Nat.Coprime u (Fintype.card F - 1))
    (a b : Multiset ℤ) (t : F) (ht : t ≠ 0) :
    katzSum (ω ^ u) ψ a b t =
      katzSum ω ψ (a.map fun z => (u : ℤ) * z) (b.map fun z => (u : ℤ) * z) t := by
  let n : ℕ := Fintype.card F - 1
  have hn : 0 < n := by
    have := Fintype.one_lt_card (α := F)
    dsimp [n]; omega
  let x : F := (-1) ^ Multiset.card a * t
  have hx : x ≠ 0 := by
    dsimp [x]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ht
  let y : ℂ := ω x
  have hxu : (ω ^ u) x = y ^ u := by
    dsimp [y]
    exact MulChar.pow_apply' ω hu0.ne' x
  have hperY : ∀ k : ℤ, y ^ (k + n) = y ^ k := by
    intro k
    dsimp [y, n]
    exact mulChar_apply_zpow_periodic hx k
  have hf : Function.Periodic (powSummand ω ψ u a b y) n :=
    fun k => powSummand_periodic ω ψ u a b (by simpa [n] using hperY) k
  rw [katzSum_def, katzSum_def]
  simp only [Multiset.card_map]
  have hleft : ∑ m ∈ Finset.range n,
      (a.map fun z => gaussSum ((ω ^ u) ^ ((m : ℤ) + z)) ψ).prod *
        (b.map fun z => gaussSum ((ω ^ u) ^ (-(m : ℤ) - z)) ψ).prod *
          ((ω ^ u) x) ^ m = ∑ m ∈ Finset.range n, powSummand ω ψ u a b y ((u : ℤ) * m) :=
    Finset.sum_congr rfl (fun m _ => powSummand_shift ω ψ u a b hxu m)
  have hright : ∑ m ∈ Finset.range n,
      ((a.map fun z => (u : ℤ) * z).map fun z => gaussSum (ω ^ ((m : ℤ) + z)) ψ).prod *
        ((b.map fun z => (u : ℤ) * z).map fun z => gaussSum (ω ^ (-(m : ℤ) - z)) ψ).prod *
          ω ((-1) ^ Multiset.card a * t) ^ m = ∑ m ∈ Finset.range n, powSummand ω ψ u a b y m := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Multiset.map_map, Multiset.map_map]
    dsimp [powSummand, y]
    rfl
  rw [hleft, hright]
  have hsum : ∑ m ∈ Finset.range (Fintype.card F - 1), powSummand ω ψ u a b y ((u : ℤ) * m) =
      ∑ m ∈ Finset.range (Fintype.card F - 1), powSummand ω ψ u a b y (m : ℤ) := by
    simpa [n] using (@sum_range_mul_coprime n ⟨hn.ne'⟩ u hu (powSummand ω ψ u a b y) hf)
  rw [hsum]

/-- **4.4 (ii).** Replacing `ω` by `ω^u` (`u > 0`, coprime to `q - 1`) reindexes the parameters
by `u`. -/
theorem hypergeometricSum_pow (ω : MulChar F ℂ) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (u : ℕ) (hu0 : 0 < u) (hu : Nat.Coprime u (Fintype.card F - 1))
    (a b : Multiset ℤ) (t : F) :
    hypergeometricSum (ω ^ u) ψ a b t =
      hypergeometricSum ω ψ (a.map fun z => (u : ℤ) * z)
        (b.map fun z => (u : ℤ) * z) t := by
  by_cases ht : t = 0
  · subst ht
    rw [hypergeometricSum_zero _ hψ, hypergeometricSum_zero _ hψ]
  · have hK := normFactor_pow ω ψ u a b
    have hS := katzSum_pow ω ψ u hu0 hu a b t ht
    rw [hypergeometricSum_def, hypergeometricSum_def]
    change -(normFactor (ω ^ u) ψ a b)⁻¹ * katzSum (ω ^ u) ψ a b t =
      -(normFactor ω ψ (a.map fun z => (u : ℤ) * z)
        (b.map fun z => (u : ℤ) * z))⁻¹ *
        katzSum ω ψ (a.map fun z => (u : ℤ) * z) (b.map fun z => (u : ℤ) * z) t
    rw [hK, hS]

private theorem map_hypergeometricSum (σ : ℂ →+* ℂ) (ω : MulChar F ℂ) (ψ : AddChar F ℂ)
    (a b : Multiset ℤ) (t : F) :
    σ (hypergeometricSum ω ψ a b t) =
      hypergeometricSum (ω.ringHomComp σ) (σ.toMonoidHom.compAddChar ψ) a b t := by
  rw [hypergeometricSum_def, hypergeometricSum_def, katzSum_def, katzSum_def]
  simp only [map_sum, map_mul, map_neg, map_inv₀, map_multiset_prod, Multiset.map_map,
    Function.comp_def, ← MulChar.gaussSum_ringHomComp, map_natCast, map_pow,
    MulChar.ringHomComp_apply,
    MulChar.ringHomComp_zpow]

/-- **4.4 (iii), Galois action** (natural-number form of `u`, coprime to `q - 1`). -/
theorem hypergeometricSum_galois (σ : ℂ ≃+* ℂ) (ω : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (u : ℕ) (hu0 : 0 < u)
    (hu : Nat.Coprime u (Fintype.card F - 1))
    (hσ : ω.ringHomComp (σ : ℂ →+* ℂ) = ω ^ u) (a b : Multiset ℤ)
    (hab : Multiset.card a = Multiset.card b) (t : F) :
    σ (hypergeometricSum ω ψ a b t) =
      hypergeometricSum ω ψ (a.map fun z => (u : ℤ) * z)
        (b.map fun z => (u : ℤ) * z) t := by
  have hmap := map_hypergeometricSum (σ : ℂ →+* ℂ) ω ψ a b t
  change (σ : ℂ →+* ℂ) (hypergeometricSum ω ψ a b t) = _
  rw [hmap, hσ]
  let φ : AddChar F ℂ := (σ : ℂ →+* ℂ).toMonoidHom.compAddChar ψ
  have hφ : φ.IsPrimitive := hψ.compMulHom_of_isPrimitive σ.injective
  obtain ⟨c, hc, -⟩ := hψ.existsUnique_units_mulShift_eq hφ
  change hypergeometricSum (ω ^ u) φ a b t = _
  rw [← hc, hypergeometricSum_mulShift (ω ^ u) ψ c a b hab t]
  exact hypergeometricSum_pow ω hψ u hu0 hu a b t

end TauCeti.Hypergeometric
