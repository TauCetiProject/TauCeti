/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield.Basic
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.CMField
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Coset
import TauCeti.Data.ZMod.Units

/-!
# A dyadic criterion for splitting in CM cyclotomic subfields

An odd character taking the value `-1` at a prime `p` forces any Frobenius power representing
complex conjugation to have odd exponent. If the field also contains the real cyclotomic
subfield at a dyadic level, such a power cannot represent conjugation unless `p` is a sign at
that dyadic level. This argument permits ramification at `p` in the CM field.

For the cyclic-host splitting argument see Levent Alpöge's formalization of the Riemann
hypothesis for Dirichlet L-functions, `UpperTheory.Top.IsChiField` in
`Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean`
(<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open NumberField NumberField.IsCMField Ideal IntermediateField _root_.IsCyclotomicExtension.Rat
open scoped Pointwise

namespace TauCeti.IsCyclotomicExtension.Rat

/-- An odd character `χ` of level `m` with `χ p = -1` is trivial on the class of `-u`, for a unit
`u` reducing to `p ^ i` at level `m`, only when `i` is odd. -/
private theorem odd_of_changeLevel_neg_eq_one {N m p i : ℕ} (hm : m ∣ N) (hpm : p.Coprime m)
    (χ : DirichletCharacter ℂ m) (hodd : χ (-1) = -1) (hpχ : χ p = -1) {u : (ZMod N)ˣ}
    (hu : ZMod.unitsMap hm u = ZMod.unitOfCoprime p hpm ^ i)
    (h : χ.changeLevel hm ((-u : (ZMod N)ˣ) : ZMod N) = 1) : Odd i := by
  -- The lifted character takes the value `χ(-p^i) = -(-1)^i` at `-u`.
  have hval : χ.changeLevel hm ((-u : (ZMod N)ˣ) : ZMod N) = -(-1) ^ i := by
    -- Reduce to level `m`, where `-u` becomes `-p^i`.
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val hm,
      ZMod.unitsMap_neg, hu, Units.val_neg, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    rw [neg_eq_neg_one_mul ((p : ZMod m) ^ i), map_mul, map_pow, hodd, hpχ, neg_one_mul]
  rw [hval, neg_eq_iff_eq_neg] at h
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mp h

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [_root_.IsCyclotomicExtension {N} ℚ L]

/-- Suppose `E` contains the real cyclotomic subfield of level `2^(n+1)` and its character group
contains the lift of a character of level `m` taking the value `-1` at both `-1` and `p`. Then
the prime below `Q` in the maximal real subfield of `E` splits in `E` whenever `p` is not a sign
modulo `2^(n+1)`. The prime `p` need not be prime to the ambient cyclotomic level. -/
theorem ncard_primesOver_under_eq_two_of_dyadic_of_odd_character
    {n m p : ℕ} [Fact p.Prime] (h₂ : 2 ^ (n + 1) ∣ N) (hm : m ∣ N)
    (hp₂ : p ≠ 2) (E : IntermediateField ℚ L)
    (hE : realCyclotomicSubfield h₂ ≤ E) (χ : DirichletCharacter ℂ m)
    (hχ : let := _root_.IsCyclotomicExtension.isAbelianGalois {N} ℚ L
      χ.changeLevel hm ∈ intermediateFieldEquivSubgroupChar N L ℂ E)
    (hodd : χ (-1) = -1) (hpχ : χ p = -1)
    (hnot : (p : ZMod (2 ^ (n + 1))) ≠ 1 ∧ (p : ZMod (2 ^ (n + 1))) ≠ -1)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    (((Q.under (𝓞 E)).under (𝓞 (maximalRealSubfield E))).primesOver (𝓞 E)).ncard = 2 := by
  let := _root_.IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  have : IsCMField E :=
    isCMField_of_mem_intermediateFieldEquivSubgroupChar_of_not_even N L ℂ E hχ (by
      rw [DirichletCharacter.Even, DirichletCharacter.changeLevel_apply_neg_one, hodd]; norm_num)
  have hpm : ¬ p ∣ m := by
    have ht : IsUnit (p : ZMod m) := MulChar.apply_ne_zero_iff.mp (by rw [hpχ]; norm_num)
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p m).mp ht)
  rw [Ideal.ncard_primesOver_eq_two_iff_complexConj_notMem_stabilizer, MulAction.mem_stabilizer_iff]
  intro hc
  -- Conjugation lies in the decomposition group of `Q` in `E`, so it is the restriction of a
  -- cyclotomic automorphism whose prime-to-`p` part is a power of `p`.
  have hstab : (complexConj E).restrictScalars ℚ ∈
      MulAction.stabilizer (E ≃ₐ[ℚ] E) (Q.under (𝓞 E)) := by
    rwa [MulAction.mem_stabilizer_iff, AlgEquiv.restrictScalars_smul_ideal]
  obtain ⟨i, hcoset⟩ := Q.exists_mem_frobeniusCoset_of_mem_stabilizer (N := N)
    (Fact.out : p.Prime) E hstab
  obtain ⟨u, hu, hres⟩ := (MonoidHom.mem_frobeniusCoset_iff _ _).mp hcoset
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] at hres
  let σ := (galEquivZMod N L).symm u
  let c := (galEquivZMod N L).symm (-1)
  have hfix : c⁻¹ * σ ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
    simp only [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, c,
      restrictNormal_galEquivZMod_symm_neg_one, σ, hres, inv_mul_cancel]
  have hv {r : ℕ} (hr : r ∣ N) (hpr : ¬ p ∣ r) :
      ZMod.unitsMap hr u =
        ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpr) ^ i := by
    have hd := Nat.dvd_ordCompl_of_dvd_not_dvd hr hpr
    have hh := congrArg (ZMod.unitsMap hd) hu
    rwa [← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_pow, ZMod.unitsMap_unitOfCoprime] at hh
  have ha : galEquivZMod N L (c⁻¹ * σ) = -u := by
    simp [c, σ]
  -- The lifted character is trivial on the fixing element `c⁻¹σ`, which acts as `-p^i`.
  have hi : Odd i := by
    have ht := (mem_intermediateFieldEquivSubgroupChar_iff N L ℂ E _).mp hχ _ hfix
    rw [ha] at ht
    exact odd_of_changeLevel_neg_eq_one hm _ χ hodd hpχ (hv hm hpm) ht
  have hs := (realCyclotomicSubfield_le_iff h₂ E).mp hE _ hfix
  have hpnd : p.Coprime (2 ^ (n + 1)) :=
    ((Nat.coprime_primes Fact.out Nat.prime_two).mpr hp₂).pow_right _
  let v := ZMod.unitOfCoprime p hpnd
  have hpow : v ^ i ∈ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 1)))ˣ) := by
    rw [ha, ZMod.unitsMap_neg, hv h₂ ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hpnd)] at hs
    rw [Subgroup.mem_zpowers_neg_one_iff]
    simpa only [v, neg_eq_iff_eq_neg, neg_neg, or_comm] using hs
  exact (by simpa only [Subgroup.mem_zpowers_neg_one_iff, Units.ext_iff, v,
    ZMod.coe_unitOfCoprime, Units.val_one, Units.val_neg, not_or] using hnot :
    v ∉ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 1)))ˣ)) (ZMod.mem_of_pow_mem_of_odd _ hi hpow)

end TauCeti.IsCyclotomicExtension.Rat
