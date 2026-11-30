/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.CMField
import Mathlib.RingTheory.RamificationInertia.Inertia
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.NumberTheory.NumberField.Cyclotomic.Inertia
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

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [_root_.IsCyclotomicExtension {N} ℚ L]

/-- If conjugation fixes the contracted prime in `E`, its action there lifts to a cyclotomic
exponent reducing to a power of `p` modulo the prime-to-`p` part of the level. -/
private theorem exists_unitsMap_eq_pow_of_complexConj_smul_eq {p : ℕ} [Fact p.Prime]
    (E : IntermediateField ℚ L) [IsCMField E] [Normal ℚ E] (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    (hc : complexConj E • Q.under (𝓞 E) = Q.under (𝓞 E)) :
    ∃ (i : ℕ) (u : (ZMod N)ˣ),
      ZMod.unitsMap (Nat.ordCompl_dvd N p) u =
        ZMod.unitOfCoprime p (Nat.coprime_ordCompl (Fact.out : p.Prime) (NeZero.ne N)) ^ i ∧
      ((galEquivZMod N L).symm u).restrictNormal E = (complexConj E).restrictScalars ℚ := by
  let P := Q.under (𝓞 E)
  let V := P.under (𝓞 (maximalRealSubfield E))
  have hV : V.LiesOver (span {(p : ℤ)}) := ⟨by
    simp only [V, P, Ideal.under_under, ← Q.over_def (span {(p : ℤ)})]⟩
  have hbase : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    exact fun h ↦ (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.mp
      (Ideal.span_singleton_eq_bot.mp h))
  have hP : P.LiesOver (span {(p : ℤ)}) := ⟨by
    simp only [P, Ideal.under_under, ← Q.over_def (span {(p : ℤ)})]⟩
  have : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal
    (Ideal.ne_bot_of_liesOver_of_ne_bot hbase P)
  have hconj (x : 𝓞 E) :
      (complexConj E).restrictScalars ℚ • x = ringOfIntegersComplexConj E x :=
    RingOfIntegers.ext (by simp)
  have hc' : complexConj E • P = P := hc
  have hmap : P.map (ringOfIntegersComplexConj E) = P := by
    conv_rhs => rw [← hc', ← AlgEquiv.restrictScalars_smul_ideal (R := ℚ),
      Ideal.pointwise_smul_def]
    rw [← Ideal.map_coe]
    exact congrArg (Ideal.map · P) (RingHom.ext fun x ↦ (hconj x).symm)
  have hpower (x : 𝓞 E) :
      Ideal.Quotient.mk P ((complexConj E).restrictScalars ℚ • x) =
        Ideal.Quotient.mk P x ^ (p ^ V.inertiaDeg ℤ) := by
    rw [hconj, (Ideal.pow_inertiaDeg p V).trans (Ideal.absNorm_apply V)]
    exact (isArithFrobAt_ringOfIntegersComplexConj P hmap).mk_apply x
  have heq := image_unitsMap_fiber_eq_setOf_forall_quotient_mk_smul_eq_pow
    (Nat.ordProj_mul_ordCompl_eq_self N p).symm
    (Nat.coprime_ordCompl (Fact.out : p.Prime) (NeZero.ne N)) E Q (V.inertiaDeg ℤ)
  obtain ⟨u, hu, hr⟩ := heq.symm.subset hpower
  exact ⟨_, u, hu, hr⟩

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
  obtain ⟨i, u, hu, hres⟩ := exists_unitsMap_eq_pow_of_complexConj_smul_eq (N := N) (p := p) E Q hc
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
  -- The lifted character takes the value `χ(-p^i) = -(-1)^i` on the fixing element `c⁻¹σ`.
  have hval : χ.changeLevel hm ((-u : (ZMod N)ˣ) : ZMod N) = -(-1) ^ i := by
    -- Reduce to level `m`, where `-u` becomes `-p^i`.
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val hm,
      ZMod.unitsMap_neg, hv hm hpm, Units.val_neg, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime]
    rw [neg_eq_neg_one_mul ((p : ZMod m) ^ i), map_mul, map_pow, hodd, hpχ, neg_one_mul]
  have hi : Odd i := by
    have ht := (mem_intermediateFieldEquivSubgroupChar_iff N L ℂ E _).mp hχ _ hfix
    rw [ha, hval, neg_eq_iff_eq_neg] at ht
    exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).mp ht
  have hs := (realCyclotomicSubfield_le_iff h₂ E).mp hE _ hfix
  have hpnd : ¬ p ∣ 2 ^ (n + 1) := fun hd ↦ hp₂
    ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow hd))
  let v := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpnd)
  have hpow : v ^ i ∈ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 1)))ˣ) := by
    rw [ha, ZMod.unitsMap_neg, hv h₂ hpnd] at hs
    rw [Subgroup.mem_zpowers_neg_one_iff]
    simpa only [v, neg_eq_iff_eq_neg, neg_neg, or_comm] using hs
  have hord : orderOf v ∣ 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_two, Nat.reduceSub, mul_one] using orderOf_dvd_natCard v
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime
    ((hi.coprime_two_right.pow_right n).coprime_dvd_right hord)
  have hv' : v ∈ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 1)))ˣ) :=
    hj ▸ Subgroup.pow_mem _ hpow j
  exact (by simpa only [Subgroup.mem_zpowers_neg_one_iff, Units.ext_iff, v,
    ZMod.coe_unitOfCoprime, Units.val_one, Units.val_neg, not_or] using hnot :
    v ∉ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 1)))ˣ)) hv'

end TauCeti.IsCyclotomicExtension.Rat
