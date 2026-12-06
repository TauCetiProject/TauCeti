/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.IntermediateField
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
import TauCeti.NumberTheory.ModularForms.Newforms.Satake

/-!
# Complex conjugation on the coefficient field of a newform

A newform and its dual generate the same coefficient field (`coefficientField_conj`).
Complex conjugation restricts to the involution `coefficientFieldConj` on this field. It is
the identity exactly when the newform is self-dual (`coefficientFieldConj_eq_one_iff`).
These results supply the involution used to classify totally real and CM coefficient fields in
`TauCeti.NumberTheory.ModularForms.Newforms.CoefficientField.CM`.

## Provenance

The restricted involution and its self-duality criterion follow David Kurniadi Angdinata's
[LeanBridge implementation](https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/CoefficientFieldCM.lean#L172-L212) (Apache-2.0).
Xiangmiao Yin proved stability using Tau Ceti’s good- and bad-prime coefficient formulas
and constructed the restriction with the intermediate-field map equivalence.

## References

* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.17.
-/

public section

open UpperHalfPlane TauCeti
open scoped ComplexConjugate

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)

private theorem exists_sq_norm_bad_coeff_eq_zpow {p : ℕ} (hp : p.Prime) (hN : p ∣ N)
    (hne : (qExpansion 1 f.toCuspForm).coeff p ≠ 0) :
    ∃ e : ℤ, ‖(qExpansion 1 f.toCuspForm).coeff p‖ ^ 2 = (p : ℝ) ^ e := by
  by_cases hχ : f.dirichletLift.FactorsThrough (N / p)
  · have hc := (DirichletCharacter.factorsThrough_div_iff_factorization_conductor_lt hp hN _).mp hχ
    have hv := (f.qExpansion_coeff_prime_ne_zero_iff hp hN).mp hne
    have h := f.qExpansion_coeff_prime_sq_of_factorization_eq_one hp (by omega) (by omega)
    have hunit : ‖primeToPart p f.dirichletLift p‖ = 1 := by
      rw [primeToPart_apply_prime hp]
      exact DirichletCharacter.unit_norm_eq_one _ _
    refine ⟨k - 2, ?_⟩
    simpa only [norm_pow, norm_mul, hunit, one_mul, norm_zpow, Complex.norm_natCast] using
      congrArg norm h
  · exact ⟨k - 1, f.sq_norm_qExpansion_coeff_prime_of_not_factorsThrough hp hN hχ⟩

private theorem conj_coeff_prime_mem {p : ℕ} (hp : p.Prime) :
    conj ((qExpansion 1 f.toCuspForm).coeff p) ∈ CoefficientField f := by
  set a := (qExpansion 1 f.toCuspForm).coeff p
  have ha : a ∈ CoefficientField f := coeff_mem_CoefficientField f ⟨p, hp.pos⟩
  by_cases hpN : p.Coprime N
  · let u := ZMod.unitOfCoprime p hpN
    have h : a = (f.χ u : ℂ) * conj a :=
      f.qExpansion_coeff_eq_χ_mul_conj hp hpN
    have heq : conj a = a / (f.χ u : ℂ) :=
      (eq_div_iff (Units.ne_zero _)).mpr ((mul_comm _ _).trans h.symm)
    exact heq ▸ div_mem ha (char_mem_CoefficientField f u)
  · by_cases ha₀ : a = 0
    · simp [ha₀]
    obtain ⟨e, he⟩ : ∃ e : ℤ, ‖a‖ ^ 2 = (p : ℝ) ^ e :=
      f.exists_sq_norm_bad_coeff_eq_zpow hp (by simpa [hp.coprime_iff_not_dvd] using hpN) ha₀
    have h : a * conj a = (p : ℂ) ^ e := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, he, Complex.ofReal_zpow, Complex.ofReal_natCast]
    have heq : conj a = (p : ℂ) ^ e / a := (eq_div_iff ha₀).mpr ((mul_comm _ _).trans h)
    exact heq ▸ div_mem (zpow_mem (natCast_mem _ _) _) ha

private theorem coefficientField_conj_le : CoefficientField f.conj ≤ CoefficientField f := by
  apply (CoefficientField_le_iff_forall_prime_and_char _ _).mpr
  constructor
  · intro p hp
    simpa only [qExpansion_coeff_conj] using f.conj_coeff_prime_mem hp
  · intro u
    simpa only [χ_conj, MonoidHom.inv_apply, Units.val_inv_eq_inv_val] using
      inv_mem (char_mem_CoefficientField f u)

/-- A newform and its complex conjugate generate the same coefficient field. -/
@[simp]
theorem coefficientField_conj : CoefficientField f.conj = CoefficientField f :=
  le_antisymm f.coefficientField_conj_le <| by
    simpa only [conj_conj] using f.conj.coefficientField_conj_le

/-- Complex conjugation maps the coefficient field onto itself. -/
theorem map_conj_coefficientField :
    (CoefficientField f).map (Complex.conjAe.restrictScalars ℚ : ℂ →ₐ[ℚ] ℂ) =
      CoefficientField f := by
  conv_rhs => rw [← f.coefficientField_conj]
  rw [CoefficientField_def, CoefficientField_def, IntermediateField.adjoin_map, ← Set.range_comp]
  exact congrArg _ <| congrArg _ <| funext fun n ↦ (f.qExpansion_coeff_conj n).symm

/-- The coefficient field of a newform is stable under complex conjugation. -/
theorem conj_mem_coefficientField {x : ℂ} (hx : x ∈ CoefficientField f) :
    conj x ∈ CoefficientField f := by
  rw [← f.map_conj_coefficientField]
  exact ((CoefficientField f).map_mem_map _).mpr hx

/-- Complex conjugation restricted to the coefficient field of a newform. -/
noncomputable def coefficientFieldConj : CoefficientField f ≃ₐ[ℚ] CoefficientField f :=
  (CoefficientField f).restrictConj f.map_conj_coefficientField

/-- The canonical involution acts by conjugation in the distinguished complex embedding. -/
@[simp]
theorem coe_coefficientFieldConj_apply (x : CoefficientField f) :
    (f.coefficientFieldConj x : ℂ) = conj (x : ℂ) :=
  (CoefficientField f).coe_restrictConj_apply f.map_conj_coefficientField x

/-- Conjugating twice fixes each element of the coefficient field. -/
@[simp]
theorem coefficientFieldConj_apply_apply (x : CoefficientField f) :
    f.coefficientFieldConj (f.coefficientFieldConj x) = x :=
  (CoefficientField f).restrictConj_apply_apply f.map_conj_coefficientField x

/-- Complex conjugation on the coefficient field is its own inverse. -/
@[simp]
theorem coefficientFieldConj_symm : f.coefficientFieldConj.symm = f.coefficientFieldConj :=
  (CoefficientField f).restrictConj_symm f.map_conj_coefficientField

/-- Complex conjugation on the coefficient field is trivial exactly for self-dual newforms. -/
theorem coefficientFieldConj_eq_one_iff : f.coefficientFieldConj = 1 ↔ f.IsSelfDual := by
  rw [isSelfDual_iff_forall_conj_coeff_eq]
  constructor
  · intro h n
    cases n with
    | zero => simp
    | succ n =>
      let m : ℕ+ := ⟨n + 1, n.succ_pos⟩
      have hn := f.coe_coefficientFieldConj_apply
        ⟨(qExpansion 1 f.toCuspForm).coeff m, coeff_mem_CoefficientField f m⟩
      simpa only [h, AlgEquiv.one_apply, m, PNat.mk_coe] using hn.symm
  · intro h
    let c : ℂ →ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
    have hc : c.comp (CoefficientField f).val = (CoefficientField f).val :=
      IntermediateField.algHom_ext_of_eq_adjoin ℚ (CoefficientField_def f) <| by
        rintro _ ⟨n, rfl⟩
        simpa [c] using h n
    apply AlgEquiv.ext fun x ↦ Subtype.ext ?_
    rw [coe_coefficientFieldConj_apply, AlgEquiv.one_apply]
    simpa [c] using DFunLike.congr_fun hc x

end HeckeRing.GL2.Newform
