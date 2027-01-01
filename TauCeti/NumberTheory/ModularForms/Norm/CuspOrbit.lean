/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Norm.Projective
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Regular
import TauCeti.NumberTheory.ModularForms.Cusps.Codimension
import TauCeti.NumberTheory.ModularForms.QExpansion.Irregular
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL

/-!
# Geometric cusp orders on the compactified quotient

The projective valence formula sums over translation orbits on the cosets of `±H`.
The compactified quotient indexes its boundary by cusp orbits of the image of
`H` in `PSL(2, ℝ)`. The equivalence `Subgroup.cuspTranslationOrbitEquivCuspOrbit`
matches these conventions, sending the coset of `γ⁻¹` to the cusp of `γ ∞`.
Its width is the signed width, so the geometric order uses the parameter of twice
that width when the translation of signed width lifts only with negative sign.

The construction follows `Subgroup.cuspOrbitsEquivCuspOrbit` on representatives.
See Diamond and Shurman, *A First Course in Modular Forms*, §§3.2–3.3 and the
errata for pp. 74–75.
-/

public section

open Matrix Matrix.SpecialLinearGroup TauCeti.ModularForm ModularGroup
open scoped MatrixGroups ModularForm Pointwise

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- The translation orbit used by the projective norm formula at `γ ∞`. -/
noncomputable def projectiveCuspTranslationOrbit (γ : SL(2, ℤ)) :
    CuspTranslationOrbit (H.adjoinNegOne.map (mapGL ℝ)) :=
  ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹) :
    𝒮ℒ ⧸ (H.adjoinNegOne.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧

theorem projectiveCuspTranslationOrbit_def (γ : SL(2, ℤ)) :
    H.projectiveCuspTranslationOrbit γ =
      ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹) :
        𝒮ℒ ⧸ (H.adjoinNegOne.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ := (rfl)

/-- The period of the projective coset is the signed cusp width. -/
@[simp]
theorem cuspTranslationOrbitWidth_projectiveCuspTranslationOrbit (γ : SL(2, ℤ)) :
    cuspTranslationOrbitWidth (H.projectiveCuspTranslationOrbit γ) = H.signedWidth γ := by
  rw [projectiveCuspTranslationOrbit_def]
  apply Nat.dvd_antisymm
  · rw [cuspTranslationOrbitWidth_mk_dvd_iff, inv_inv]
    exact H.conj_T_pow_signedWidth_mem γ
  · rw [signedWidth_dvd_iff]
    simpa only [inv_inv] using (cuspTranslationOrbitWidth_mk_dvd_iff
      (Γ := H.adjoinNegOne) γ⁻¹ _).mp dvd_rfl

/-- Every projective translation orbit has an integral scaling matrix. -/
theorem projectiveCuspTranslationOrbit_surjective :
    Function.Surjective H.projectiveCuspTranslationOrbit := by
  intro c
  induction c using CuspTranslationOrbit.induction_on with
  | h γ => exact ⟨γ⁻¹, by rw [projectiveCuspTranslationOrbit_def, inv_inv]⟩

variable [H.FiniteIndex]

/-- Two scaling matrices give the same projective translation orbit exactly when
they represent the same cusp of the compactified quotient. -/
theorem projectiveCuspTranslationOrbit_eq_iff (γ δ : SL(2, ℤ)) :
    H.projectiveCuspTranslationOrbit γ = H.projectiveCuspTranslationOrbit δ ↔
      H.cuspOrbitOfSL2Z γ = H.cuspOrbitOfSL2Z δ := by
  rw [projectiveCuspTranslationOrbit_def, projectiveCuspTranslationOrbit_def,
    cuspOrbitOfSL2Z_eq_iff]
  constructor
  · intro he
    have h := cuspOrbitOfSL2Z_inv_eq_of_cuspTranslationOrbit_mk_eq he
    rw [inv_inv, inv_inv, cuspOrbitOfSL2Z_eq_iff] at h
    obtain ⟨g, hg, hc⟩ := h
    rcases mem_adjoinNegOne_iff.mp hg with hg | hg
    · exact ⟨g, hg, hc⟩
    · exact ⟨-g, hg, by rw [mul_neg, neg_mul]; simpa using hc⟩
  · rintro ⟨g, hg, hc⟩
    -- Absorb the sign of the upper triangular matrix into the subgroup.
    obtain ⟨j, hj⟩ : ∃ j : ℤ, γ * T ^ j * δ⁻¹ ∈ H.adjoinNegOne := by
      rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
      · refine ⟨(γ⁻¹ * g * δ) 0 1, ?_⟩
        rw [← h, mul_assoc γ⁻¹, mul_inv_cancel_left, mul_inv_cancel_right]
        exact H.le_adjoinNegOne hg
      · refine ⟨-(γ⁻¹ * g * δ) 0 1, ?_⟩
        rw [← neg_eq_iff_eq_neg.mpr h, mul_neg, neg_mul, mul_assoc γ⁻¹, mul_inv_cancel_left,
          mul_inv_cancel_right]
        exact mem_adjoinNegOne_iff.mpr (.inr (by simpa using hg))
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr ⟨⟨_, mem_zpowers_iff.mpr ⟨j, rfl⟩⟩, ?_⟩
    dsimp only
    rw [Subgroup.mk_smul, MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq,
      mem_subgroupOf]
    simpa only [coe_mul, InvMemClass.coe_inv, MonoidHom.coe_rangeRestrict, coe_TSL_zpow,
      coe_GL_eq_mapGL, map_inv, inv_inv, map_mul, mul_assoc] using mem_map_of_mem (mapGL ℝ) hj

/-- Translation orbits on the cosets of `±H` correspond to geometric cusps of `H`. -/
noncomputable def cuspTranslationOrbitEquivCuspOrbit :
    CuspTranslationOrbit (H.adjoinNegOne.map (mapGL ℝ)) ≃ (H.map sl2zToPSL2R).CuspOrbit :=
  (Setoid.quotientKerEquivOfSurjective _ H.projectiveCuspTranslationOrbit_surjective).symm.trans <|
    (Quotient.congrRight fun γ δ ↦ H.projectiveCuspTranslationOrbit_eq_iff γ δ).trans <|
      Setoid.quotientKerEquivOfSurjective _ H.cuspOrbitOfSL2Z_surjective

@[simp]
theorem cuspTranslationOrbitEquivCuspOrbit_apply (γ : SL(2, ℤ)) :
    H.cuspTranslationOrbitEquivCuspOrbit (H.projectiveCuspTranslationOrbit γ) =
      H.cuspOrbitOfSL2Z γ := by
  -- The two kernel quotients and the change of relation preserve representatives by definition.
  rw [cuspTranslationOrbitEquivCuspOrbit, Equiv.trans_apply,
    (Equiv.symm_apply_eq _).mpr (show H.projectiveCuspTranslationOrbit γ =
      (Setoid.quotientKerEquivOfSurjective _ H.projectiveCuspTranslationOrbit_surjective)
        (Quotient.mk _ γ) from rfl)]
  rfl

@[simp]
theorem cuspTranslationOrbitEquivCuspOrbit_symm_apply (γ : SL(2, ℤ)) :
    H.cuspTranslationOrbitEquivCuspOrbit.symm (H.cuspOrbitOfSL2Z γ) =
      H.projectiveCuspTranslationOrbit γ :=
  (Equiv.symm_apply_eq _).mpr (H.cuspTranslationOrbitEquivCuspOrbit_apply γ).symm

/-- The sum of the signed widths over any choice of scaling matrices for the
geometric cusps equals the projective index. -/
theorem finsum_signedWidth_eq_projectiveIndex
    (σ : (H.map sl2zToPSL2R).CuspOrbit → SL(2, ℤ))
    (hσ : Function.RightInverse σ H.cuspOrbitOfSL2Z) :
    ∑ᶠ C, H.signedWidth (σ C) = H.projectiveIndex := by
  have hw (C) : H.signedWidth (σ C) =
      cuspTranslationOrbitWidth (H.cuspTranslationOrbitEquivCuspOrbit.symm C) := by
    rw [← H.cuspTranslationOrbitWidth_projectiveCuspTranslationOrbit,
      ← H.cuspTranslationOrbitEquivCuspOrbit_symm_apply, hσ C]
  simp_rw [hw]
  rw [finsum_comp_equiv H.cuspTranslationOrbitEquivCuspOrbit.symm,
    finsum_eq_sum_of_fintype, sum_cuspTranslationOrbitWidth, card_quotient_mapGL_eq_index,
    projectiveIndex_def]

/-- Regularity of a geometric cusp agrees with regularity at infinity for
the translated modular form, including when `-1 ∈ H`. -/
theorem isRegular_cuspOrbitOfSL2Z_iff_isRegularAtInfty (γ : SL(2, ℤ)) :
    (H.cuspOrbitOfSL2Z γ).IsRegular (H.map (SpecialLinearGroup.map (Int.castRingHom ℝ))) ↔
      (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • H.map (mapGL ℝ)).IsRegularAtInfty := by
  have hσ : sl2zToPSL2R γ⁻¹ • (sl2zToPSL2R γ • (OnePoint.infty : OnePoint ℝ)) =
      OnePoint.infty := by
    rw [map_inv, inv_smul_smul]
  obtain ⟨D, hc, hs⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum hσ
  have hD : D.cuspOrbit = H.cuspOrbitOfSL2Z γ :=
    Subtype.ext (by rw [D.cuspOrbit_val, cuspOrbitOfSL2Z_val, hc])
  rw [sl2zToPSL2R_apply] at hs
  have hmap : (mapGL ℝ).comp (SpecialLinearGroup.map (Int.castRingHom ℝ)) =
      (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := by
    exact MonoidHom.ext fun g ↦ mapGL_map_algebraMap (S := ℝ) g
  rw [CuspOrbit.isRegular_iff_isRegularAtInfty H.map_mk'_map_specialLinearGroupMap hD hs.symm,
    map_map, hmap, ← MonoidHom.comp_apply, hmap, map_inv]

end Subgroup

namespace TauCeti.ModularForm

open _root_.UpperHalfPlane _root_.MulAction

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
  [ModularFormClass F (H.map (mapGL ℝ)) k]

/-- Read the geometric order at `γ ∞` on the translate, using its projective width. -/
theorem geometricOrderAtCusp_of_cuspOrbitOfSL2Z_eq (f : F)
    {C : (H.map sl2zToPSL2R).CuspOrbit} {γ : SL(2, ℤ)} (hγ : H.cuspOrbitOfSL2Z γ = C) :
    geometricOrderAtCusp f (H.cuspTranslationOrbitEquivCuspOrbit.symm C) =
      orderAtCusp (H.signedWidth γ) (⇑f ∣[k] mapGL ℝ γ) := by
  rw [← hγ, Subgroup.cuspTranslationOrbitEquivCuspOrbit_symm_apply,
    ← H.cuspTranslationOrbitWidth_projectiveCuspTranslationOrbit γ,
    Subgroup.projectiveCuspTranslationOrbit_def, geometricOrderAtCusp_mk,
    cuspTranslationOrbitWidth_mk, MonoidHom.coe_rangeRestrict, map_inv (mapGL ℝ), inv_inv]

open Classical in
/-- The geometric order on the compactified quotient has fractional part `1/2`
exactly at an irregular cusp in odd weight. -/
theorem fract_geometricOrderAtCusp (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (C : (H.map sl2zToPSL2R).CuspOrbit) :
    Int.fract (geometricOrderAtCusp f (H.cuspTranslationOrbitEquivCuspOrbit.symm C)) =
      if ¬C.IsRegular (H.map (SpecialLinearGroup.map (Int.castRingHom ℝ))) ∧ Odd k
      then 1 / 2 else 0 := by
  obtain ⟨γ, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
  have he : ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • H.map (mapGL ℝ) =
      (ConjAct.toConjAct γ⁻¹ • H).map (mapGL ℝ) := by
    rw [Subgroup.conjAct_smul_eq_map, Subgroup.conjAct_smul_eq_map,
      Subgroup.map_map_conj, map_inv (mapGL ℝ)]
  have := Subgroup.isArithmetic_conj_of_mem (K := H.map (mapGL ℝ))
    (show (mapGL ℝ γ)⁻¹ ∈ 𝒮ℒ from inv_mem ⟨γ, rfl⟩)
  have hne : ⇑(_root_.ModularForm.translate f (mapGL ℝ γ)) ≠ 0 := by
    rwa [_root_.ModularForm.coe_translate, Ne, SlashAction.slash_eq_zero_iff]
  rw [geometricOrderAtCusp_of_cuspOrbitOfSL2Z_eq f rfl,
    Subgroup.natCast_signedWidth_eq_widthInfty, ← he, ← _root_.ModularForm.coe_translate,
    fract_orderAtCusp _ hne]
  simp only [Subgroup.isRegular_cuspOrbitOfSL2Z_iff_isRegularAtInfty,
    Subgroup.isRegularAtInfty_iff]

/-- The projective valence formula with its boundary sum indexed by the actual
cusps of the compactified quotient. -/
theorem valence_formula_cuspOrbit (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ o : orbitRel.Quotient (H.map (mapGL ℝ)) ℍ,
        (orderOfVanishingOnSubgroupOrbit f o : ℚ) / ModularGroup.ellipticOrderOnSubgroupOrbit o) +
      ∑ᶠ C : (H.map sl2zToPSL2R).CuspOrbit,
        geometricOrderAtCusp f (H.cuspTranslationOrbitEquivCuspOrbit.symm C) =
      (k : ℚ) * H.projectiveIndex / 12 := by
  rw [finsum_comp_equiv H.cuspTranslationOrbitEquivCuspOrbit.symm,
    finsum_eq_sum_of_fintype (geometricOrderAtCusp f)]
  exact valence_formula_projective f hf

end TauCeti.ModularForm
