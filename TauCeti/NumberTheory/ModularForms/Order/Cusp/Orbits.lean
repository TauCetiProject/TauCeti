/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.Cusps.Regularity
public import TauCeti.NumberTheory.ModularForms.Cusps.TranslationOrbit.Projective
public import TauCeti.NumberTheory.ModularForms.Norm.Projective
public import TauCeti.NumberTheory.ModularForms.QExpansion.Irregular
import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups

/-!
# Vanishing orders on cusp orbits of `Γ \ ∂ℍ`

For finite-index `Γ ≤ SL(2, ℤ)`, transporting `TauCeti.ModularForm.geometricOrderAtCusp` along
`Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit` yields the `ℚ`-valued cusp order
`orderAtCuspOrbit f C` on `(Γ.map sl2zToPSL2R).CuspOrbit`. We establish representative evaluation
at `γ ∈ SL(2, ℤ)`, zero-detection, cuspidality via cusp orders, product additivity, the
regular/even vs irregular/odd-weight parity dichotomy, and `[CuspFormClass]` lower bounds (`1` vs
`1 / 2`).

## References

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §§2.4,
  3.2–3.3, 3.6, and the errata to pp. 74–75.
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti.ModularForm

variable {Γ : Subgroup SL(2, ℤ)} {k k₁ k₂ : ℤ}
variable {F F₁ F₂ F₃ : Type*} [FunLike F ℍ ℂ] [FunLike F₁ ℍ ℂ] [FunLike F₂ ℍ ℂ] [FunLike F₃ ℍ ℂ]

section Slash

variable [Γ.FiniteIndex] [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- The `ℚ`-valued vanishing order of a slash-invariant form on a cusp orbit, transported from
`geometricOrderAtCusp` along `Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit`. -/
def orderAtCuspOrbit (f : F) (C : (Γ.map sl2zToPSL2R).CuspOrbit) : ℚ :=
  geometricOrderAtCusp f (Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit.symm C)

/-- Unfolding `orderAtCuspOrbit` across module boundaries. -/
theorem orderAtCuspOrbit_def (f : F) (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    orderAtCuspOrbit f C =
      geometricOrderAtCusp f (Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit.symm C) := (rfl)

/-- Under `Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit`, `orderAtCuspOrbit` agrees with
`geometricOrderAtCusp`. -/
@[simp] theorem orderAtCuspOrbit_cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit (f : F)
    (c : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) :
    orderAtCuspOrbit f (Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit c) =
      geometricOrderAtCusp f c := by
  rw [orderAtCuspOrbit_def, Equiv.symm_apply_apply]

/-- The cusp order on every cusp orbit is nonnegative. -/
theorem orderAtCuspOrbit_nonneg (f : F) (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    0 ≤ orderAtCuspOrbit f C := geometricOrderAtCusp_nonneg f _

/-- The zero form has cusp order `0` at every cusp orbit. -/
@[simp] theorem orderAtCuspOrbit_zero [Zero F] [IsZeroApply F]
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) : orderAtCuspOrbit (0 : F) C = 0 := by
  rw [orderAtCuspOrbit_def, geometricOrderAtCusp_zero]

/-- For finite-index `Γ`, `orderAtCuspOrbit f` has finite support. -/
theorem hasFiniteSupport_orderAtCuspOrbit (f : F) :
    Function.HasFiniteSupport (orderAtCuspOrbit (Γ := Γ) (k := k) f) := Set.toFinite _

/-- The cusp order on every cusp orbit is a half-integer `m / 2` for some `m : ℕ`. -/
theorem exists_orderAtCuspOrbit_eq_natCast_div_two (f : F) (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    ∃ m : ℕ, orderAtCuspOrbit f C = (m : ℚ) / 2 :=
  exists_geometricOrderAtCusp_eq_natCast_div_two f _

end Slash

section Modular

variable [Γ.FiniteIndex] [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- Evaluation at an integral representative `γ ∈ SL(2, ℤ)`. -/
@[simp] theorem orderAtCuspOrbit_cuspOrbitOfSL2Z (f : F) (γ : SL(2, ℤ)) :
    orderAtCuspOrbit f (Γ.cuspOrbitOfSL2Z γ) =
      TauCeti.orderAtCusp
        (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).widthInfty
        (⇑f ∣[k] mapGL ℝ γ) := by
  rw [orderAtCuspOrbit_def,
    Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit_symm_cuspOrbitOfSL2Z,
    geometricOrderAtCusp_mk, MonoidHom.coe_rangeRestrict, map_inv (mapGL ℝ) γ, inv_inv]
  have hnat := natCast_cuspTranslationOrbitWidth_mk_inv_eq_strictWidthInfty
    (Γ := Γ.adjoinNegOne) γ
  rw [cuspTranslationOrbitWidth_mk] at hnat
  conv_rhs at hnat =>
    rw [Subgroup.map_mapGL_adjoinNegOne, ← Subgroup.adjoinNegOne_conj, ← Subgroup.widthInfty]
  rw [hnat]

omit [Γ.FiniteIndex] in
private lemma periodic_two_mul_widthInfty_slash_mapGL (f : F) (γ : SL(2, ℤ)) :
    Periodic ((⇑f ∣[k] mapGL ℝ γ) ∘ ofComplex)
      ((2 * (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).widthInfty : ℝ)) := by
  simpa only [← _root_.ModularForm.coe_translate f (mapGL ℝ γ)] using
    SlashInvariantFormClass.periodic_comp_ofComplex
      (_root_.ModularForm.translate f (mapGL ℝ γ))
      (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ •
        (Γ : Subgroup (GL (Fin 2) ℝ))).two_mul_widthInfty_mem_strictPeriods

private lemma analyticAt_cuspFunction_two_mul_widthInfty_slash_mapGL (f : F) (γ : SL(2, ℤ)) :
    AnalyticAt ℂ
      (cuspFunction
        (2 * (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).widthInfty)
        (⇑f ∣[k] mapGL ℝ γ))
      0 := by
  set Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))
  simpa only [← _root_.ModularForm.coe_translate f (mapGL ℝ γ)] using
    ModularFormClass.analyticAt_cuspFunction_zero (_root_.ModularForm.translate f (mapGL ℝ γ))
      (mul_pos two_pos Γγ.widthInfty_pos) Γγ.two_mul_widthInfty_mem_strictPeriods

private lemma analyticOrderAt_cuspFunction_two_mul_widthInfty_slash_mapGL_ne_top {f : F}
    (hf : (⇑f : ℍ → ℂ) ≠ 0) (γ : SL(2, ℤ)) :
    analyticOrderAt
      (cuspFunction
        (2 * (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).widthInfty)
        (⇑f ∣[k] mapGL ℝ γ))
      0 ≠ ⊤ := by
  set Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))
  rw [← _root_.ModularForm.coe_translate f (mapGL ℝ γ)]
  exact analyticOrderAt_cuspFunction_ne_top (mul_pos two_pos Γγ.widthInfty_pos)
    Γγ.two_mul_widthInfty_mem_strictPeriods (_root_.ModularForm.coe_translate_ne_zero hf _)

/-- Nonzero complex scalar multiples have the same cusp order on every cusp orbit. -/
@[simp] theorem orderAtCuspOrbit_smul [SMul ℂ F] [IsSMulApply ℂ F] {c : ℂ} (hc : c ≠ 0) (f : F)
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) : orderAtCuspOrbit (c • f) C = orderAtCuspOrbit f C := by
  obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
  rw [orderAtCuspOrbit_cuspOrbitOfSL2Z, orderAtCuspOrbit_cuspOrbitOfSL2Z, FunLike.coe_smul,
    _root_.ModularForm.smul_slash_of_det_pos k
      (by rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL]; exact one_pos)]
  exact TauCeti.orderAtCusp_smul (analyticAt_cuspFunction_two_mul_widthInfty_slash_mapGL f γ) hc

/-- Nonzero `f` has positive cusp order at `Γ.cuspOrbitOfSL2Z γ` iff `f ∣[k] γ` vanishes at `i∞`. -/
theorem orderAtCuspOrbit_cuspOrbitOfSL2Z_pos_iff {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0) (γ : SL(2, ℤ)) :
    0 < orderAtCuspOrbit f (Γ.cuspOrbitOfSL2Z γ) ↔ IsZeroAtImInfty (⇑f ∣[k] mapGL ℝ γ) := by
  set Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))
  have h2w : 0 < 2 * Γγ.widthInfty := mul_pos two_pos Γγ.widthInfty_pos
  rw [orderAtCuspOrbit_cuspOrbitOfSL2Z, ← _root_.ModularForm.coe_translate f (mapGL ℝ γ),
    orderAtCusp_pos_iff Γγ.widthInfty_pos Γγ.two_mul_widthInfty_mem_strictPeriods
      (_root_.ModularForm.coe_translate_ne_zero hf _),
    _root_.ModularForm.coe_translate f (mapGL ℝ γ),
    UpperHalfPlane.cuspFunction_apply_zero h2w
      (analyticAt_cuspFunction_two_mul_widthInfty_slash_mapGL f γ)
      (periodic_two_mul_widthInfty_slash_mapGL f γ)]
  let fγ : ModularForm Γγ k := _root_.ModularForm.translate f (mapGL ℝ γ)
  exact ⟨_root_.ModularForm.isZeroAtImInfty_of_valueAtInfty_eq_zero fγ,
    IsZeroAtImInfty.valueAtInfty_eq_zero⟩

/-- Nonzero `f` has cusp order `0` at `Γ.cuspOrbitOfSL2Z γ` iff `f ∣[k] γ` is nonzero at `i∞`. -/
theorem orderAtCuspOrbit_cuspOrbitOfSL2Z_eq_zero_iff {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (γ : SL(2, ℤ)) :
    orderAtCuspOrbit f (Γ.cuspOrbitOfSL2Z γ) = 0 ↔ ¬IsZeroAtImInfty (⇑f ∣[k] mapGL ℝ γ) := by
  rw [← (orderAtCuspOrbit_cuspOrbitOfSL2Z_pos_iff hf γ).not, not_lt, le_antisymm_iff,
    and_iff_left (orderAtCuspOrbit_nonneg f _)]

/-- Zero-detection for `orderAtCuspOrbit` of a nonzero modular form. -/
theorem orderAtCuspOrbit_eq_zero_iff {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    orderAtCuspOrbit f C = 0 ↔
      ∀ γ : SL(2, ℤ), Γ.cuspOrbitOfSL2Z γ = C → ¬IsZeroAtImInfty (⇑f ∣[k] mapGL ℝ γ) := by
  obtain ⟨γ₀, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
  exact ⟨fun h0 γ hγ ↦ (orderAtCuspOrbit_cuspOrbitOfSL2Z_eq_zero_iff hf γ).mp (hγ.symm ▸ h0),
    fun h ↦ (orderAtCuspOrbit_cuspOrbitOfSL2Z_eq_zero_iff hf γ₀).mpr (h γ₀ rfl)⟩

/-- Positivity characterization for `orderAtCuspOrbit` of a nonzero modular form. -/
theorem orderAtCuspOrbit_pos_iff {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    0 < orderAtCuspOrbit f C ↔
      ∃ γ : SL(2, ℤ), Γ.cuspOrbitOfSL2Z γ = C ∧ IsZeroAtImInfty (⇑f ∣[k] mapGL ℝ γ) := by
  rw [(orderAtCuspOrbit_nonneg f C).lt_iff_ne, ne_comm]
  simpa only [not_forall, Classical.not_not, exists_prop] using
    (orderAtCuspOrbit_eq_zero_iff hf C).not

/-- At a regular cusp `Γ.cuspOrbitOfSL2Z γ`, cusp order equals the `q`-expansion order. -/
theorem orderAtCuspOrbit_cuspOrbitOfSL2Z_eq_qExpansionOrderAtCusp_of_isRegularCusp (f : F)
    {γ : SL(2, ℤ)} (hreg : Γ.IsRegularCusp (Γ.cuspOrbitOfSL2Z γ)) :
    orderAtCuspOrbit f (Γ.cuspOrbitOfSL2Z γ) =
      (qExpansionOrderAtCusp
        (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).widthInfty
        (⇑f ∣[k] mapGL ℝ γ) : ℚ) := by
  set Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))
  let fγ : ModularForm Γγ k := _root_.ModularForm.translate f (mapGL ℝ γ)
  have hw_mem := Γγ.isRegularAtInfty_iff.mp ((Γ.isRegularCusp_cuspOrbitOfSL2Z γ).mp hreg)
  have : Fact (IsCusp OnePoint.infty Γγ) :=
    ⟨Γγ.isCusp_of_mem_strictPeriods Γγ.widthInfty_pos hw_mem⟩
  rw [orderAtCuspOrbit_cuspOrbitOfSL2Z, ← _root_.ModularForm.coe_translate f (mapGL ℝ γ)]
  exact TauCeti.orderAtCusp_eq_qExpansionOrderAtCusp Γγ.widthInfty_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex fγ hw_mem)
    (ModularFormClass.bdd_at_infty fγ) (ModularFormClass.holo fγ)

/-- At a regular cusp orbit, `orderAtCuspOrbit f C` is a natural number regardless of weight. -/
theorem exists_orderAtCuspOrbit_eq_natCast_of_isRegularCusp (f : F)
    {C : (Γ.map sl2zToPSL2R).CuspOrbit} (hreg : Γ.IsRegularCusp C) :
    ∃ m : ℕ, orderAtCuspOrbit f C = m := by
  obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
  rw [orderAtCuspOrbit_cuspOrbitOfSL2Z_eq_qExpansionOrderAtCusp_of_isRegularCusp f hreg,
    qExpansionOrderAtCusp_def]
  exact ⟨_, Int.cast_natCast _⟩

/-- In even weight, `orderAtCuspOrbit f C` is a natural number at every cusp orbit. -/
theorem exists_orderAtCuspOrbit_eq_natCast_of_even (f : F) (hk : Even k)
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) : ∃ m : ℕ, orderAtCuspOrbit f C = m := by
  obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
  rw [orderAtCuspOrbit_cuspOrbitOfSL2Z, ← _root_.ModularForm.coe_translate f (mapGL ℝ γ)]
  exact exists_orderAtCusp_eq_natCast_of_even (_root_.ModularForm.translate f (mapGL ℝ γ)) hk

/-- For nonzero modular `f` of odd weight, the order at an irregular cusp is `m + 1 / 2`. -/
theorem exists_orderAtCuspOrbit_eq_natCast_add_half_of_odd_of_not_isRegularCusp (f : F)
    (hf : (⇑f : ℍ → ℂ) ≠ 0) (hk : Odd k) {C : (Γ.map sl2zToPSL2R).CuspOrbit}
    (hirr : ¬Γ.IsRegularCusp C) : ∃ m : ℕ, orderAtCuspOrbit f C = (m : ℚ) + 1 / 2 := by
  obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
  rw [orderAtCuspOrbit_cuspOrbitOfSL2Z, ← _root_.ModularForm.coe_translate f (mapGL ℝ γ)]
  exact exists_orderAtCusp_eq_natCast_add_half_of_odd_of_not_isRegularAtInfty
    (_root_.ModularForm.translate f (mapGL ℝ γ))
    (_root_.ModularForm.coe_translate_ne_zero hf _)
    hk (mt (Γ.isRegularCusp_cuspOrbitOfSL2Z γ).mpr hirr)

end Modular

/-- **Cuspidality via cusp-orbit orders**: nonzero `f` belongs to `ModularForm.cuspFormSubmodule`
iff `0 < orderAtCuspOrbit f C` at every cusp orbit `C`. -/
theorem _root_.ModularForm.mem_cuspFormSubmodule_iff_forall_orderAtCuspOrbit_pos [Γ.FiniteIndex]
    {f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k} (hf : f ≠ 0) :
    f ∈ _root_.ModularForm.cuspFormSubmodule (Γ : Subgroup (GL (Fin 2) ℝ)) k ↔
      ∀ C : (Γ.map sl2zToPSL2R).CuspOrbit, 0 < orderAtCuspOrbit f C := by
  have hf' : (⇑f : ℍ → ℂ) ≠ 0 := FunLike.coe_zero_iff.not.mpr hf
  rw [_root_.ModularForm.mem_cuspFormSubmodule_iff, _root_.ModularForm.isCuspForm_iff]
  constructor
  · intro hC C
    obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    rw [orderAtCuspOrbit_cuspOrbitOfSL2Z_pos_iff hf' γ]
    have hcγ : IsCusp (mapGL ℝ γ • ∞) (Γ : Subgroup (GL (Fin 2) ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr <|
        isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩
    exact hC hcγ (mapGL ℝ γ) rfl
  · intro h c hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)]
    intro γ _
    rw [_root_.ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact (orderAtCuspOrbit_cuspOrbitOfSL2Z_pos_iff hf' γ).mp (h _)

/-- **Additivity on products of nonzero modular forms at cusps (`ModularFormClass` form)**. -/
theorem orderAtCuspOrbit_eq_add_of_coe_eq_mul [Γ.FiniteIndex]
    [ModularFormClass F₁ (Γ : Subgroup (GL (Fin 2) ℝ)) k₁]
    [ModularFormClass F₂ (Γ : Subgroup (GL (Fin 2) ℝ)) k₂]
    [ModularFormClass F₃ (Γ : Subgroup (GL (Fin 2) ℝ)) (k₁ + k₂)]
    (f : F₁) (g : F₂) (fg : F₃) (hfg : ⇑fg = ⇑f * ⇑g)
    (hf : (⇑f : ℍ → ℂ) ≠ 0) (hg : (⇑g : ℍ → ℂ) ≠ 0) (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    orderAtCuspOrbit fg C = orderAtCuspOrbit f C + orderAtCuspOrbit g C := by
  obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
  rw [orderAtCuspOrbit_cuspOrbitOfSL2Z, orderAtCuspOrbit_cuspOrbitOfSL2Z,
    orderAtCuspOrbit_cuspOrbitOfSL2Z, hfg, _root_.ModularForm.mul_slash, det_mapGL, Units.val_one,
    abs_one, one_smul]
  exact TauCeti.orderAtCusp_mul
    (analyticAt_cuspFunction_two_mul_widthInfty_slash_mapGL f γ)
    (analyticAt_cuspFunction_two_mul_widthInfty_slash_mapGL g γ)
    (analyticOrderAt_cuspFunction_two_mul_widthInfty_slash_mapGL_ne_top hf γ)
    (analyticOrderAt_cuspFunction_two_mul_widthInfty_slash_mapGL_ne_top hg γ)

/-- Additivity of `orderAtCuspOrbit` on products of nonzero modular forms. -/
theorem _root_.ModularForm.orderAtCuspOrbit_mul [Γ.FiniteIndex]
    (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k₁)
    (g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k₂)
    (hf : f ≠ 0) (hg : g ≠ 0) (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    orderAtCuspOrbit (f.mul g) C = orderAtCuspOrbit f C + orderAtCuspOrbit g C :=
  orderAtCuspOrbit_eq_add_of_coe_eq_mul f g (f.mul g) (_root_.ModularForm.coe_mul f g)
    (FunLike.coe_zero_iff.not.mpr hf) (FunLike.coe_zero_iff.not.mpr hg) C

section Cusp

variable [Γ.FiniteIndex] [CuspFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- Every nonzero cusp form has strictly positive vanishing order at every cusp orbit. -/
theorem orderAtCuspOrbit_pos {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0) (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    0 < orderAtCuspOrbit f C := by
  obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
  rw [orderAtCuspOrbit_cuspOrbitOfSL2Z_pos_iff hf γ, ← _root_.CuspForm.coe_translate f (mapGL ℝ γ)]
  exact CuspFormClass.zero_at_infty (_root_.CuspForm.translate f (mapGL ℝ γ))

/-- Every nonzero cusp form has vanishing order at least `1 / 2` at every cusp orbit. -/
theorem one_div_two_le_orderAtCuspOrbit {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) : 1 / 2 ≤ orderAtCuspOrbit f C := by
  obtain ⟨m, hm⟩ := exists_orderAtCuspOrbit_eq_natCast_div_two f C
  have hpos := orderAtCuspOrbit_pos hf C
  rw [hm] at hpos ⊢
  have : (1 : ℚ) ≤ m := by
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast (by linarith : (0 : ℚ) < m) : 0 < m)
  linarith

/-- At a regular cusp orbit, every nonzero cusp form has vanishing order at least `1`. -/
theorem one_le_orderAtCuspOrbit_of_isRegularCusp {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0)
    {C : (Γ.map sl2zToPSL2R).CuspOrbit} (hreg : Γ.IsRegularCusp C) : 1 ≤ orderAtCuspOrbit f C := by
  obtain ⟨m, hm⟩ := exists_orderAtCuspOrbit_eq_natCast_of_isRegularCusp f hreg
  rw [hm]; norm_cast; have : 0 < m := (by exact_mod_cast hm ▸ orderAtCuspOrbit_pos hf C); omega

/-- In even weight, every nonzero cusp form has vanishing order at least `1` at every cusp orbit. -/
theorem one_le_orderAtCuspOrbit_of_even {f : F} (hf : (⇑f : ℍ → ℂ) ≠ 0) (hk : Even k)
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) : 1 ≤ orderAtCuspOrbit f C := by
  obtain ⟨m, hm⟩ := exists_orderAtCuspOrbit_eq_natCast_of_even f hk C
  rw [hm]; norm_cast; have : 0 < m := (by exact_mod_cast hm ▸ orderAtCuspOrbit_pos hf C); omega

end Cusp

end TauCeti.ModularForm

end
