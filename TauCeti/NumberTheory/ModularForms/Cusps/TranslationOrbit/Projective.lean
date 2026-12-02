/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
public import TauCeti.NumberTheory.ModularForms.Cusps.TranslationOrbit.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Projective cusp orbits and translation orbits

For finite-index `Γ ≤ SL(2, ℤ)`, constructs the canonical bijection
`Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit` between the geometric cusp translation orbits
`CuspTranslationOrbit ±Γ` and `(Γ.map sl2zToPSL2R).CuspOrbit`, and records
`TauCeti.ModularForm.cuspOrbitOfSL2Z_inv_eq_of_cuspTranslationOrbit_mk_eq`.

## References

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005],
  §§2.4, 3.2, 3.6.
-/

public section

open Function Matrix Matrix.SpecialLinearGroup MulAction UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti.ModularForm

/-- Integral matrices whose cosets lie in the same cusp translation orbit have inverses
representing the same cusp. -/
theorem cuspOrbitOfSL2Z_inv_eq_of_cuspTranslationOrbit_mk_eq {H : Subgroup SL(2, ℤ)}
    [H.FiniteIndex] {γ γ' : SL(2, ℤ)}
    (h : (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ)⟧ :
        CuspTranslationOrbit (H.map (mapGL ℝ))) =
      ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ')⟧) :
    H.cuspOrbitOfSL2Z γ⁻¹ = H.cuspOrbitOfSL2Z γ'⁻¹ := by
  obtain ⟨j, h₀, hh₀, hγ⟩ := cuspTranslationOrbit_mk_rangeRestrict_eq_iff.mp h
  refine (H.cuspOrbitOfSL2Z_eq_iff _ _).mpr ⟨h₀⁻¹, inv_mem hh₀, ?_⟩
  have hconj : γ⁻¹⁻¹ * h₀⁻¹ * γ'⁻¹ = ModularGroup.T ^ j := by rw [inv_inv, hγ]; group
  rw [hconj]; simp [ModularGroup.coe_T_zpow]

end TauCeti.ModularForm

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

private theorem cuspOrbitOfTranslationOrbit_adjoinNegOne_eq_iff (γ γ' : SL(2, ℤ)) :
    (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ)⟧ :
        TauCeti.ModularForm.CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) =
      ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ')⟧ ↔
        Γ.cuspOrbitOfSL2Z γ⁻¹ = Γ.cuspOrbitOfSL2Z γ'⁻¹ := by
  rw [TauCeti.ModularForm.cuspTranslationOrbit_mk_rangeRestrict_eq_iff,
    Γ.cuspOrbitOfSL2Z_eq_iff, inv_inv]
  constructor
  · rintro ⟨j, h₀, hh₀, hγ⟩
    rcases Subgroup.mem_adjoinNegOne_iff.mp hh₀ with hh₀ | hh₀
    · refine ⟨h₀⁻¹, inv_mem hh₀, ?_⟩
      rw [show γ * h₀⁻¹ * γ'⁻¹ = ModularGroup.T ^ j by rw [hγ]; group]
      simp [ModularGroup.coe_T_zpow]
    · refine ⟨-h₀⁻¹, by simpa using inv_mem hh₀, ?_⟩
      rw [show γ * (-h₀⁻¹) * γ'⁻¹ = -(ModularGroup.T ^ j) by
        rw [hγ]; simp only [mul_neg, neg_mul]; group]
      simp [ModularGroup.coe_T_zpow]
  · rintro ⟨h₀, hh₀, hc⟩
    set m : SL(2, ℤ) := γ * h₀ * γ'⁻¹ with hm_def
    rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with hm | hm
    · exact ⟨m 0 1, h₀⁻¹, Subgroup.mem_adjoinNegOne_iff.mpr (.inl (inv_mem hh₀)),
        by rw [← hm, hm_def]; group⟩
    · refine ⟨-m 0 1, -h₀⁻¹,
        Subgroup.mem_adjoinNegOne_iff.mpr (.inr (by simpa using inv_mem hh₀)), ?_⟩
      have hm' : ModularGroup.T ^ (-m 0 1) = -m := by conv_rhs => rw [hm, neg_neg]
      rw [mul_neg, hm', hm_def]; simp only [neg_mul, neg_neg]; group

/-- **Equivalence between geometric cusp translation orbits (`CuspTranslationOrbit ±Γ`) and
projective cusp orbits (`(Γ.map sl2zToPSL2R).CuspOrbit`)**. -/
noncomputable def cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit :
    TauCeti.ModularForm.CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)) ≃
      (Γ.map sl2zToPSL2R).CuspOrbit :=
  Equiv.ofBijective
    (TauCeti.ModularForm.CuspTranslationOrbit.lift (fun γ ↦ Γ.cuspOrbitOfSL2Z γ⁻¹)
      fun γ₁ γ₂ h ↦ (Γ.cuspOrbitOfTranslationOrbit_adjoinNegOne_eq_iff γ₁ γ₂).mp h)
    ⟨fun c₁ c₂ hc ↦ by
      induction c₁ using TauCeti.ModularForm.CuspTranslationOrbit.induction_on with | h γ₁ =>
      induction c₂ using TauCeti.ModularForm.CuspTranslationOrbit.induction_on with | h γ₂ =>
      simp only [TauCeti.ModularForm.CuspTranslationOrbit.lift_mk] at hc
      exact (Γ.cuspOrbitOfTranslationOrbit_adjoinNegOne_eq_iff γ₁ γ₂).mpr hc,
    fun C ↦ by
      obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
      exact ⟨⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧, by
        rw [TauCeti.ModularForm.CuspTranslationOrbit.lift_mk, inv_inv]⟩⟩

/-- `cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit` sends `⟦mk γ⟧` to `Γ.cuspOrbitOfSL2Z γ⁻¹`. -/
@[simp] theorem cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit_mk (γ : SL(2, ℤ)) :
    Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit
        (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ)⟧ :
          TauCeti.ModularForm.CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) =
      Γ.cuspOrbitOfSL2Z γ⁻¹ := by
  rw [cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit]
  exact (congrFun (Equiv.coe_ofBijective _ _) _).trans
    (TauCeti.ModularForm.CuspTranslationOrbit.lift_mk _ _ γ)

/-- The inverse of `cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit` sends `Γ.cuspOrbitOfSL2Z γ`
to `⟦mk γ⁻¹⟧`. -/
@[simp] theorem cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit_symm_cuspOrbitOfSL2Z (γ : SL(2, ℤ)) :
    Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit.symm (Γ.cuspOrbitOfSL2Z γ) =
      ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :=
  Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit.symm_apply_eq.mpr
    (by rw [cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit_mk, inv_inv])

end Subgroup

end
