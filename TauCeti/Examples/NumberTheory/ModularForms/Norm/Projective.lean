/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.Norm.Projective
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.Analysis.Complex.ModularForms.LevelOne.OrderOfVanishing
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Checks for the projective valence formula: `Δ`, `Γ(3)`, irregular cusps, `E₄` and `E₆`

The projective valence formula `TauCeti.ModularForm.valence_formula_projective` divides the native
mass `k · [SL(2, ℤ) : Γ] / 12` by `δ = [±Γ : Γ]`, which is `1` when `-I ∈ Γ` and `2` otherwise.
These checks tell this convention apart from an unconditional factor `2`, and test the halved
exponents at irregular cusps against additivity
(`ModularForm.geometricOrderAtCusp_mul`).

## Main results

* **`Δ` at level one** (`geometricOrderAtCusp_discriminant_eq_mass`). `-I ∈ SL(2, ℤ)`, so
  `δ = 1` (`Subgroup.relIndex_top_left`); the only cusp carries the geometric order `1` of `Δ`,
  which is the mass `12 · [SL(2, ℤ) : ±SL(2, ℤ)] / 12 = 1`. Halving the native mass would give
  `1 / 2`.
* **`Γ(3)`** (`TauCeti.CongruenceSubgroup.projectiveIndex_Gamma_three`,
  `TauCeti.CongruenceSubgroup.relIndex_adjoinNegOne_Gamma_three`,
  `Matrix.SpecialLinearGroup.mk_ne_mk_neg_and_slash_neg_of_odd`). Its index is `24` and its
  projective index `12`, so `δ = 2`. The matrices `γ` and `-γ` lie in different cosets of `Γ(3)`,
  and in odd weight the slash factor changes from `f ∣[k] γ` to `-(f ∣[k] γ)` when `γ` is replaced
  by `-γ`.
* **An irregular cusp** (`ModularForm.geometricOrderAtCusp_of_exponents_one_three`). The exponents
  `1` and `3` in `q_{2h}` add to `1 + 3 = 4`, the exponent of the product, and the geometric orders
  `1 / 2` and `3 / 2` add to `1 / 2 + 3 / 2 = 2`, the geometric order of the product.
* **`E₄` and `E₆`** (`mass_E₄_ρ`, `total_mass_E₄`, `mass_E₆_I`, `total_mass_E₆`). Their total
  masses are `4 / 12 = 1 / 3` and `6 / 12 = 1 / 2`, and their simple zeros at `ρ`, where `e_ρ = 3`,
  and at `i`, where `e_i = 2` (`TauCeti.ModularForm.orderOfVanishingAt_E₄_ρ`,
  `TauCeti.ModularForm.orderOfVanishingAt_E₆_I`), carry all of it.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §§3.2–3.3,
  and the author errata for pp. 74–75.
-/

public section

open UpperHalfPlane MulAction Function CongruenceSubgroup TauCeti.ModularForm

open scoped ModularForm MatrixGroups

namespace TauCeti.Examples.ProjectiveValence

/-! ### `Δ` at level one -/

/-- At level one there is a single coset of `±SL(2, ℤ)`, so a single cusp. -/
private theorem subsingleton_quotient_adjoinNegOne_top :
    Subsingleton (𝒮ℒ ⧸ (((⊤ : Subgroup SL(2, ℤ)).adjoinNegOne : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
  rw [Subgroup.adjoinNegOne_eq_self_iff.mpr (Subgroup.mem_top _), ← MonoidHom.range_eq_map,
    Subgroup.subgroupOf_self]
  exact QuotientGroup.subsingleton_quotient_top

/-- **`Δ` has geometric order `1` at the cusp**: the cusp has width `1`, so it is regular, and the
`q`-expansion of `Δ` has order `1` (`ModularForm.discriminant_qExpansion_order`). -/
theorem geometricOrderAtCusp_discriminant
    (c : CuspTranslationOrbit
      (((⊤ : Subgroup SL(2, ℤ)).adjoinNegOne : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :
    geometricOrderAtCusp (CuspForm.restrict (Subgroup.map_le_range _ _) CuspForm.discriminant)
      c = 1 := by
  have := subsingleton_quotient_adjoinNegOne_top
  obtain rfl : c = ⟦QuotientGroup.mk 1⟧ := by
    induction c using Quotient.inductionOn with | h q => exact congrArg _ (Subsingleton.elim _ _)
  have h1 : minimalPeriod (TSL • ·) (QuotientGroup.mk 1 : 𝒮ℒ ⧸
      (((⊤ : Subgroup SL(2, ℤ)).adjoinNegOne : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) = 1 :=
    minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)
  rw [geometricOrderAtCusp_mk_of_periodic _ _ ?hper, h1, OneMemClass.coe_one, inv_one,
    SlashAction.slash_one, CuspForm.coe_restrict, qExpansionOrderAtCusp_def, Nat.cast_one,
    CuspForm.coe_discriminant, ModularForm.discriminant_qExpansion_order, ENat.toNat_one,
    Nat.cast_one, Int.cast_one]
  case hper =>
    have h : (1 : ℝ) ∈ ((⊤ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [← MonoidHom.range_eq_map]
      exact one_mem_strictPeriods_SL
    rw [h1, OneMemClass.coe_one, inv_one, SlashAction.slash_one, Nat.cast_one]
    simpa only [Complex.ofReal_one] using SlashInvariantFormClass.periodic_comp_ofComplex
      (CuspForm.restrict (Subgroup.map_le_range _ ⊤) CuspForm.discriminant) h

/-- **`ord_∞ Δ = 1 = 12 / 12`**: the geometric order of `Δ` at the cusp is the mass
`12 · [SL(2, ℤ) : ±SL(2, ℤ)] / 12` of the projective valence formula, while halving the native
mass `12 · [SL(2, ℤ) : SL(2, ℤ)] / 12`, instead of dividing it by `δ = 1`, would give `1 / 2`. -/
theorem geometricOrderAtCusp_discriminant_eq_mass
    (c : CuspTranslationOrbit
      (((⊤ : Subgroup SL(2, ℤ)).adjoinNegOne : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :
    geometricOrderAtCusp (CuspForm.restrict (Subgroup.map_le_range _ _) CuspForm.discriminant) c =
        12 * (⊤ : Subgroup SL(2, ℤ)).projectiveIndex / 12 ∧
      geometricOrderAtCusp (CuspForm.restrict (Subgroup.map_le_range _ _) CuspForm.discriminant)
        c ≠ 12 * (⊤ : Subgroup SL(2, ℤ)).index / 12 / 2 := by
  rw [geometricOrderAtCusp_discriminant, Subgroup.projectiveIndex_top, Subgroup.index_top]
  norm_num

/-! ### `Γ(3)` -/

/-- **A representative of a coset of `±Γ(3)` matters in odd weight**: `γ` and `-γ` lie in different
cosets of `Γ(3)`, and in odd weight the slash factor changes from `f ∣[k] γ` to `-(f ∣[k] γ)` when
`γ` is replaced by `-γ`. -/
theorem _root_.Matrix.SpecialLinearGroup.mk_ne_mk_neg_and_slash_neg_of_odd (γ : SL(2, ℤ))
    (f : ℍ → ℂ) {k : ℤ} (hk : Odd k) :
    (QuotientGroup.mk γ : SL(2, ℤ) ⧸ Gamma 3) ≠ QuotientGroup.mk (-γ) ∧
      f ∣[k] (-γ) = -(f ∣[k] γ) := by
  have h3 : (-1 : SL(2, ℤ)) ∉ Gamma 3 := neg_one_mem_Gamma_iff.not.mpr (by decide)
  refine ⟨fun h ↦ h3 ?_, ?_⟩
  · simpa using QuotientGroup.eq.mp h
  · rw [SL_slash_neg, hk.neg_one_zpow, neg_one_smul]

/-! ### An irregular cusp -/

/-- **Geometric orders are halved exponents, and they add**: if, at the cusp of the coset of `x`,
of width `h`, the expansions of `f ∣[k₁] x⁻¹` and `g ∣[k₂] x⁻¹` in `q_{2h}` start with the exponents
`1` and `3`, as they can at an irregular cusp in odd weight, then `f` and `g` have geometric orders
`1 / 2` and `3 / 2` there, and `f g` has geometric order `1 / 2 + 3 / 2 = 2`, half the exponent
`1 + 3 = 4` with which its expansion in `q_{2h}` starts. -/
theorem _root_.ModularForm.geometricOrderAtCusp_of_exponents_one_three {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] {k₁ k₂ : ℤ} (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k₁)
    (g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k₂) (x : 𝒮ℒ)
    (hf : qExpansionOrderAtCusp (2 * (minimalPeriod (TSL • ·)
        (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℝ))
      ((⇑f : ℍ → ℂ) ∣[k₁] (x : GL (Fin 2) ℝ)⁻¹) = 1)
    (hg : qExpansionOrderAtCusp (2 * (minimalPeriod (TSL • ·)
        (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℝ))
      ((⇑g : ℍ → ℂ) ∣[k₂] (x : GL (Fin 2) ℝ)⁻¹) = 3) :
    geometricOrderAtCusp f ⟦QuotientGroup.mk x⟧ = 1 / 2 ∧
      geometricOrderAtCusp g ⟦QuotientGroup.mk x⟧ = 3 / 2 ∧
      geometricOrderAtCusp (f.mul g) ⟦QuotientGroup.mk x⟧ = 2 ∧
      qExpansionOrderAtCusp (2 * (minimalPeriod (TSL • ·)
          (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℝ))
        ((⇑(f.mul g) : ℍ → ℂ) ∣[k₁ + k₂] (x : GL (Fin 2) ℝ)⁻¹) = 4 := by
  have hf' : geometricOrderAtCusp f ⟦QuotientGroup.mk x⟧ = 1 / 2 := by
    rw [geometricOrderAtCusp_mk, orderAtCusp_def, hf]
    norm_num
  have hg' : geometricOrderAtCusp g ⟦QuotientGroup.mk x⟧ = 3 / 2 := by
    rw [geometricOrderAtCusp_mk, orderAtCusp_def, hg]
    norm_num
  have hf₀ : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hg₀ : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hfg : geometricOrderAtCusp (f.mul g) ⟦QuotientGroup.mk x⟧ = 2 := by
    rw [ModularForm.geometricOrderAtCusp_mul f g hf₀ hg₀, hf', hg']
    norm_num
  refine ⟨hf', hg', hfg, ?_⟩
  rw [geometricOrderAtCusp_mk, orderAtCusp_def, div_eq_iff two_ne_zero] at hfg
  exact_mod_cast hfg.trans (by norm_num : (2 : ℚ) * 2 = 4)

/-! ### `E₄` and `E₆` -/

/-- **The mass of `E₄` at `ρ` is `1 / 3`**: `E₄` has a simple zero at `ρ`, where `e_ρ = 3`
(`TauCeti.ModularForm.orderOfVanishingAt_E₄_ρ`). -/
theorem mass_E₄_ρ :
    (orderOfVanishingOnSubgroupOrbit (Γ := ⊤)
        (ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₄) (Quotient.mk'' ρ) : ℚ) /
      ModularGroup.ellipticOrderOnSubgroupOrbit (Γ := ⊤) (Quotient.mk'' ρ) = 1 / 3 := by
  rw [orderOfVanishingOnSubgroupOrbit_mk, ModularGroup.ellipticOrderOnSubgroupOrbit_top_mk,
    ModularGroup.ellipticOrder_ρ, ModularForm.coe_restrict, orderOfVanishingAt_E₄_ρ]
  norm_num

/-- **The mass of `E₆` at `i` is `1 / 2`**: `E₆` has a simple zero at `i`, where `e_i = 2`
(`TauCeti.ModularForm.orderOfVanishingAt_E₆_I`). -/
theorem mass_E₆_I :
    (orderOfVanishingOnSubgroupOrbit (Γ := ⊤)
        (ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₆)
        (Quotient.mk'' UpperHalfPlane.I) : ℚ) /
      ModularGroup.ellipticOrderOnSubgroupOrbit (Γ := ⊤) (Quotient.mk'' UpperHalfPlane.I) =
        1 / 2 := by
  rw [orderOfVanishingOnSubgroupOrbit_mk, ModularGroup.ellipticOrderOnSubgroupOrbit_top_mk,
    ModularGroup.ellipticOrder_I, ModularForm.coe_restrict, orderOfVanishingAt_E₆_I]
  norm_num

/-- **`E₄` has total mass `4 / 12 = 1 / 3`** in the projective valence formula, the mass of its
simple zero at `ρ` (`mass_E₄_ρ`). -/
theorem total_mass_E₄ :
    (∑ᶠ o : orbitRel.Quotient ((⊤ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ℍ,
          (orderOfVanishingOnSubgroupOrbit
              (ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₄) o : ℚ) /
            ModularGroup.ellipticOrderOnSubgroupOrbit o) +
        ∑ c : CuspTranslationOrbit
            (((⊤ : Subgroup SL(2, ℤ)).adjoinNegOne : Subgroup SL(2, ℤ)) :
              Subgroup (GL (Fin 2) ℝ)),
          geometricOrderAtCusp (ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₄)
            c =
      1 / 3 := by
  have hne : (⇑(ModularForm.restrict (Subgroup.map_le_range _ ⊤) ModularForm.E₄) : ℍ → ℂ) ≠ 0 := by
    rw [ModularForm.coe_restrict]
    exact FunLike.coe_zero_iff.not.mpr (EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩)
  rw [valence_formula_projective _ hne, Subgroup.projectiveIndex_top]
  norm_num

/-- **`E₆` has total mass `6 / 12 = 1 / 2`** in the projective valence formula, the mass of its
simple zero at `i` (`mass_E₆_I`). -/
theorem total_mass_E₆ :
    (∑ᶠ o : orbitRel.Quotient ((⊤ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ℍ,
          (orderOfVanishingOnSubgroupOrbit
              (ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₆) o : ℚ) /
            ModularGroup.ellipticOrderOnSubgroupOrbit o) +
        ∑ c : CuspTranslationOrbit
            (((⊤ : Subgroup SL(2, ℤ)).adjoinNegOne : Subgroup SL(2, ℤ)) :
              Subgroup (GL (Fin 2) ℝ)),
          geometricOrderAtCusp (ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₆)
            c =
      1 / 2 := by
  have hne : (⇑(ModularForm.restrict (Subgroup.map_le_range _ ⊤) ModularForm.E₆) : ℍ → ℂ) ≠ 0 := by
    rw [ModularForm.coe_restrict]
    exact FunLike.coe_zero_iff.not.mpr (EisensteinSeries.E_ne_zero _ ⟨3, rfl⟩)
  rw [valence_formula_projective _ hne, Subgroup.projectiveIndex_top]
  norm_num

end TauCeti.Examples.ProjectiveValence
