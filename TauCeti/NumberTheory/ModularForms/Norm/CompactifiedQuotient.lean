/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.TranslationOrbit.Projective
public import TauCeti.NumberTheory.ModularForms.Norm.Projective
public import TauCeti.NumberTheory.ModularForms.Order.CompactifiedQuotient

/-!
# The projective valence formula on the compactified quotient

For finite-index `Γ ≤ SL(2, ℤ)`, compares the interior and cusp divisor sums against their
projective counterparts and transports `valence_formula_projective` to
`valence_formula_effectiveOrbit_add_cuspOrbit`, `valence_formula_compactifiedQuotient`, and
single-orbit/cusp vanishing bounds.

## References

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §§3.2–3.3
  (with the authors' errata to pp. 74–75 on irregular cusps in odd weight).
-/

public noncomputable section

open Filter Function Matrix Matrix.SpecialLinearGroup MulAction UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti.ModularForm

section CuspOrderComparison

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
variable {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- At a regular cusp, the translation orbit of `γ⁻¹` has the same order as the cusp orbit. -/
theorem intCast_orderAtCuspTranslationOrbit_mk_inv_eq_orderAtCuspOrbit_of_isRegularCusp
    (f : F) {γ : SL(2, ℤ)} (hreg : Γ.IsRegularCusp (Γ.cuspOrbitOfSL2Z γ)) :
    (orderAtCuspTranslationOrbit f
      (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
        CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) : ℚ) =
      orderAtCuspOrbit f (Γ.cuspOrbitOfSL2Z γ) := by
  rw [orderAtCuspTranslationOrbit_mk_inv_eq_qExpansionOrderAtCusp,
    Subgroup.strictWidthInfty_of_isRegularAtInfty _ ((Γ.isRegularCusp_cuspOrbitOfSL2Z γ).mp hreg),
    orderAtCuspOrbit_cuspOrbitOfSL2Z_eq_qExpansionOrderAtCusp_of_isRegularCusp f hreg]

/-- At an irregular cusp, the translation orbit of `γ⁻¹` has twice the projective cusp order. -/
theorem intCast_orderAtCuspTranslationOrbit_mk_inv_eq_two_mul_orderAtCuspOrbit_of_not_isRegularCusp
    (f : F) {γ : SL(2, ℤ)} (hirr : ¬Γ.IsRegularCusp (Γ.cuspOrbitOfSL2Z γ)) :
    (orderAtCuspTranslationOrbit f
      (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
        CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) : ℚ) =
      2 * orderAtCuspOrbit f (Γ.cuspOrbitOfSL2Z γ) := by
  rw [orderAtCuspTranslationOrbit_mk_inv_eq_qExpansionOrderAtCusp,
    Subgroup.strictWidthInfty_of_not_isRegularAtInfty _
      (mt (Γ.isRegularCusp_cuspOrbitOfSL2Z γ).mpr hirr),
    orderAtCuspOrbit_cuspOrbitOfSL2Z, TauCeti.orderAtCusp_def]
  ring

/-- **Global cusp-sum comparison**: translation-orbit sum is `[±Γ : Γ]` times cusp-orbit sum. -/
theorem sum_orderAtCuspTranslationOrbit_eq_relIndex_adjoinNegOne_mul (f : F) :
    (∑ c : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)),
        (orderAtCuspTranslationOrbit f c : ℚ)) =
      (Γ.relIndex Γ.adjoinNegOne : ℚ) *
        ∑ᶠ C : (Γ.map sl2zToPSL2R).CuspOrbit, orderAtCuspOrbit f C := by
  classical
  let _ : Fintype (Γ.map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  rw [sum_orderAtCuspTranslationOrbit_eq_relIndex_mul_sum_geometricOrderAtCusp,
    ← finsum_comp_equiv Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit,
    finsum_eq_sum_of_fintype]
  simp

/-- **The projective valence formula on effective and cusp orbits**: for nonzero modular `f` of
weight `k` on finite-index `Γ`,
`∑ᶠ P, ord_P f / e_P + ∑ᶠ C, ord_C f = k · [SL(2, ℤ) : ±Γ] / 12`. -/
theorem valence_formula_effectiveOrbit_add_cuspOrbit (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ P : orbitRel.Quotient (Γ.map sl2zToPSL2R) ℍ,
          weightedOrderOfVanishingOnEffectiveOrbit f P) +
        (∑ᶠ C : (Γ.map sl2zToPSL2R).CuspOrbit, orderAtCuspOrbit f C) =
      (k : ℚ) * Γ.projectiveIndex / 12 := by
  classical
  let _ : Fintype (Γ.map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  rw [← finsum_comp_equiv Γ.subgroupOrbitEquivEffectiveOrbit,
    ← finsum_comp_equiv Γ.cuspTranslationOrbitAdjoinNegOneEquivCuspOrbit]
  conv_lhs => arg 2; rw [finsum_eq_sum_of_fintype]
  simpa [weightedOrderOfVanishingOnEffectiveOrbit_def] using valence_formula_projective f hf

end CuspOrderComparison

section Modular

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
  [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] [Γ.FiniteIndex]

/-- **Unified projective valence formula on the compactified quotient** for a nonzero modular form
`f` on finite-index `Γ`: `∑_{x ∈ X(Γ)} ord_x(f) / e_x = k · [SL(2, ℤ) : ±Γ] / 12`, with `e_x = 1` at
cusps. -/
theorem valence_formula_compactifiedQuotient (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ x : (Γ.map sl2zToPSL2R).CompactifiedQuotient, weightedOrderOnCompactifiedQuotient f x) =
      (k : ℚ) * Γ.projectiveIndex / 12 := by
  rw [finsum_weightedOrderOnCompactifiedQuotient_eq_add,
    valence_formula_effectiveOrbit_add_cuspOrbit f hf]

/-! ### Unified, single-orbit, and single-cusp vanishing bounds -/

/-- For a nonzero modular form `f` on finite-index `Γ`, at every point `x` of the compactified
quotient, `ord_x f / e_x ≤ k · [SL(2, ℤ) : ±Γ] / 12`. -/
theorem weightedOrderOnCompactifiedQuotient_le_weight_mul_projectiveIndex_div_twelve
    (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    weightedOrderOnCompactifiedQuotient f x ≤ (k : ℚ) * Γ.projectiveIndex / 12 :=
  (single_le_finsum x (hasFiniteSupport_weightedOrderOnCompactifiedQuotient f)
    (weightedOrderOnCompactifiedQuotient_nonneg f)).trans_eq
    (valence_formula_compactifiedQuotient f hf)

/-- **Unified projective vanishing bound** for a nonzero modular form `f` on finite-index `Γ`:
`12 · ord_x f ≤ k · [SL(2, ℤ) : ±Γ] · e_x`. -/
theorem
  twelve_mul_orderOnCompactifiedQuotient_le_weight_mul_projectiveIndex_mul_effectiveStabilizerOrder
    (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    12 * orderOnCompactifiedQuotient f x ≤
      (k : ℚ) * Γ.projectiveIndex * x.effectiveStabilizerOrder := by
  have h := weightedOrderOnCompactifiedQuotient_le_weight_mul_projectiveIndex_div_twelve f hf x
  rw [weightedOrderOnCompactifiedQuotient_def] at h
  linarith [(div_le_iff₀ (by exact_mod_cast x.effectiveStabilizerOrder_pos)).mp h]

/-- **Projective interior vanishing bound** for a nonzero modular form `f` on finite-index `Γ`:
`12 · ord_P f ≤ k · [SL(2, ℤ) : ±Γ] · e_P`. -/
theorem
    twelve_mul_orderOfVanishingOnEffectiveOrbit_le_weight_mul_projectiveIndex_mul_cardStabilizer
    (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) (P : orbitRel.Quotient (Γ.map sl2zToPSL2R) ℍ) :
    12 * orderOfVanishingOnEffectiveOrbit f P ≤
      k * Γ.projectiveIndex * cardStabilizerOnOrbit P := by
  exact_mod_cast (by
    simpa using (
  twelve_mul_orderOnCompactifiedQuotient_le_weight_mul_projectiveIndex_mul_effectiveStabilizerOrder
        f hf (.ofQuotient P)) :
    (12 * orderOfVanishingOnEffectiveOrbit f P : ℚ) ≤
      (k : ℚ) * Γ.projectiveIndex * cardStabilizerOnOrbit P)

/-- `k · [SL(2, ℤ) : ±Γ] · e_P < 12` forces vanishing order zero at the effective orbit `P`. -/
theorem
orderOfVanishingOnEffectiveOrbit_eq_zero_of_weight_mul_projectiveIndex_mul_cardStabilizer_lt_twelve
    (f : F) {P : orbitRel.Quotient (Γ.map sl2zToPSL2R) ℍ}
    (hk : k * Γ.projectiveIndex * cardStabilizerOnOrbit P < 12) :
    orderOfVanishingOnEffectiveOrbit f P = 0 := by
  rcases eq_or_ne (⇑f : ℍ → ℂ) 0 with hf | hf
  · induction P using Quotient.inductionOn' with | h z => simp [hf]
  · have :=
      twelve_mul_orderOfVanishingOnEffectiveOrbit_le_weight_mul_projectiveIndex_mul_cardStabilizer
        f hf P
    have := orderOfVanishingOnEffectiveOrbit_nonneg f P; omega

/-- **Projective cusp vanishing bound** for a nonzero modular form `f` on finite-index `Γ`:
`12 · ord_C f ≤ k · [SL(2, ℤ) : ±Γ]`. -/
theorem twelve_mul_orderAtCuspOrbit_le_weight_mul_projectiveIndex
    (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    12 * orderAtCuspOrbit f C ≤ (k : ℚ) * Γ.projectiveIndex := by
  simpa using (
  twelve_mul_orderOnCompactifiedQuotient_le_weight_mul_projectiveIndex_mul_effectiveStabilizerOrder
      f hf (.ofCusp C))

/-- Since `orderAtCuspOrbit` lies in `(1/2)ℕ`, `k · [SL(2, ℤ) : ±Γ] < 6` forces cusp order `0`. -/
theorem orderAtCuspOrbit_eq_zero_of_weight_mul_projectiveIndex_lt_six (f : F)
    {C : (Γ.map sl2zToPSL2R).CuspOrbit} (hk : k * Γ.projectiveIndex < 6) :
    orderAtCuspOrbit f C = 0 := by
  rcases eq_or_ne (⇑f : ℍ → ℂ) 0 with hf | hf
  · obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    simp [hf, SlashAction.zero_slash, TauCeti.orderAtCusp_def]
  · obtain ⟨m, hm⟩ := exists_orderAtCuspOrbit_eq_natCast_div_two f C
    have hbound := hm ▸ twelve_mul_orderAtCuspOrbit_le_weight_mul_projectiveIndex f hf C
    have : (6 : ℤ) * m ≤ k * Γ.projectiveIndex := by
      exact_mod_cast (by linarith : (6 : ℚ) * m ≤ (k : ℚ) * Γ.projectiveIndex)
    have hm0 : m = 0 := by omega
    simp [hm, hm0]

private lemma orderAtCuspOrbit_eq_zero_of_exists_natCast (f : F)
    {C : (Γ.map sl2zToPSL2R).CuspOrbit} (hm : ∃ m : ℕ, orderAtCuspOrbit f C = m)
    (hk : k * Γ.projectiveIndex < 12) : orderAtCuspOrbit f C = 0 := by
  rcases eq_or_ne (⇑f : ℍ → ℂ) 0 with hf | hf
  · obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    simp [hf, SlashAction.zero_slash, TauCeti.orderAtCusp_def]
  · obtain ⟨m, hm⟩ := hm
    have : (12 : ℤ) * m ≤ k * Γ.projectiveIndex := by
      exact_mod_cast hm ▸ twelve_mul_orderAtCuspOrbit_le_weight_mul_projectiveIndex f hf C
    have hm0 : m = 0 := by omega
    simp [hm, hm0]

/-- At a regular cusp orbit `C`, `k · [SL(2, ℤ) : ±Γ] < 12` forces `orderAtCuspOrbit f C = 0`. -/
theorem orderAtCuspOrbit_eq_zero_of_isRegularCusp_of_weight_mul_projectiveIndex_lt_twelve (f : F)
    {C : (Γ.map sl2zToPSL2R).CuspOrbit} (hreg : Γ.IsRegularCusp C)
    (hk : k * Γ.projectiveIndex < 12) : orderAtCuspOrbit f C = 0 :=
  orderAtCuspOrbit_eq_zero_of_exists_natCast f
    (exists_orderAtCuspOrbit_eq_natCast_of_isRegularCusp f hreg) hk

/-- In even weight, `k · [SL(2, ℤ) : ±Γ] < 12` forces `orderAtCuspOrbit f C = 0` at every cusp. -/
theorem orderAtCuspOrbit_eq_zero_of_even_of_weight_mul_projectiveIndex_lt_twelve (f : F)
    (heven : Even k) {C : (Γ.map sl2zToPSL2R).CuspOrbit} (hk : k * Γ.projectiveIndex < 12) :
    orderAtCuspOrbit f C = 0 :=
  orderAtCuspOrbit_eq_zero_of_exists_natCast f
    (exists_orderAtCuspOrbit_eq_natCast_of_even f heven C) hk

end Modular

end TauCeti.ModularForm

end
