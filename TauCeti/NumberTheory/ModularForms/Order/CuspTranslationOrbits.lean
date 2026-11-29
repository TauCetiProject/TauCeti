/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.TranslationOrbit.Basic
public import TauCeti.NumberTheory.ModularForms.GaloisProd
public import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups
import TauCeti.NumberTheory.ModularForms.Norm.Trace
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO

/-!
# Vanishing orders at cusp translation orbits

For `𝒢 ≤ GL(2, ℝ)` of finite relative index in `𝒮ℒ`, this file defines
`TauCeti.ModularForm.orderAtCuspTranslationOrbit`, the vanishing order of a form at a cusp
translation orbit `c : CuspTranslationOrbit 𝒢` read in that orbit's width, and records its
representative invariance, nonnegativity, evaluation at `∞` and at integral representatives
`γ⁻¹`, and sign invariance under `-γ⁻¹ ↦ γ⁻¹`.

Separating this from `Norm/Cusps.lean` lets consumers inspect cusp translation-orbit orders without
importing the norm distribution or the valence formula.

## Main definitions

* `TauCeti.ModularForm.orderAtCuspTranslationOrbit`: the vanishing order of a form at a cusp
  translation orbit, read in that orbit's width.

## Main results

* `TauCeti.ModularForm.orderAtCuspTranslationOrbit_def`: unfolding across module boundaries.
* `TauCeti.ModularForm.orderAtCuspTranslationOrbit_nonneg`: nonnegativity at any orbit.
* `TauCeti.ModularForm.orderAtCuspTranslationOrbit_mk`: evaluation at any representative coset.
* `TauCeti.ModularForm.orderAtCuspTranslationOrbit_mk_one`: evaluation at the base coset `1`.
* `TauCeti.ModularForm.orderAtCuspTranslationOrbit_mk_inv_eq_qExpansionOrderAtCusp` and
  `TauCeti.ModularForm.orderAtCuspTranslationOrbit_mk_neg_inv`: evaluation at an integral
  representative `γ⁻¹` and sign invariance.
-/

public noncomputable section

open UpperHalfPlane Complex Function SlashInvariantForm MulAction Filter

open scoped ModularForm Topology Filter Manifold MatrixGroups Pointwise

namespace TauCeti

namespace ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

section Representative

section SlashInvariant

variable [SlashInvariantFormClass F 𝒢 k]

/-- **The Galois product over a full period does not see the choice of representative.**
Translating the coset by a power of `T` translates the product's argument by an integer,
and the Galois product is `1`-periodic. -/
lemma galoisProd_quotientFunc_TSL_zpow_smul (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) (j : ℤ) :
    galoisProd (minimalPeriod (TSL • ·) q) (quotientFunc f (TSL ^ j • q)) =
      galoisProd (minimalPeriod (TSL • ·) q) (quotientFunc f q) := by
  funext τ
  have him : 0 < ((τ : ℂ) - (j : ℤ) * 1).im := by
    rw [mul_one, Complex.sub_im, Complex.intCast_im, sub_zero]; exact τ.im_pos
  have hτ : ((-j : ℝ) +ᵥ τ : ℍ) = ofComplex ((τ : ℂ) - (j : ℤ) * 1) := by
    refine UpperHalfPlane.ext ?_
    rw [coe_vadd, ofComplex_apply_of_im_pos him]
    push_cast
    ring
  have hshift : galoisProd (minimalPeriod (TSL • ·) q) (quotientFunc f (TSL ^ j • q)) τ =
      galoisProd (minimalPeriod (TSL • ·) q) (quotientFunc f q) ((-j : ℝ) +ᵥ τ) := by
    simp only [galoisProd_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [quotientFunc_TSL_zpow_smul]
    congr 1
    have harg : ((((-j : ℝ) +ᵥ τ : ℍ) : ℂ) - (i : ℕ)) = ((τ : ℂ) - (i : ℕ)) + ((-j : ℝ) : ℂ) := by
      rw [coe_vadd]; ring
    have hi : 0 < ((τ : ℂ) - (i : ℕ)).im := by
      rw [Complex.sub_im, Complex.natCast_im, sub_zero]; exact τ.im_pos
    have hi' : 0 < (((τ : ℂ) - (i : ℕ)) + ((-j : ℝ) : ℂ)).im := by
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hi
    refine UpperHalfPlane.ext ?_
    rw [harg, coe_vadd, ofComplex_apply_of_im_pos hi, ofComplex_apply_of_im_pos hi']
    ring
  have hP := (galoisProd_periodic_one (periodic_quotientFunc f q)).sub_int_mul_eq (x := (τ : ℂ)) j
  simp only [Function.comp_apply] at hP
  rw [hshift, hτ, hP, ofComplex_apply]

end SlashInvariant

variable [𝒢.IsFiniteRelIndex 𝒮ℒ] [ModularFormClass F 𝒢 k]

/-- **The order at a coset does not see the choice of representative** inside its `T`-orbit. -/
lemma qExpansionOrderAtCusp_quotientFunc_TSL_zpow_smul (f : F)
    (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) (j : ℤ) :
    qExpansionOrderAtCusp ((minimalPeriod (TSL • ·) q : ℕ) : ℝ)
        (quotientFunc f (TSL ^ j • q)) =
      qExpansionOrderAtCusp ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) (quotientFunc f q) := by
  have hw : 0 < minimalPeriod (TSL • ·) q := Nat.pos_of_neZero _
  have hper : Periodic (quotientFunc f (TSL ^ j • q) ∘ ofComplex)
      ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) :=
    MulAction.minimalPeriod_zpow_smul TSL j q ▸ periodic_quotientFunc f (TSL ^ j • q)
  rw [qExpansionOrderAtCusp_def, qExpansionOrderAtCusp_def,
    ← qExpansion_one_galoisProd_order_eq hw hper
      (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)
      (SlashInvariantForm.mdifferentiable_quotientFunc f _),
    ← qExpansion_one_galoisProd_order_eq hw (periodic_quotientFunc f q)
      (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)
      (SlashInvariantForm.mdifferentiable_quotientFunc f _),
    galoisProd_quotientFunc_TSL_zpow_smul]

end Representative

section Order

/-- The **vanishing order of `f` at a cusp translation orbit**: the order of the width-`m`
`q`-expansion of the coset factor `f ∣[k] x⁻¹`, where `m` is the width of the orbit and `x` a
representative. It does not depend on the representative — `orderAtCuspTranslationOrbit_mk`. -/
noncomputable def orderAtCuspTranslationOrbit [SlashInvariantFormClass F 𝒢 k] (f : F)
    (c : CuspTranslationOrbit 𝒢) : ℤ :=
  qExpansionOrderAtCusp (cuspTranslationOrbitWidth c : ℝ) (quotientFunc f c.out)

/-- Unfolding `orderAtCuspTranslationOrbit` across module boundaries. -/
lemma orderAtCuspTranslationOrbit_def [SlashInvariantFormClass F 𝒢 k] (f : F)
    (c : CuspTranslationOrbit 𝒢) :
    orderAtCuspTranslationOrbit f c =
      qExpansionOrderAtCusp (cuspTranslationOrbitWidth c : ℝ) (quotientFunc f c.out) :=
  (rfl)

/-- The order at a cusp translation orbit is nonnegative: a modular form is holomorphic at every
cusp. -/
lemma orderAtCuspTranslationOrbit_nonneg [SlashInvariantFormClass F 𝒢 k] (f : F)
    (c : CuspTranslationOrbit 𝒢) : 0 ≤ orderAtCuspTranslationOrbit f c :=
  qExpansionOrderAtCusp_nonneg _ _

variable [𝒢.IsFiniteRelIndex 𝒮ℒ] [ModularFormClass F 𝒢 k]

/-- **The order at a cusp translation orbit may be read at any representative coset**, in that
coset's own period; the `Quotient.out` in the definition is therefore only a choice of spelling. -/
@[simp] lemma orderAtCuspTranslationOrbit_mk (f : F) (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    orderAtCuspTranslationOrbit f (⟦q⟧ : CuspTranslationOrbit 𝒢) =
      qExpansionOrderAtCusp ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) (quotientFunc f q) := by
  obtain ⟨j, hj⟩ := MulAction.exists_zpow_smul_eq_out TSL q
  rw [orderAtCuspTranslationOrbit_def, cuspTranslationOrbitWidth_mk, ← hj,
    qExpansionOrderAtCusp_quotientFunc_TSL_zpow_smul]

/-- **At the cusp `∞` the order is the one the `∞`-decomposition reads**: the order of `f`
itself at the integer cusp width. -/
@[simp 1100] lemma orderAtCuspTranslationOrbit_mk_one (f : F) :
    orderAtCuspTranslationOrbit f
        (⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit 𝒢) =
      qExpansionOrderAtCusp ((Subgroup.integerCuspWidth 𝒢 : ℕ) : ℝ) (⇑f) := by
  rw [orderAtCuspTranslationOrbit_mk, minimalPeriod_TSL_mk_one,
    _root_.SlashInvariantForm.quotientFunc_mk, Subgroup.coe_one, inv_one, SlashAction.slash_one]

section IntegralRep

open _root_.Matrix.SpecialLinearGroup

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
  [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- The vanishing order at the cusp translation orbit of `γ⁻¹` is the `q`-expansion order of
`f ∣[k] γ` at `strictWidthInfty` of `γ⁻¹ Γ γ`. -/
theorem orderAtCuspTranslationOrbit_mk_inv_eq_qExpansionOrderAtCusp (f : F) (γ : SL(2, ℤ)) :
    orderAtCuspTranslationOrbit f
        (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
          CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) =
      qExpansionOrderAtCusp
        (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).strictWidthInfty
        (⇑f ∣[k] mapGL ℝ γ) := by
  rw [orderAtCuspTranslationOrbit_mk, ← cuspTranslationOrbitWidth_mk,
    natCast_cuspTranslationOrbitWidth_mk_inv_eq_strictWidthInfty,
    _root_.SlashInvariantForm.quotientFunc_mk, MonoidHom.coe_rangeRestrict,
    map_inv (mapGL ℝ) γ, inv_inv]

/-- The cusp translation orbits of `-γ⁻¹` and `γ⁻¹` carry the same vanishing order (the slashes
differ by the nonzero scalar `(-1) ^ k`). -/
theorem orderAtCuspTranslationOrbit_mk_neg_inv (f : F) (γ : SL(2, ℤ)) :
    orderAtCuspTranslationOrbit f
        (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict (-γ⁻¹))⟧ :
          CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) =
      orderAtCuspTranslationOrbit f ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ := by
  set Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))
  let fγ : ModularForm Γγ k := _root_.ModularForm.translate f (mapGL ℝ γ)
  have hΓ : ConjAct.toConjAct (mapGL ℝ (-γ))⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ)) = Γγ := by
    rw [mapGL_neg, inv_neg, Subgroup.toConjAct_neg_smul]
  rw [← inv_neg, orderAtCuspTranslationOrbit_mk_inv_eq_qExpansionOrderAtCusp,
    orderAtCuspTranslationOrbit_mk_inv_eq_qExpansionOrderAtCusp, hΓ,
    ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL (-γ), ← _root_.ModularForm.SL_slash, SL_slash_neg,
    _root_.ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL γ,
    ← _root_.ModularForm.coe_translate f (mapGL ℝ γ)]
  exact TauCeti.qExpansionOrderAtCusp_smul (zpow_ne_zero k (by norm_num))
    (ModularFormClass.analyticAt_cuspFunction_zero fγ Γγ.strictWidthInfty_pos
      Γγ.strictWidthInfty_mem_strictPeriods)

end IntegralRep

end Order

end ModularForm

end TauCeti

end
