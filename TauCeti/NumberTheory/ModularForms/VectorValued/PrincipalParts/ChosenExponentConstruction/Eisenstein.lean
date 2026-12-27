/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Multiplier.Inputs
public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.WeightTwelve

/-!
# Concrete scalar Eisenstein termination inputs

A level-one modular form with nonzero constant coefficient supplies initial surjectivity on the
actual weak-form carrier. Below weight twelve, division of cusp forms by the discriminant gives
injectivity at exponent zero; integral gauge shifts give high-decay injectivity independently.
The normalized Eisenstein series therefore supply concrete inputs in weights four, six, eight,
and ten. Diamond–Shurman (2005), Theorems 3.5.1–3.5.2, printed pp. 88–89, gives the corresponding
zero cusp dimensions and the graded-ring description. We reuse the native analytic forms.
-/

noncomputable section
public section

open Function UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups

namespace TauCeti.ModularForm.VectorValued

/-- A level-one modular form with nonzero constant term realizes all initial scalar parts. -/
theorem scalar_principalMap_zero_surjective_of_modularForm {k : ℤ}
    (f : _root_.ModularForm 𝒮ℒ k) (hconst : (qExpansion 1 f).coeff 0 ≠ 0) :
    Surjective ((actualPrincipalFamily k (1 : Representation 1)).principalMap (scalarExponent 0)) := by
  let S := actualPrincipalFamily k (1 : Representation 1)
  let G : S.weakSpace := ⟨fun τ _ ↦ f τ, (S.exact_weakSpace _).mpr
    (isVectorWeakForm_of_scalar_weak f.isWeakForm_top)⟩
  have hgauge : gaugeComponent (scalarExponent 0).value G.val 0 = f := by
    funext τ
    simp [G, scalarExponent, gaugeComponent_apply]
  have han := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
  have hseries := UpperHalfPlane.laurentQExpansion_of_analyticAt han
  apply principalMap_surjective_of_scalar_multiplier (scalarExponent 0) G
  · rw [hgauge]
    intro hz
    have hc := congrArg (fun g : LaurentSeries ℂ ↦ g.coeff 0) hseries
    rw [hz, PowerSeries.coeff_coe] at hc
    exact hconst (by simpa using hc.symm)
  · rw [hgauge, UpperHalfPlane.orderTop_laurentQExpansion han.meromorphicAt]
    exact han.meromorphicOrderAt_nonneg

/-- A compatible nonnegative scalar gauge has no nonpositive coefficients in its kernel. -/
theorem scalar_kernel_nonpositive_coeff_of_re_nonneg {k : ℤ}
    (μ : Exponent (1 : Representation 1)) (hμ : ∀ j, 0 ≤ (μ.value j).re)
    (F : (actualPrincipalFamily k (1 : Representation 1)).Kernel μ) :
    ∀ n ≤ (0 : ℤ), gaugeCoeff (scalarExponent 0).value F.val.val 0 n = 0 := by
  let S := actualPrincipalFamily k (1 : Representation 1)
  let g := ActualPrincipalFamily.integerGauge (scalarExponent 0) μ
  have hvalues : μ.value = (scalarExponent 0).value + fun j ↦ (g.shift j : ℂ) :=
    funext g.value_eq
  have hshift : 0 ≤ g.shift 0 := by
    have h := hμ 0
    rw [g.value_eq 0] at h
    have hr : (0 : ℝ) ≤ (g.shift 0 : ℝ) := by simpa [scalarExponent] using h
    exact_mod_cast hr
  intro n hn
  let m := (g.shift 0 - n).toNat
  have hm : -(m : ℤ) + g.shift 0 = n := by dsimp [m]; omega
  have h := DFunLike.congr_fun (congrFun F.property 0) m
  rw [S.principalMap_apply, S.coeff_eq_native, hvalues] at h
  rw [gaugeCoeff_add_intCast
    (((S.exact_weakSpace _).mp F.val.property).meromorphicAt_cuspFunction_gaugeComponent
      (scalarExponent 0).translation_eq 0) g.shift, hm] at h
  exact h

/-- Injectivity at zero propagates to every compatible scalar exponent with nonnegative real part. -/
theorem scalar_principalMap_high_injective_of_zero_injective {k : ℤ}
    (hzero : Injective
      ((actualPrincipalFamily k (1 : Representation 1)).principalMap (scalarExponent 0)))
    (μ : Exponent (1 : Representation 1)) (hμ : ∀ j, 0 ≤ (μ.value j).re) :
    Injective ((actualPrincipalFamily k (1 : Representation 1)).principalMap μ) := by
  let S := actualPrincipalFamily k (1 : Representation 1)
  intro F G hFG
  change S.principalMap μ F = S.principalMap μ G at hFG
  let K : S.Kernel μ := ⟨F - G, by
    change S.principalMap μ (F - G) = 0
    rw [map_sub, hFG, sub_self]⟩
  have hc := scalar_kernel_nonpositive_coeff_of_re_nonneg μ hμ K
  have hK : S.principalMap (scalarExponent 0) K.val = 0 := by
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    apply Finsupp.ext
    intro m
    rw [S.principalMap_apply, S.coeff_eq_native]
    exact hc (-(m : ℤ)) (by omega)
  apply sub_eq_zero.mp
  exact hzero (by simpa only [map_zero] using hK)

/-- A concrete normalized Eisenstein series supplies the scalar initial-surjectivity witness. -/
theorem scalar_principalMap_zero_surjective_of_even_weight {n : ℕ} (hn : 3 ≤ n) (he : Even n) :
    Surjective ((actualPrincipalFamily (n : ℤ) (1 : Representation 1)).principalMap
      (scalarExponent 0)) := by
  apply scalar_principalMap_zero_surjective_of_modularForm (_root_.ModularForm.E hn)
  have hc : (qExpansion 1 (_root_.ModularForm.E hn)).coeff 0 = 1 := by
    simpa using congrArg (fun g : PowerSeries ℂ ↦ g.coeff 0)
      (TauCeti.ModularForm.map_eisensteinQExpansionRat_eq_qExpansion_E hn he).symm
  rw [hc]
  exact one_ne_zero

/-- Independent concrete analytic inputs in each even weight from four through ten. -/
def scalarEisensteinConditionalInputs {n : ℕ} (hn : 3 ≤ n) (he : Even n) (hlt : (n : ℤ) < 12) :
    (actualPrincipalFamily (n : ℤ) (1 : Representation 1)).ConditionalInputs (scalarExponent 0) where
  initial_surjective := scalar_principalMap_zero_surjective_of_even_weight hn he
  highDecayBound := 0
  high_decay_injective := scalar_principalMap_high_injective_of_zero_injective
    (scalar_principalMap_zero_injective_of_weight_lt_twelve hlt)

end TauCeti.ModularForm.VectorValued
