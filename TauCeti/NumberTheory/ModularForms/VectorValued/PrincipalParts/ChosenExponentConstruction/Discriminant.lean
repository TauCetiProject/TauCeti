/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Multiplier.Inputs
public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.WeightTwelve

/-!
# The full weight-twelve scalar principal quotient

The native discriminant realizes initial principal parts. Its line is exactly the kernel at
exponent zero, and the full weak-form quotient is the principal-part space. The linear coefficient
at degree one detects that kernel, giving high-decay injectivity and concrete termination inputs.
Diamond–Shurman, *A First Course in Modular Forms* (2005), Theorem 3.5.2, printed p. 88,
identifies the cusp ideal as `Δ M` and the weight-twelve cusp space as a line. The native `Δ` has
leading coefficient one; the textbook's nonzero scalar normalization gives the same line.
-/

noncomputable section
public section

open Function Matrix UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups Topology

namespace TauCeti.ModularForm.VectorValued

/-- The actual native discriminant is a scalar vector weak form of weight twelve. -/
theorem isVectorWeakForm_discriminant :
    IsVectorWeakForm 12 (1 : Representation 1) (fun τ _ ↦ _root_.ModularForm.discriminant τ) := by
  let f := CuspForm.toModularFormₗ CuspForm.discriminant
  have hf : (f : ℍ → ℂ) = _root_.ModularForm.discriminant :=
    (funext (CuspForm.toModularFormₗ_apply _)).trans CuspForm.coe_discriminant
  have h := isVectorWeakForm_of_scalar_weak f.isWeakForm_top
  simpa only [hf] using h

/-- The discriminant in the same actual scalar weak-form carrier. -/
@[expose] def scalarDiscriminant : (actualPrincipalFamily 12 (1 : Representation 1)).weakSpace :=
  ⟨fun τ _ ↦ _root_.ModularForm.discriminant τ,
    ((actualPrincipalFamily 12 (1 : Representation 1)).exact_weakSpace _).mpr
      isVectorWeakForm_discriminant⟩

private theorem scalarDiscriminant_gauge_zero :
    gaugeComponent (scalarExponent 0).value scalarDiscriminant.val 0 =
      _root_.ModularForm.discriminant := by
  funext τ
  simp [scalarDiscriminant, scalarExponent]

/-- The actual discriminant has first Laurent coefficient one. -/
theorem scalarDiscriminant_laurent_coeff_one :
    (UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.discriminant).coeff 1 = 1 := by
  have h := UpperHalfPlane.laurentQExpansion_of_analyticAt
    (TauCeti.ModularForm.analyticAt_cuspFunction_discriminant (N := 1))
  norm_num only [Nat.cast_one] at h
  rw [h, PowerSeries.coeff_coe]
  simpa using _root_.ModularForm.discriminant_qExpansion_coeff_one

/-- The discriminant has order one in the ordinary period-one Laurent parameter. -/
theorem scalarDiscriminant_laurent_order :
    (UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.discriminant).orderTop = 1 := by
  simpa using TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow (N := 1) 1

/-- The degree-one linear coefficient of the actual discriminant is one. -/
theorem scalarDiscriminant_coeff_one :
    (actualPrincipalFamily 12 (1 : Representation 1)).coeff (scalarExponent 0)
      scalarDiscriminant 0 1 = 1 := by
  rw [ActualPrincipalFamily.coeff_eq_native, gaugeCoeff_def, scalarDiscriminant_gauge_zero]
  exact scalarDiscriminant_laurent_coeff_one

/-- The actual discriminant has zero inclusive principal part at exponent zero. -/
theorem scalarDiscriminant_mem_kernel_zero : scalarDiscriminant ∈
    (actualPrincipalFamily 12 (1 : Representation 1)).Kernel (scalarExponent 0) := by
  let S := actualPrincipalFamily 12 (1 : Representation 1)
  change S.principalMap (scalarExponent 0) scalarDiscriminant = 0
  funext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  apply Finsupp.ext
  intro m
  rw [S.principalMap_apply, S.coeff_eq_native, gaugeCoeff_def, scalarDiscriminant_gauge_zero]
  change (UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.discriminant).coeff (-(m : ℤ)) = 0
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [scalarDiscriminant_laurent_order]
  exact WithTop.coe_lt_coe.mpr (by omega)

/-- Every weight-twelve scalar principal part is realized by an actual weak form. -/
theorem scalar_weightTwelve_principalMap_zero_surjective :
    Surjective ((actualPrincipalFamily 12 (1 : Representation 1)).principalMap (scalarExponent 0)) := by
  apply principalMap_surjective_of_scalar_multiplier (scalarExponent 0) scalarDiscriminant
  · rw [scalarDiscriminant_gauge_zero]
    intro h
    have hc := scalarDiscriminant_laurent_coeff_one
    rw [h] at hc
    simp at hc
  · rw [scalarDiscriminant_gauge_zero, scalarDiscriminant_laurent_order]
    norm_num

/-- The discriminant as an element of the actual zero-exponent kernel. -/
@[expose] def scalarDiscriminantKernel :
    (actualPrincipalFamily 12 (1 : Representation 1)).Kernel (scalarExponent 0) :=
  ⟨scalarDiscriminant, scalarDiscriminant_mem_kernel_zero⟩

/-- The whole actual zero-exponent kernel is the discriminant line. -/
@[expose] def scalarDiscriminantKernelLine : ℂ ≃ₗ[ℂ]
    (actualPrincipalFamily 12 (1 : Representation 1)).Kernel (scalarExponent 0) where
  toFun c := c • scalarDiscriminantKernel
  invFun F := (actualPrincipalFamily 12 (1 : Representation 1)).coeff (scalarExponent 0) F.val 0 1
  left_inv c := by
    change (actualPrincipalFamily 12 (1 : Representation 1)).coeff (scalarExponent 0)
      (c • scalarDiscriminant) 0 1 = c
    rw [map_smul]
    simp [scalarDiscriminant_coeff_one]
  right_inv F := by
    let S := actualPrincipalFamily 12 (1 : Representation 1)
    obtain ⟨c, hc⟩ := scalar_weightTwelve_kernel_eq_discriminant F
    have hF : F.val = c • scalarDiscriminant := by
      apply Subtype.ext
      funext τ j
      simpa [scalarDiscriminant] using hc τ j
    have hcoef : S.coeff (scalarExponent 0) F.val 0 1 = c := by
      dsimp only [S]
      rw [hF, map_smul]
      simp [scalarDiscriminant_coeff_one]
    apply Subtype.ext
    change (S.coeff (scalarExponent 0) F.val 0 1) • scalarDiscriminant = F.val
    rw [hcoef]
    exact hF.symm
  map_add' c d := by simp [add_smul]
  map_smul' c d := by simp [smul_smul]

/-- The actual scalar zero-exponent kernel has dimension one. -/
theorem scalar_weightTwelve_kernel_zero_finrank : Module.finrank ℂ
    ((actualPrincipalFamily 12 (1 : Representation 1)).Kernel (scalarExponent 0)) = 1 := by
  simpa using scalarDiscriminantKernelLine.finrank_eq.symm

/-- The full weight-twelve weak-form quotient by its principal kernel is the principal-part space. -/
def scalar_weightTwelve_principalQuotient :
    ((actualPrincipalFamily 12 (1 : Representation 1)).weakSpace ⧸
      (actualPrincipalFamily 12 (1 : Representation 1)).Kernel (scalarExponent 0)) ≃ₗ[ℂ]
        PrincipalParts 1 :=
  LinearMap.quotKerEquivOfSurjective
    ((actualPrincipalFamily 12 (1 : Representation 1)).principalMap (scalarExponent 0))
    scalar_weightTwelve_principalMap_zero_surjective

private theorem scalar_weightTwelve_high_kernel_coeff (μ : Exponent (1 : Representation 1))
    (hμ : ∀ j, 1 ≤ (μ.value j).re)
    (F : (actualPrincipalFamily 12 (1 : Representation 1)).Kernel μ) :
    ∀ n ≤ (1 : ℤ), gaugeCoeff (scalarExponent 0).value F.val.val 0 n = 0 := by
  let S := actualPrincipalFamily 12 (1 : Representation 1)
  let g := ActualPrincipalFamily.integerGauge (scalarExponent 0) μ
  have hvalues : μ.value = (scalarExponent 0).value + fun j ↦ (g.shift j : ℂ) :=
    funext g.value_eq
  have hshift : 1 ≤ g.shift 0 := by
    have h := hμ 0
    rw [g.value_eq 0] at h
    have hreal : (1 : ℝ) ≤ (g.shift 0 : ℝ) := by simpa [scalarExponent] using h
    exact_mod_cast hreal
  intro n hn
  let m := (g.shift 0 - n).toNat
  have hm : -(m : ℤ) + g.shift 0 = n := by dsimp [m]; omega
  have h := DFunLike.congr_fun (congrFun F.property 0) m
  rw [S.principalMap_apply, S.coeff_eq_native, hvalues] at h
  rw [gaugeCoeff_add_intCast
    (((S.exact_weakSpace _).mp F.val.property).meromorphicAt_cuspFunction_gaugeComponent
      (scalarExponent 0).translation_eq 0) g.shift, hm] at h
  exact h

/-- Compatible weight-twelve scalar principal maps at real part at least one are injective. -/
theorem scalar_weightTwelve_principalMap_high_injective (μ : Exponent (1 : Representation 1))
    (hμ : ∀ j, 1 ≤ (μ.value j).re) :
    Injective ((actualPrincipalFamily 12 (1 : Representation 1)).principalMap μ) := by
  let S := actualPrincipalFamily 12 (1 : Representation 1)
  intro F G hFG
  change S.principalMap μ F = S.principalMap μ G at hFG
  let K : S.Kernel μ := ⟨F - G, by
    change S.principalMap μ (F - G) = 0
    rw [map_sub, hFG, sub_self]⟩
  have hcoeff := scalar_weightTwelve_high_kernel_coeff μ hμ K
  have hp0 : S.principalMap (scalarExponent 0) K.val = 0 := by
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    apply Finsupp.ext
    intro m
    rw [S.principalMap_apply, S.coeff_eq_native]
    exact hcoeff (-(m : ℤ)) (by omega)
  let K0 : S.Kernel (scalarExponent 0) := ⟨K.val, hp0⟩
  have hzero : scalarDiscriminantKernelLine.symm K0 = 0 := by
    change S.coeff (scalarExponent 0) K0.val 0 1 = 0
    rw [S.coeff_eq_native]
    exact hcoeff 1 le_rfl
  have hK0 : K0 = 0 := scalarDiscriminantKernelLine.symm.injective
    (by simpa only [map_zero] using hzero)
  apply sub_eq_zero.mp
  exact congrArg Subtype.val hK0

/-- Independent concrete analytic inputs for the full weight-twelve scalar family. -/
def scalarWeightTwelveConditionalInputs :
    (actualPrincipalFamily 12 (1 : Representation 1)).ConditionalInputs (scalarExponent 0) where
  initial_surjective := scalar_weightTwelve_principalMap_zero_surjective
  highDecayBound := 1
  high_decay_injective := scalar_weightTwelve_principalMap_high_injective

end TauCeti.ModularForm.VectorValued
