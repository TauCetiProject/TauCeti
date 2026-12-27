/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Scalar.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.E4Discriminant

/-!
# The scalar kernel in weight twelve

The kernel of the inclusive map at exponent zero consists of actual cusp forms. In weight twelve,
the discriminant equivalence identifies every such function with a multiple of the native `Δ`.
The native discriminant is normalized to have first `q`-coefficient `1`; Diamond–Shurman's
unnormalized discriminant differs by `(2π)^12` (printed pp. 7, 32–34, Corollary 1.4.2).
-/

noncomputable section
public section

open Function Matrix UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti.ModularForm.VectorValued

private theorem scalar_kernel_nonpositive_coeff {k : ℤ}
    (F : (actualPrincipalFamily k (1 : Representation 1)).Kernel (scalarExponent 0))
    (n : ℤ) (hn : n ≤ 0) : gaugeCoeff (scalarExponent 0).value F.val.val 0 n = 0 := by
  have hnrepr : n = -(((-n).toNat : ℕ) : ℤ) := by omega
  have h := DFunLike.congr_fun (congrFun F.property 0) (-n).toNat
  rw [ActualPrincipalFamily.principalMap_apply, ActualPrincipalFamily.coeff_eq_native] at h
  rw [hnrepr]
  exact h

/-- An actual scalar zero-exponent kernel function is a native level-one cusp form. -/
def scalarKernelCusp {k : ℤ}
    (F : (actualPrincipalFamily k (1 : Representation 1)).Kernel (scalarExponent 0)) :
    CuspForm 𝒮ℒ k where
  toFun τ := F.val.val τ 0
  slash_action_eq' γ hγ := by
    obtain ⟨γ, rfl⟩ := hγ
    have hweak : IsVectorWeakForm k (1 : Representation 1) F.val.val :=
      ((actualPrincipalFamily k (1 : Representation 1)).exact_weakSpace _).mp F.val.property
    rw [← SpecialLinearGroup.coe_GL_eq_mapGL, ← _root_.ModularForm.SL_slash]
    simpa using hweak.slash_eq γ 0
  holo' := (((actualPrincipalFamily k (1 : Representation 1)).exact_weakSpace _).mp
    F.val.property).mdifferentiable 0
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    have hweak : IsVectorWeakForm k (1 : Representation 1) F.val.val :=
      ((actualPrincipalFamily k (1 : Representation 1)).exact_weakSpace _).mp F.val.property
    have hslash : (fun τ ↦ F.val.val τ 0) ∣[k] γ = fun τ ↦ F.val.val τ 0 := by
      simpa using hweak.slash_eq γ 0
    rw [hslash]
    exact scalar_tendsto_zero_of_nonpositive_coeff F.val.val hweak
      (scalar_kernel_nonpositive_coeff F)

/-- Every actual weight-twelve zero-exponent kernel function is a multiple of `Δ`. -/
theorem scalar_weightTwelve_kernel_eq_discriminant
    (F : (actualPrincipalFamily 12 (1 : Representation 1)).Kernel (scalarExponent 0)) :
    ∃ c : ℂ, ∀ τ j, F.val.val τ j = c * _root_.ModularForm.discriminant τ := by
  let f := scalarKernelCusp F
  let g : _root_.ModularForm 𝒮ℒ 0 := CuspForm.discriminantEquiv f
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const g
  refine ⟨c, fun τ j ↦ ?_⟩
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  have hg : CuspForm.discriminantEquiv f τ = c := congrFun hc τ
  have h := _root_.ModularForm.discriminant_mul_discriminantEquiv_apply f τ
  change _root_.ModularForm.discriminant τ * CuspForm.discriminantEquiv f τ = F.val.val τ 0 at h
  simpa only [hg, mul_comm] using h.symm

/-- Below weight twelve, the actual scalar zero-exponent principal map is injective. -/
theorem scalar_principalMap_zero_injective_of_weight_lt_twelve {k : ℤ} (hk : k < 12) :
    Injective ((actualPrincipalFamily k (1 : Representation 1)).principalMap (scalarExponent 0)) := by
  let S := actualPrincipalFamily k (1 : Representation 1)
  intro F G hFG
  change S.principalMap (scalarExponent 0) F = S.principalMap (scalarExponent 0) G at hFG
  have hker : S.principalMap (scalarExponent 0) (F - G) = 0 := by
    rw [map_sub, hFG, sub_self]
  let K : S.Kernel (scalarExponent 0) := ⟨F - G, hker⟩
  let f := scalarKernelCusp K
  let g : _root_.ModularForm 𝒮ℒ (k - 12) := CuspForm.discriminantEquiv f
  have hg : g = 0 := rank_zero_iff_forall_zero.mp
    (_root_.ModularForm.levelOne_neg_weight_rank_zero (by omega)) g
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext τ j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  have h := _root_.ModularForm.discriminant_mul_discriminantEquiv_apply f τ
  change _root_.ModularForm.discriminant τ * g τ = (F - G).val τ 0 at h
  simpa [hg] using h.symm

end TauCeti.ModularForm.VectorValued
