/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ObservableComponentContinuation.Germs
public import TauCeti.NumberTheory.ModularForms.Terry.ObservableComponentContinuation.Monodromy
public import TauCeti.NumberTheory.ModularForms.Terry.ObservableComponentContinuation.Restriction

/-!
# Analytic continuation of observable components

This entry point exposes the algebraic cyclic-dual quotient, analytic germ continuation,
intrinsic `Y(2)` local systems with their exact deck-monodromy convention, and finite-index
restriction layers.
-/

@[expose] public section

open Filter Set MulAction UpperHalfPlane
open scoped Manifold Topology UpperHalfPlane

namespace TauCeti.ObservableComponentContinuation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]


/-- The scalar germs obtained by analytically continuing around actual loops of `Y_H`. -/
noncomputable def ySubgroupLoopBranchSet
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (ell : Module.Dual ℂ W) (F : ℍ → W) {y : YSubgroup H}
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {y}) :
    Set (Filter.Germ (𝓝 (τ : ℍ)) ℂ) :=
  Set.range fun γ : FundamentalGroup (YSubgroup H) y ↦
    upperHalfPlaneComponentGermMap (τ : ℍ) F
      (rho.dual (((deckElement (ySubgroupIsQuotientCoveringMap H) τ γ : H) :
        GammaTwoPSL)⁻¹) ell)

/-- The concrete subgroup continuation space is exactly the span of branches obtained from
actual loops of `Y_H`; covering-monodromy surjectivity identifies all generators. -/
theorem restrictedUpperHalfPlaneContinuationGermSpace_eq_span_ySubgroupLoopBranchSet
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (ell : Module.Dual ℂ W) (F : ℍ → W) {y : YSubgroup H}
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {y}) :
    restrictedUpperHalfPlaneContinuationGermSpace rho H ell (τ : ℍ) F =
      Submodule.span ℂ (ySubgroupLoopBranchSet rho H ell F τ) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact Submodule.span_induction
      (p := fun (b : Module.Dual ℂ W) _ ↦
        upperHalfPlaneComponentGermMap (τ : ℍ) F b ∈
          Submodule.span ℂ (ySubgroupLoopBranchSet rho H ell F τ))
      (fun _ hb ↦ by
        rcases hb with ⟨h, rfl⟩
        obtain ⟨γ, hγ⟩ := exists_ySubgroup_deckElement_eq H τ h⁻¹
        apply Submodule.subset_span
        refine ⟨γ, ?_⟩
        have hγ' : ((deckElement (ySubgroupIsQuotientCoveringMap H) τ γ : H) :
            GammaTwoPSL) = ((h⁻¹ : H) : GammaTwoPSL) := congrArg Subtype.val hγ
        change upperHalfPlaneComponentGermMap (τ : ℍ) F
            (rho.dual (((deckElement (ySubgroupIsQuotientCoveringMap H) τ γ : H) :
              GammaTwoPSL)⁻¹) ell) =
          upperHalfPlaneComponentGermMap (τ : ℍ) F (rho.dual (h : GammaTwoPSL) ell)
        rw [hγ', Subgroup.coe_inv, inv_inv])
      (by simp)
      (fun a b _ _ ha hb ↦ by simpa using Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by simpa using Submodule.smul_mem _ c ha)
      a.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨γ, rfl⟩
    let h : H := (deckElement (ySubgroupIsQuotientCoveringMap H) τ γ)⁻¹
    let a : restrictedCyclicDual rho H ell :=
      ⟨rho.dual (h : GammaTwoPSL) ell, restricted_dual_smul_mem rho H ell h⟩
    exact ⟨a, rfl⟩

/-- The restricted cyclic quotient is linearly equivalent to the span of the germs produced by
actual `Y_H` loops, rather than merely to an abstract subgroup-orbit range. -/
noncomputable def restrictedCyclicVanishingQuotientEquivYSubgroupLoopGerms
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (ell : Module.Dual ℂ W) (F : ℍ → W) {y : YSubgroup H}
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {y})
    (hF : ∀ a : Module.Dual ℂ W, MDiff fun z ↦ a (F z)) :
    (restrictedCyclicDual rho H ell ⧸ restrictedCyclicVanishing rho H ell F) ≃ₗ[ℂ]
      Submodule.span ℂ (ySubgroupLoopBranchSet rho H ell F τ) :=
  (restrictedCyclicVanishingQuotientEquivUpperHalfPlaneGerms rho H ell (τ : ℍ) F hF).trans
    (LinearEquiv.ofEq _ _
      (restrictedUpperHalfPlaneContinuationGermSpace_eq_span_ySubgroupLoopBranchSet
        rho H ell F τ))


end TauCeti.ObservableComponentContinuation
