/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.ClosedCategory
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Curved submodules of curved right modules

A homogeneous right submodule `U` of a curved right module `M` which is stable under the
differential is itself a curved right module, `TauCeti.CurvedDGRightModuleCat.ofSubmodule`, with
the inherited grading, action and differential. Its inclusion into `M`, and the inclusion of one
such submodule into a larger one, are closed morphisms. No condition on the curvature is needed,
since the curvature acts on `U` through the right action.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.ofSubmodule`: the curved right module carried by a homogeneous
  submodule stable under the differential.
* `TauCeti.CurvedDGRightModuleCat.ofSubmoduleEquiv`: its identification with the submodule.
* `TauCeti.CurvedDGRightModuleCat.ofSubmoduleι`: the closed inclusion into the ambient module.
* `TauCeti.CurvedDGRightModuleCat.ofSubmoduleInclusion`: the closed inclusion of a smaller such
  submodule into a larger one.
-/

public section

open CategoryTheory DirectSum MulOpposite

namespace TauCeti.CurvedDGRightModuleCat

universe uR uA uM u

section Objects

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w} {M : CurvedDGRightModuleCat.{uR, uA, uM} h}
  (U : Submodule Aᵐᵒᵖ M) (hU : U.IsHomogeneous M.grading)
  (hd : ∀ x ∈ U, M.differential x ∈ U)

include hU in
private theorem isHomogeneous_ofDecomposition_piece :
    SetLike.IsHomogeneous (InternalGrading.ofDecomposition M.grading).piece U :=
  -- The lemma is about `R`-submodules; `U` and `U.restrictScalars R` have the same elements.
  (InternalGrading.isHomogeneous_ofDecomposition_piece_iff _ (U.restrictScalars R)).2 hU

/-- The grading inherited by a homogeneous submodule. -/
private noncomputable abbrev submoduleGrading : InternalGrading R U ℤ :=
  (InternalGrading.ofDecomposition M.grading).submodule U (isHomogeneous_ofDecomposition_piece U hU)

private theorem mem_submoduleGrading_piece_iff {p : ℤ} {x : U} :
    x ∈ (submoduleGrading U hU).piece p ↔ (x : M) ∈ M.grading p := by
  rw [InternalGrading.mem_submodule_piece, InternalGrading.ofDecomposition_piece]

/-- The curved right module carried by a homogeneous submodule stable under the differential, with
the inherited grading, action and differential. Its elements are those of the submodule through
`ofSubmoduleEquiv`. -/
noncomputable def ofSubmodule : CurvedDGRightModuleCat.{uR, uA, uM} h where
  carrier := U
  grading := (submoduleGrading U hU).piece
  differential := (M.differential.comp (U.subtype.restrictScalars R)).codRestrict
    (U.restrictScalars R) fun x ↦ hd x x.property
  isCurvedDGRightModule :=
    { isHomogeneous := LinearMap.isHomogeneous_def.2 fun _ _ hx ↦
        (mem_submoduleGrading_piece_iff U hU).2 <|
          M.isCurvedDGRightModule.isHomogeneous.map_mem ((mem_submoduleGrading_piece_iff U hU).1 hx)
      leibniz := fun hx a ↦ Subtype.ext <|
        M.isCurvedDGRightModule.leibniz ((mem_submoduleGrading_piece_iff U hU).1 hx) a
      sq_eq := fun x ↦ Subtype.ext (M.isCurvedDGRightModule.sq_eq x) }

/-- The carrier of `ofSubmodule` is the submodule, with its right action. -/
noncomputable def ofSubmoduleEquiv : ofSubmodule U hU hd ≃ₗ[Aᵐᵒᵖ] U :=
  LinearEquiv.refl Aᵐᵒᵖ U

/-- The differential of `ofSubmodule` is the differential of the ambient module. -/
@[simp]
theorem coe_ofSubmoduleEquiv_differential (x : ofSubmodule U hU hd) :
    (ofSubmoduleEquiv U hU hd ((ofSubmodule U hU hd).differential x) : M) =
      M.differential (ofSubmoduleEquiv U hU hd x) :=
  (rfl)

/-- Homogeneity in `ofSubmodule` is homogeneity in the ambient module. -/
@[simp]
theorem mem_ofSubmodule_grading_iff {p : ℤ} {x : ofSubmodule U hU hd} :
    x ∈ (ofSubmodule U hU hd).grading p ↔ (ofSubmoduleEquiv U hU hd x : M) ∈ M.grading p :=
  mem_submoduleGrading_piece_iff U hU

end Objects

section Closed

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w} {M : CurvedDGRightModuleCat.{u, u, u} h}
  {U V : Submodule Aᵐᵒᵖ M} (hU : U.IsHomogeneous M.grading)
  (hdU : ∀ x ∈ U, M.differential x ∈ U) (hV : V.IsHomogeneous M.grading)
  (hdV : ∀ x ∈ V, M.differential x ∈ V)

/-- The inclusion of a curved submodule into the ambient module, as a closed morphism. -/
noncomputable def ofSubmoduleι :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (ofSubmodule U hU hdU) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M :=
  closedHomOf (U.subtype.comp (ofSubmoduleEquiv U hU hdU).toLinearMap)
    (fun _ _ hx ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply] using
        (mem_ofSubmodule_grading_iff U hU hdU).1 hx)
    (fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        coe_ofSubmoduleEquiv_differential])

/-- The inclusion of a curved submodule is the identity on elements. -/
@[simp]
theorem closedHom_ofSubmoduleι_apply (x : ofSubmodule U hU hdU) :
    closedHom (ofSubmoduleι hU hdU) x = ofSubmoduleEquiv U hU hdU x :=
  LinearMap.congr_fun (closedHom_closedHomOf _ _ _) x

/-- The inclusion of a curved submodule is injective. -/
theorem closedHom_ofSubmoduleι_injective : Function.Injective (closedHom (ofSubmoduleι hU hdU)) :=
  fun x y hxy ↦ (ofSubmoduleEquiv U hU hdU).injective <| Subtype.ext <| by
    rwa [closedHom_ofSubmoduleι_apply, closedHom_ofSubmoduleι_apply] at hxy

/-- The image of the inclusion of a curved submodule is the submodule. -/
@[simp]
theorem range_closedHom_ofSubmoduleι : LinearMap.range (closedHom (ofSubmoduleι hU hdU)) = U := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(ofSubmoduleEquiv U hU hdU).symm ⟨x, hx⟩, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [closedHom_ofSubmoduleι_apply]
    exact SetLike.coe_mem _
  · rw [closedHom_ofSubmoduleι_apply, LinearEquiv.apply_symm_apply]

/-- The inclusion of a curved submodule into a larger one, as a closed morphism. -/
noncomputable def ofSubmoduleInclusion (hUV : U ≤ V) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (ofSubmodule U hU hdU) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (ofSubmodule V hV hdV) :=
  closedHomOf ((ofSubmoduleEquiv V hV hdV).symm.toLinearMap.comp
      ((Submodule.inclusion hUV).comp (ofSubmoduleEquiv U hU hdU).toLinearMap))
    (fun _ _ hx ↦ by
      rw [mem_ofSubmodule_grading_iff] at hx ⊢
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        Submodule.coe_inclusion] using hx)
    (fun x ↦ (ofSubmoduleEquiv V hV hdV).injective <| Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        coe_ofSubmoduleEquiv_differential, Submodule.coe_inclusion])

/-- The inclusion of a curved submodule into a larger one is the identity on elements. -/
@[simp]
theorem coe_ofSubmoduleEquiv_closedHom_ofSubmoduleInclusion (hUV : U ≤ V)
    (x : ofSubmodule U hU hdU) :
    (ofSubmoduleEquiv V hV hdV (closedHom (ofSubmoduleInclusion hU hdU hV hdV hUV) x) : M) =
      ofSubmoduleEquiv U hU hdU x := by
  simp only [ofSubmoduleInclusion, closedHom_closedHomOf, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, Submodule.coe_inclusion]

/-- Including a curved submodule into a larger one and then into the ambient module is its
inclusion into the ambient module. -/
@[reassoc (attr := simp)]
theorem ofSubmoduleInclusion_ofSubmoduleι (hUV : U ≤ V) :
    ofSubmoduleInclusion hU hdU hV hdV hUV ≫ ofSubmoduleι hV hdV = ofSubmoduleι hU hdU :=
  closedHom_ext fun x ↦ by simp [closedHom_comp]

/-- Inclusions of curved submodules compose. -/
@[reassoc (attr := simp)]
theorem ofSubmoduleInclusion_comp {W : Submodule Aᵐᵒᵖ M} (hW : W.IsHomogeneous M.grading)
    (hdW : ∀ x ∈ W, M.differential x ∈ W) (hUV : U ≤ V) (hVW : V ≤ W) :
    ofSubmoduleInclusion hU hdU hV hdV hUV ≫ ofSubmoduleInclusion hV hdV hW hdW hVW =
      ofSubmoduleInclusion hU hdU hW hdW (hUV.trans hVW) :=
  closedHom_ext fun x ↦ (ofSubmoduleEquiv W hW hdW).injective <| Subtype.ext <| by
    simp [closedHom_comp]

/-- The inclusion of a curved submodule into a larger one is injective. -/
theorem closedHom_ofSubmoduleInclusion_injective (hUV : U ≤ V) :
    Function.Injective (closedHom (ofSubmoduleInclusion hU hdU hV hdV hUV)) :=
  fun x y hxy ↦ (ofSubmoduleEquiv U hU hdU).injective <| Subtype.ext <| by
    rw [← coe_ofSubmoduleEquiv_closedHom_ofSubmoduleInclusion hU hdU hV hdV hUV, hxy,
      coe_ofSubmoduleEquiv_closedHom_ofSubmoduleInclusion]

/-- An element of a curved submodule comes from a smaller one exactly when it lies in it. -/
theorem mem_range_closedHom_ofSubmoduleInclusion_iff (hUV : U ≤ V) (x : ofSubmodule V hV hdV) :
    x ∈ LinearMap.range (closedHom (ofSubmoduleInclusion hU hdU hV hdV hUV)) ↔
      (ofSubmoduleEquiv V hV hdV x : M) ∈ U := by
  refine ⟨?_, fun hx ↦ ⟨(ofSubmoduleEquiv U hU hdU).symm ⟨_, hx⟩, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [coe_ofSubmoduleEquiv_closedHom_ofSubmoduleInclusion]
    exact SetLike.coe_mem _
  · apply (ofSubmoduleEquiv V hV hdV).injective
    apply Subtype.ext
    rw [coe_ofSubmoduleEquiv_closedHom_ofSubmoduleInclusion, LinearEquiv.apply_symm_apply]

end Closed

end TauCeti.CurvedDGRightModuleCat
