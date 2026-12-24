/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Range
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import Mathlib.Topology.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Scheme.Basic

import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.LinearAlgebra.TensorProduct.Quotient
/-!
# Base change of quasicoherent sections

For a morphism of schemes, if an open and its inverse image are affine, sections of the
pullback of a quasicoherent sheaf are obtained by extending scalars along the coordinate-ring
map. The isomorphism is characterized by sending `1 ⊗ s` to the pullback of `s`. In particular,
if a single section generates the sections over the affine open, its pullback generates the
sections of the pullback over the inverse image.

For a cartesian square over `Spec S ⟶ Spec R`, the same section map exhibits sections on the
inverse image as the base change from `R` to `S`. This is the affine-cover input for cohomology
and base change. In `pullbackSectionsEquiv`, the module structures are caller parameters, including
at the top open.
Use `pullbackSectionsEquiv` for extension of scalars along the coordinate-ring map, and
`isBaseChange_pullbackSections` for extension along the original base-ring map `R ⟶ S`. On global
sections the pullback carries the action of `R` to that of `S` through `algebraMap R S`
(`TauCeti.AlgebraicGeometry.pullbackSections_base_smul_of_commSq`).
More generally, for affine opens `U` and `V ≤ g⁻¹ U`, pulling back sections and restricting them
to `V` is a base change along `Γ(X, U) → Γ(Y, V)`, even when `g⁻¹ U` is not affine
(`isBaseChange_pullbackSectionsLE`); this is the case of the cartesian-square statement below with
identity vertical maps.

On affine schemes, `AlgebraicGeometry.Scheme.Hom.pullbackSectionsIso` identifies global sections of
a pulled back quasicoherent module with scalar extension along the map of global section rings.
Two maps of quasicoherent modules have equal pullbacks exactly when the scalar extensions of their
maps on global sections agree. The comparison respects composition. Over a triangle of affine
schemes, a map of pulled back modules factors through the intermediate scheme if its global section
map is obtained by scalar extension from that stage.

When `R → S` is flat, the same holds over every quasi-compact quasi-separated open `U`, which is
flat base change for the sections of a quasicoherent sheaf
(`isBaseChange_pullbackSections_of_isQuasiSeparated`). Cover `U` by finitely many affine opens
`V i`. Sections over `U` are the kernel of the differences of restrictions
`∏ Γ(V i, M) → ∏ Γ(V i ∩ V j, M)`, before and after base change, and tensoring with the flat
algebra `S` preserves this kernel. The comparison is a base change on each `V i`, and it is
injective on each quasi-compact `V i ∩ V j` (`liftBaseChange_pullbackSectionsBaseLinear_injective`),
by the same argument with only the restrictions to the cover. This follows the proof of
Mathlib's `AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right` for the
structure sheaf.

The same holds over affine opens of the bases of an arbitrary cartesian square
`g' ≫ f = f' ≫ g`: for affine opens `W` of `S` and `W' ⊆ g⁻¹ W` of `S'`, an open `UX ⊆ f⁻¹ W` and
`UY = g'⁻¹ UX ∩ f'⁻¹ W'`, pulling back sections exhibits `Γ(UY, g'^* M)` as
`Γ(S', W') ⊗[Γ(S, W)] Γ(UX, M)`, for affine `UX` (`isBaseChange_pullbackSectionsLEBaseLinear`)
or for quasi-compact quasi-separated `UX` and flat `g`
(`isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated`). The square
restricts to a cartesian square `UY ⟶ UX` over `W' ⟶ W ≅ Spec Γ(S, W)`
(Mathlib's `AlgebraicGeometry.Scheme.Hom.isPullback_resLE`), which reduces these to the global
statements.

For a cartesian square `Y = X ×_R R'` over `Spec R' ⟶ Spec R`, pulling back sections and extending
scalars gives a map of presheaves of `R'`-modules `R' ⊗_R Γ(M, -) ⟶ Γ(g^* M, g⁻¹ -)` on `X`
(`TauCeti.AlgebraicGeometry.sectionsPullbackExtend`), an isomorphism on affine opens
(`TauCeti.AlgebraicGeometry.isIso_sectionsPullbackExtend_app`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.span_singleton_pullbackSections_eq_top`: over affine opens, the
  pullback of a generator of the sections generates the sections of the pullback.
* `AlgebraicGeometry.Scheme.Hom.pullbackSections_surjective_of_isClosedImmersion` and
  `AlgebraicGeometry.Scheme.Hom.ker_pullbackSections_of_isClosedImmersion`: along a closed
  immersion with ideal sheaf `I`, pulling back sections over an affine open `U` is surjective with
  kernel `I(U) · Γ(M, U)`.
* `AlgebraicGeometry.Scheme.Hom.pullbackSections_injective`: over affine opens with faithfully
  flat coordinate-ring map, pulling back sections is injective;
  `AlgebraicGeometry.Scheme.Hom.pullbackSections_injective_of_field` treats any nonempty
  scheme over a field.
* `AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSections`: base change of sections over an
  affine open, along any base-ring map.
* `AlgebraicGeometry.Scheme.Hom.pullbackSectionsIso`: scalar extension on global sections of
  affine schemes. The comparison sends `1 ⊗ s` to the pullback of `s`
  (`pullbackSectionsIso_hom_one_tmul`) and the inverse sends it back
  (`pullbackSectionsIso_inv_pullbackSections`).
* `AlgebraicGeometry.Scheme.Hom.pullback_map_eq_iff_extendScalars_map_eq`: equality of pulled back
  maps on affine schemes is equivalent to equality after scalar extension on global sections.
* `AlgebraicGeometry.Scheme.Hom.pullbackSectionsIso_comp`: the comparisons for successive
  pullbacks of affine schemes agree with the comparison for their composite.
* `AlgebraicGeometry.Scheme.Hom.exists_pullback_factorization_of_sections`: lift a factorization
  on global sections to a factorization of maps of pulled back quasicoherent modules.
* `AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE`: for affine opens `U` and
  `V ≤ g⁻¹ U`, sections over `V` of the pullback are the base change along `Γ(X, U) → Γ(Y, V)`;
  `AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE_appLE` takes both scalar actions
  through `g.appLE`, with the linear map given by pulling back sections.
  `AlgebraicGeometry.Scheme.Hom.isBaseChange_app_pullbackSectionsLE_of_isIso` transports this
  along a morphism `g^* M ⟶ N` inducing an isomorphism on sections over `V`.
* `AlgebraicGeometry.Scheme.Hom.span_range_pullbackSectionsLE`: for affine opens `U` and
  `V ≤ g⁻¹ U`, the pullbacks of the sections over `U` span the sections over `V` of the pullback.
* `AlgebraicGeometry.Scheme.Hom.flat_sectionsBase_pullback`: flatness of the sections over an
  affine open survives every base change.
* `AlgebraicGeometry.Scheme.Hom.liftBaseChange_pullbackSectionsBaseLinear_injective`: for flat
  `R → S`, the comparison `S ⊗[R] Γ(U, M) → Γ(g⁻¹ U, g^* M)` is injective over a quasi-compact
  open `U`.
* `AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSections_of_isQuasiSeparated`: for flat
  `R → S`, it is bijective over a quasi-compact quasi-separated open `U`.
* `AlgebraicGeometry.Scheme.Hom.pullbackSectionsLEBaseLinear`: in a commutative square, pullback of
  sections from an open over `W ⊆ S` to an open over `W' ⊆ g⁻¹ W`, linear over `Γ(S, W)`.
* `AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear` and
  `AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated`:
  in a cartesian square, it is a base change from `Γ(S, W)` to `Γ(S', W')` for affine `W`, `W'`,
  when the open of `X` is affine, or quasi-compact quasi-separated and `g` is flat.
* `TauCeti.AlgebraicGeometry.sectionsPullbackExtend`: the map of presheaves of `R'`-modules
  `R' ⊗_R Γ(M, -) ⟶ Γ(g^* M, g⁻¹ -)`, `s ⊗ m ↦ s • g^* m`, adjoint to pulling back sections
  (`extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply`);
* `TauCeti.AlgebraicGeometry.range_sectionsPullbackExtend_app`: over any open, its range is the
  span of pulled-back sections over the receiving base ring;
* `TauCeti.AlgebraicGeometry.isIso_sectionsPullbackExtend_app`:
  in a cartesian square, the comparison on an affine open is an isomorphism for quasicoherent
  modules.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2(e) and Proposition III.9.3.
* The Stacks Project, Tag 01I9 (pullback of quasicoherent sheaves) and Tag 02KH
  (flat base change of cohomology).
-/
public section
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped ChangeOfRings TensorProduct
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
private lemma chartPullback_unit (s : Γ(M, U)) :
    ((restrictFunctorIsoPullback hU.fromSpec).hom.app M).app ⊤
      (M.fromSpecSectionsEquiv hU s) =
    Scheme.Hom.pullbackSectionsLE hU.fromSpec M U ⊤ (hU.fromSpec_preimage_self.ge) s := by
  rw [fromSpecSectionsEquiv_apply, restrictFunctorIsoPullback_hom_app_restrictAppIso_inv,
    Scheme.Hom.pullbackSectionsLE_map]

private lemma chartPullback_unit_inv (s : Γ(M, U)) :
    ((restrictFunctorIsoPullback hU.fromSpec).inv.app M).app ⊤
      (Scheme.Hom.pullbackSectionsLE hU.fromSpec M U ⊤ (hU.fromSpec_preimage_self.ge) s) =
      M.fromSpecSectionsEquiv hU s := by
  rw [← chartPullback_unit M hU]
  exact congrArg (fun a ↦ a.app ⊤ (M.fromSpecSectionsEquiv hU s))
    ((restrictFunctorIsoPullback hU.fromSpec).app M).hom_inv_id
end AlgebraicGeometry.Scheme.Modules
namespace AlgebraicGeometry.Scheme.Modules
variable {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) {U : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen (g ⁻¹ᵁ U))
private def chartPullbackIso :
    ((pullback g).obj M).restrict hV.fromSpec ≅
      (pullback (Spec.map (g.app U))).obj (M.restrict hU.fromSpec) := by
  have hc : Spec.map (g.app U) ≫ hU.fromSpec = hV.fromSpec ≫ g := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      IsAffineOpen.SpecMap_appLE_fromSpec g hU hV le_rfl
  exact (restrictFunctorIsoPullback hV.fromSpec).app _ ≪≫
    (pullbackComp hV.fromSpec g).app M ≪≫
    (pullbackCongr hc.symm).app M ≪≫
    ((pullbackComp (Spec.map (g.app U)) hU.fromSpec).app M).symm ≪≫
    (pullback (Spec.map (g.app U))).mapIso ((restrictFunctorIsoPullback hU.fromSpec).app M).symm
private lemma chartPullbackIso_unit (s : Γ(M, U)) :
    (chartPullbackIso g M hU hV).hom.app ⊤
      (((pullback g).obj M).fromSpecSectionsEquiv hV (Scheme.Hom.pullbackSections g M U s)) =
      Scheme.Hom.pullbackSectionsLE (Spec.map (g.app U)) (M.restrict hU.fromSpec)
        ⊤ ⊤ (by simp) (M.fromSpecSectionsEquiv hU s) := by
  simp only [chartPullbackIso, Iso.trans_hom, Iso.symm_hom, Hom.comp_app,
    ConcreteCategory.comp_apply, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
  rw [chartPullback_unit]
  rw [← Scheme.Hom.pullbackSectionsLE_self g M U s]
  rw [Scheme.Hom.pullbackSectionsLE_comp_hom]
  rw [Scheme.Hom.pullbackSectionsLE_congr]
  rw [Scheme.Hom.pullbackSectionsLE_comp]
  · rw [Scheme.Hom.pullbackSectionsLE_naturality, chartPullback_unit_inv]
  · exact hU.fromSpec_preimage_self.ge
  · simp
/-- If an open and its inverse image are affine, sections of a quasicoherent pullback
are the extension of the original section module along the map of coordinate rings.
No flatness or finiteness hypothesis is required. -/
def _root_.AlgebraicGeometry.Scheme.Hom.pullbackSectionsEquiv [M.IsQuasicoherent] :
    (ModuleCat.extendScalars (g.app U).hom).obj (.of Γ(X, U) Γ(M, U)) ≃ₗ[Γ(Y, g ⁻¹ᵁ U)]
      Γ((pullback g).obj M,g ⁻¹ᵁ U) := by
  let eM := M.fromSpecSectionsEquiv hU
  let eP := ((pullback g).obj M).fromSpecSectionsEquiv hV
  let eQ := ((moduleSpecΓFunctor (R := Γ(Y, g ⁻¹ᵁ U))).mapIso
    (chartPullbackIso g M hU hV)).toLinearEquiv
  let e := (g.app U).moduleSpecΓPullbackIso (M.restrict hU.fromSpec)
  letI := (g.app U).hom.toAlgebra
  exact (eM.baseChange Γ(X, U) Γ(Y, g ⁻¹ᵁ U)).trans
    (e.toLinearEquiv.trans (eQ.symm.trans eP.symm))
end AlgebraicGeometry.Scheme.Modules
namespace AlgebraicGeometry.Scheme.Modules
variable {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) {U : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen (g ⁻¹ᵁ U)) [M.IsQuasicoherent]
-- These equations remain named rewrites: normalization of the scalar-extension carrier
-- can change the tensor presentation before simp matches, especially in the inverse equation.
/-- The affine section comparison sends `1 ⊗ s` to the pullback of `s`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackSectionsEquiv_one_tmul (s : Γ(M, U)) :
    Scheme.Hom.pullbackSectionsEquiv g M hU hV ((1 : Γ(Y, g ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U), (g.app U).hom] s) =
      Scheme.Hom.pullbackSections g M U s := by
  let := (g.app U).hom.toAlgebra
  let eM := M.fromSpecSectionsEquiv hU
  let eP := ((pullback g).obj M).fromSpecSectionsEquiv hV
  let eQ := ((moduleSpecΓFunctor (R := Γ(Y, g ⁻¹ᵁ U))).mapIso
    (chartPullbackIso g M hU hV)).toLinearEquiv
  let e := (g.app U).moduleSpecΓPullbackIso (M.restrict hU.fromSpec)
  apply eP.injective
  apply eQ.injective
  have hc : eQ (eP (Scheme.Hom.pullbackSectionsEquiv g M hU hV
        ((1 : Γ(Y, g ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U), (g.app U).hom] s))) =
      e.toLinearEquiv ((1 : Γ(Y, g ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U), (g.app U).hom] eM s) := by
    dsimp only [Scheme.Hom.pullbackSectionsEquiv]
    erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.baseChange_tmul]
    rfl
  have hu := (g.app U).moduleSpecΓPullback_app_one_tmul
    (M.restrict hU.fromSpec) (eM s)
  rw [← CommRingCat.Hom.moduleSpecΓPullbackIso_hom] at hu
  have hu' := (Iso.toLinearEquiv_apply e
    ((1 : Γ(Y, g ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U), (g.app U).hom] eM s)).trans hu
  refine hc.trans (hu'.trans ?_)
  -- The section functor changes module structures but its underlying map is evaluation.
  change ((pullbackPushforwardAdjunction (Spec.map (g.app U))).unit.app
    (M.restrict hU.fromSpec)).app ⊤ (M.fromSpecSectionsEquiv hU s) =
    (chartPullbackIso g M hU hV).hom.app ⊤
      (((pullback g).obj M).fromSpecSectionsEquiv hV (Scheme.Hom.pullbackSections g M U s))
  convert! (chartPullbackIso_unit g M hU hV s).symm using 1
  erw [Scheme.Hom.pullbackSectionsLE_apply]
  simp only [Scheme.Hom.pullbackSections_apply]
  simp
  rfl
/-- The inverse affine comparison takes a pulled-back section to `1 ⊗ s`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackSectionsEquiv_symm_pullbackSections
    (s : Γ(M, U)) :
    (g.pullbackSectionsEquiv M hU hV).symm (g.pullbackSections M U s) =
      (1 : Γ(Y, g ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U), (g.app U).hom] s := by
  have h := congrArg (g.pullbackSectionsEquiv M hU hV).symm
    (g.pullbackSectionsEquiv_one_tmul M hU hV s)
  erw [LinearEquiv.symm_apply_apply] at h
  exact h.symm
include hU hV in
/-- If a single section `m₀` generates `Γ(U, M)` over `Γ(X, U)`, then its pullback generates
`Γ(g⁻¹ U, g^* M)` over `Γ(Y, g⁻¹ U)`, when `U` and `g⁻¹ U` are affine. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.span_singleton_pullbackSections_eq_top
    {m₀ : Γ(M, U)} (h : Submodule.span Γ(X, U) {m₀} = ⊤) :
    Submodule.span Γ(Y, g ⁻¹ᵁ U) {g.pullbackSections M U m₀} = ⊤ := by
  -- The extension of scalars of the cyclic module `Γ(U, M)` is generated by `1 ⊗ m₀`.
  refine eq_top_iff.mpr fun x _ ↦ Submodule.mem_span_singleton.mpr ?_
  obtain ⟨y, rfl⟩ := (g.pullbackSectionsEquiv M hU hV).surjective x
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
    ((ModuleCat.ExtendScalars.span_singleton_one_tmul_eq_top (g.app U).hom
      (M := .of Γ(X, U) Γ(M, U)) h).ge (Submodule.mem_top (x := y)))
  exact ⟨b, (((g.pullbackSectionsEquiv M hU hV).map_smul b _).trans
    (congrArg (b • ·) (g.pullbackSectionsEquiv_one_tmul M hU hV m₀))).symm⟩
end AlgebraicGeometry.Scheme.Modules

/-- On affine schemes the tensor of one with a section pulls back to that section. -/
theorem CommRingCat.Hom.moduleSpecΓPullback_app_one_tmul_eq_pullbackSectionsLE
    {R S : CommRingCat.{u}} (f : R ⟶ S)
    (N : (Spec R).Modules) (x : Γ(N, ⊤)) :
    ((Scheme.Modules.pullback (Spec.map f)).obj N).moduleSpecΓAddEquiv
      ((f.moduleSpecΓPullback.app N).hom ((1 : S) ⊗ₜ[R, f.hom] N.moduleSpecΓAddEquiv.symm x)) =
      (Spec.map f).pullbackSectionsLE N ⊤ ⊤ (by simp) x := by
  have hnat := ((Scheme.Modules.pullbackPushforwardAdjunction
    (Spec.map f)).unit.app N).moduleSpecΓAddEquiv_naturality (N.moduleSpecΓAddEquiv.symm x)
  dsimp only [Functor.id_obj] at hnat; rw [AddEquiv.apply_symm_apply] at hnat
  -- moduleSpecΓAddEquiv is AddEquiv.refl on sections, so both transports are identities.
  have hunit := (Scheme.Hom.pullbackSectionsLE_self (Spec.map f) N ⊤ x).trans
    (Scheme.Hom.pullbackSections_apply (Spec.map f) N ⊤ x)
  rw [Scheme.Modules.moduleSpecΓAddEquiv_apply, f.moduleSpecΓPullback_app_one_tmul]
  exact (Scheme.Modules.moduleSpecΓAddEquiv_apply _ _).symm.trans (hnat.trans hunit.symm)

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

variable [IsAffine X] [IsAffine Y] [IsAffine Z]

/-- On affine schemes, global sections of a pulled back quasicoherent module are obtained
by extending scalars along the map on global sections. -/
noncomputable def pullbackSectionsIso (f : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent] :
    (ModuleCat.extendScalars f.appTop.hom).obj ((sectionsFunctor ⊤).obj M) ≅
      .of Γ(Y, ⊤) Γ((pullback f).obj M, ⊤) :=
  (f.pullbackSectionsEquiv M (isAffineOpen_top X)
    (by rw [f.preimage_top]; exact isAffineOpen_top Y)).toModuleIso

-- Match the tensor before simplification changes the bundled module expression.
/-- The comparison on global sections sends `1 ⊗ s` to the pullback of `s`. -/
@[simp↓]
lemma pullbackSectionsIso_hom_one_tmul (f : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    (s : Γ(M, ⊤)) :
    (f.pullbackSectionsIso M).hom ((1 : Γ(Y, ⊤)) ⊗ₜ[Γ(X, ⊤), f.appTop.hom] s) =
      f.pullbackSections M ⊤ s :=
  f.pullbackSectionsEquiv_one_tmul M (isAffineOpen_top X)
    (by rw [f.preimage_top]; exact isAffineOpen_top Y) s

/-- The inverse comparison on global sections sends the pullback of `s` to `1 ⊗ s`. -/
@[simp↓]
lemma pullbackSectionsIso_inv_pullbackSections (f : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    (s : Γ(M, ⊤)) :
    (f.pullbackSectionsIso M).inv (f.pullbackSections M ⊤ s) =
      (1 : Γ(Y, ⊤)) ⊗ₜ[Γ(X, ⊤), f.appTop.hom] s :=
  f.pullbackSectionsEquiv_symm_pullbackSections M (isAffineOpen_top X)
    (by rw [f.preimage_top]; exact isAffineOpen_top Y) s

attribute [local irreducible] pullbackSectionsIso

/-- The affine pullback comparison on global sections commutes with maps of modules. -/
@[reassoc]
lemma pullbackSectionsIso_naturality (f : Y ⟶ X) {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) :
    (ModuleCat.extendScalars f.appTop.hom).map ((sectionsFunctor ⊤).map g) ≫
        (pullbackSectionsIso f N).hom =
      (pullbackSectionsIso f M).hom ≫ (sectionsFunctor ⊤).map ((pullback f).map g) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro (s : Γ(M, ⊤))
  -- The generator uses the underlying section carrier; the tensor map is bundled through
  -- `sectionsFunctor` and `extendScalars`. Their tensor evaluations do not match at the
  -- simplifier's transparency level, so we type the evaluations separately.
  have h₁ := congrArg (fun t ↦ (pullbackSectionsIso f N).hom t)
    (ModuleCat.ExtendScalars.map_tmul f.appTop.hom ((sectionsFunctor ⊤).map g) 1 s)
  have h₂ : (pullbackSectionsIso f N).hom
        ((1 : Γ(Y, ⊤)) ⊗ₜ[Γ(X, ⊤), f.appTop.hom] (g.app ⊤ s)) =
      f.pullbackSections N ⊤ (g.app ⊤ s) := pullbackSectionsIso_hom_one_tmul f N _
  have h₃ : (f.pullbackSections N ⊤ (g.app ⊤ s) : Γ((pullback f).obj N, ⊤)) =
      ((pullback f).map g).app ⊤ (f.pullbackSections M ⊤ s) :=
    (f.pullbackSections_naturality M ⊤ g s).symm
  exact h₁.trans (h₂.trans (h₃.trans
    (congrArg (fun t ↦ ((pullback f).map g).app ⊤ t)
      (pullbackSectionsIso_hom_one_tmul f M s).symm)))

/-- For affine schemes, equality of pulled back morphisms is exactly equality of the scalar
extensions of their maps on global sections. -/
lemma pullback_map_eq_iff_extendScalars_map_eq (f : Y ⟶ X)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (α β : M ⟶ N) :
    (pullback f).map α = (pullback f).map β ↔
      (ModuleCat.extendScalars f.appTop.hom).map ((sectionsFunctor ⊤).map α) =
        (ModuleCat.extendScalars f.appTop.hom).map ((sectionsFunctor ⊤).map β) := by
  constructor
  · intro h
    apply (cancel_mono (pullbackSectionsIso f N).hom).mp
    rw [pullbackSectionsIso_naturality, pullbackSectionsIso_naturality, h]
  · intro h
    apply (sectionsFunctor_map_top_bijective _ _).1
    apply (cancel_epi (pullbackSectionsIso f M).hom).mp
    rw [← pullbackSectionsIso_naturality, ← pullbackSectionsIso_naturality, h]

/-- The affine pullback comparison on global sections is compatible with composition. -/
@[reassoc]
lemma pullbackSectionsIso_comp (p : Z ⟶ Y) (f : Y ⟶ X) {q : Z ⟶ X} (h : p ≫ f = q)
    (M : X.Modules) [M.IsQuasicoherent] :
    (ModuleCat.extendScalarsComp' f.appTop.hom p.appTop.hom q.appTop.hom
        (appTop_hom_eq_comp h)).hom.app ((sectionsFunctor ⊤).obj M) ≫
        (ModuleCat.extendScalars p.appTop.hom).map (pullbackSectionsIso f M).hom ≫
        (pullbackSectionsIso p ((pullback f).obj M)).hom ≫
        (sectionsFunctor ⊤).map ((pullbackComp p f ≪≫ pullbackCongr h).hom.app M) =
      (pullbackSectionsIso q M).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro (s : Γ(M, ⊤))
  -- As in naturality, explicitly typed generator evaluations are needed to compare the
  -- underlying section carriers with the bundled scalar extensions.
  subst q
  let e := ModuleCat.extendScalarsComp' f.appTop.hom p.appTop.hom (p ≫ f).appTop.hom
    (appTop_hom_eq_comp rfl)
  let μ := pullbackSectionsIso f M
  let ν := pullbackSectionsIso p ((pullback f).obj M)
  let τ := (sectionsFunctor ⊤).map ((pullbackComp p f ≪≫ pullbackCongr rfl).hom.app M)
  let P := ModuleCat.extendScalars p.appTop.hom
  let t : (ModuleCat.extendScalars f.appTop.hom).obj ((sectionsFunctor ⊤).obj M) :=
    (1 : Γ(Y, ⊤)) ⊗ₜ[Γ(X, ⊤), f.appTop.hom] s
  let u : (ModuleCat.extendScalars (p ≫ f).appTop.hom).obj ((sectionsFunctor ⊤).obj M) :=
    (1 : Γ(Z, ⊤)) ⊗ₜ[Γ(X, ⊤), (p ≫ f).appTop.hom] s
  let v : Γ((pullback f).obj M, ⊤) := f.pullbackSections M ⊤ s
  have he : e.hom.app ((sectionsFunctor ⊤).obj M) u =
      (1 : Γ(Z, ⊤)) ⊗ₜ[Γ(Y, ⊤), p.appTop.hom] t :=
    ModuleCat.extendScalarsComp'_hom_app_one_tmul _ _ _ _ _ _
  have hP : P.map μ.hom ((1 : Γ(Z, ⊤)) ⊗ₜ[Γ(Y, ⊤), p.appTop.hom] t) =
      (1 : Γ(Z, ⊤)) ⊗ₜ[Γ(Y, ⊤), p.appTop.hom] v :=
    (ModuleCat.ExtendScalars.map_tmul p.appTop.hom μ.hom 1 t).trans
      (congrArg (fun x ↦ (1 : Γ(Z, ⊤)) ⊗ₜ[Γ(Y, ⊤), p.appTop.hom] x)
        (pullbackSectionsIso_hom_one_tmul f M s))
  refine (congrArg (fun x ↦ τ (ν.hom (P.map μ.hom x))) he).trans ?_
  refine (congrArg (fun x ↦ τ (ν.hom x)) hP).trans ?_
  have hν := pullbackSectionsIso_hom_one_tmul p ((pullback f).obj M) v
  refine (congrArg (fun x ↦ τ x) hν).trans ?_
  refine Eq.trans ?_ (pullbackSectionsIso_hom_one_tmul (p ≫ f) M s).symm
  -- Unfold `τ`, composition of isomorphisms and `sectionsFunctor.map` to
  -- evaluate on sections over ⊤. Here `pullbackCongr rfl` reduces to the identity
  -- isomorphism, so its component and composition with it reduce definitionally.
  change ((pullbackComp p f).hom.app M).app ⊤
      (p.pullbackSections ((pullback f).obj M) ⊤ (f.pullbackSections M ⊤ s)) = _
  have hcomp : ((pullbackComp p f).inv.app M).app ⊤ ((p ≫ f).pullbackSections M ⊤ s) =
      p.pullbackSections ((pullback f).obj M) ⊤ (f.pullbackSections M ⊤ s) :=
    f.pullbackSections_comp M ⊤ p s
  let κ := (sectionsFunctor ⊤).mapIso ((pullbackComp p f).app M)
  have hinv : κ.inv ((p ≫ f).pullbackSections M ⊤ s) =
      p.pullbackSections ((pullback f).obj M) ⊤ (f.pullbackSections M ⊤ s) := by
    simp only [κ, Functor.mapIso_inv, Iso.app_inv]
    exact (sectionsFunctor_map_hom_apply ⊤ ((pullbackComp p f).inv.app M) _).trans hcomp
  exact (congrArg (fun x ↦ κ.hom x) hinv.symm).trans (Iso.inv_hom_id_apply κ _)

/-- Over a triangle of affine schemes, a map between pulled back quasicoherent modules
factors through the intermediate scheme if its map on global sections is the scalar
extension of a map at that stage. The factorization uses the canonical comparison of
successive pullbacks with pullback along their composite. -/
theorem exists_pullback_factorization_of_sections
    (p : Z ⟶ Y) (f : Y ⟶ X) {q : Z ⟶ X} (h : p ≫ f = q)
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (α : (pullback q).obj M ⟶ (pullback q).obj N)
    (β : (ModuleCat.extendScalars f.appTop.hom).obj ((sectionsFunctor ⊤).obj M) ⟶
      (ModuleCat.extendScalars f.appTop.hom).obj ((sectionsFunctor ⊤).obj N))
    (hβ : (pullbackSectionsIso q M).hom ≫ (sectionsFunctor ⊤).map α ≫
        (pullbackSectionsIso q N).inv ≫ (ModuleCat.extendScalarsComp' f.appTop.hom p.appTop.hom
          q.appTop.hom (appTop_hom_eq_comp h)).hom.app ((sectionsFunctor ⊤).obj N) =
      (ModuleCat.extendScalarsComp' f.appTop.hom p.appTop.hom q.appTop.hom
        (appTop_hom_eq_comp h)).hom.app _ ≫ (ModuleCat.extendScalars p.appTop.hom).map β) :
    ∃ γ : (pullback f).obj M ⟶ (pullback f).obj N,
      (pullback p).map γ ≫ (pullbackComp p f ≪≫ pullbackCongr h).hom.app N =
        (pullbackComp p f ≪≫ pullbackCongr h).hom.app M ≫ α := by
  let GX := sectionsFunctor (⊤ : X.Opens)
  let GY := sectionsFunctor (⊤ : Y.Opens)
  let GZ := sectionsFunctor (⊤ : Z.Opens)
  let P := ModuleCat.extendScalars p.appTop.hom
  let F := ModuleCat.extendScalars f.appTop.hom
  let Q := ModuleCat.extendScalars q.appTop.hom
  let C : Q ≅ F ⋙ P := ModuleCat.extendScalarsComp' f.appTop.hom p.appTop.hom q.appTop.hom
    (appTop_hom_eq_comp h)
  -- View the comparison isomorphisms as arrows between values of the section functors.
  let s (L : X.Modules) [L.IsQuasicoherent] : F.obj (GX.obj L) ≅ GY.obj ((pullback f).obj L) :=
    pullbackSectionsIso f L
  let t (L : Y.Modules) [L.IsQuasicoherent] : P.obj (GY.obj L) ≅ GZ.obj ((pullback p).obj L) :=
    pullbackSectionsIso p L
  let u (L : X.Modules) [L.IsQuasicoherent] : Q.obj (GX.obj L) ≅ GZ.obj ((pullback q).obj L) :=
    pullbackSectionsIso q L
  let E := pullbackComp p f ≪≫ pullbackCongr h
  have hC (L : X.Modules) [L.IsQuasicoherent] :
      C.hom.app (GX.obj L) ≫ P.map (s L).hom ≫ (t ((pullback f).obj L)).hom ≫
        GZ.map (E.hom.app L) = (u L).hom := pullbackSectionsIso_comp p f h L
  obtain ⟨γ, hγ⟩ := (sectionsFunctor_map_top_bijective ((pullback f).obj M) ((pullback f).obj N)).2
    ((s M).inv ≫ β ≫ (s N).hom)
  have ht : P.map (GY.map γ) ≫ (t ((pullback f).obj N)).hom =
      (t ((pullback f).obj M)).hom ≫ GZ.map ((pullback p).map γ) :=
    pullbackSectionsIso_naturality p γ
  have hβ' : (u M).hom ≫ GZ.map α ≫ (u N).inv ≫ C.hom.app (GX.obj N) =
      C.hom.app (GX.obj M) ≫ P.map β := hβ
  refine ⟨γ, (sectionsFunctor_map_top_bijective _ _).injective ?_⟩
  -- Use the section functor and triangle isomorphism named in the comparison equations.
  change GZ.map (_ ≫ E.hom.app N) = GZ.map (E.hom.app M ≫ α)
  simp only [Functor.map_comp]
  rw [← cancel_epi (C.hom.app (GX.obj M) ≫ P.map (s M).hom ≫ (t ((pullback f).obj M)).hom)]
  have hb := congrArg (fun k ↦ k ≫ P.map (s N).hom ≫ (t ((pullback f).obj N)).hom ≫
    GZ.map (E.hom.app N)) hβ'
  simp only [Category.assoc] at hb ⊢
  rw [hC N, Iso.inv_hom_id, Category.comp_id] at hb
  rw [reassoc_of% hC M]
  rw [← reassoc_of% ht, hγ]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_assoc,
    CategoryTheory.Functor.map_comp_assoc]
  exact hb.symm

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

/-- For a closed immersion `i` and an affine open `U`, every section of `i^* M` over `i⁻¹ U` is
the pullback of a section of `M` over `U`, as `Γ(X, U) → Γ(Z, i⁻¹ U)` is surjective. -/
theorem pullbackSections_surjective_of_isClosedImmersion {X Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Surjective (i.pullbackSections M U) := by
  have hV := hU.preimage i
  let := (i.app U).hom.toAlgebra
  intro y
  obtain ⟨x, rfl⟩ := (i.pullbackSectionsEquiv M hU hV).surjective y
  obtain ⟨s, rfl⟩ :=
    TensorProduct.mk_surjective Γ(X, U) Γ(M, U) Γ(Z, i ⁻¹ᵁ U) (i.app_surjective U hU) x
  exact ⟨s, (i.pullbackSectionsEquiv_one_tmul M hU hV s).symm⟩

/-- Along a closed immersion `i` with ideal sheaf `I`, a section of a quasi-coherent `M` over an
affine open `U` pulls back to zero on `i⁻¹ U` exactly when it lies in `I(U) · Γ(M, U)`. -/
theorem ker_pullbackSections_of_isClosedImmersion {X Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens) :
    LinearMap.ker (i.pullbackSections M U) = i.ker.ideal U • ⊤ := by
  have hU : IsAffineOpen U.val := U.property
  have hV := hU.preimage i
  let := (i.app U).hom.toAlgebra
  -- `x ↦ 1 ⊗ x` has kernel `I(U) · Γ(M, U)`: `Γ(X, U) → Γ(Z, i⁻¹ U)` is onto with kernel `I(U)`.
  have h := TensorProduct.ker_mk_one_of_surjective (M := Γ(M, U)) (i.app_surjective U hU)
  rw [RingHom.algebraMap_toAlgebra, ← i.ker_apply U] at h
  ext s
  rw [← h, LinearMap.mem_ker, LinearMap.mem_ker,
    ← (i.pullbackSectionsEquiv M hU hV).symm.map_eq_zero_iff,
    i.pullbackSectionsEquiv_symm_pullbackSections, TensorProduct.mk_apply]
  -- Both sides are `1 ⊗ₜ s`; `Γ(X, U)` acts on `Γ(Z, i⁻¹ U)` via `RingHom.toAlgebra` on the left
  -- and via `Module.compHom` (the `ModuleCat.extendScalars` form of `pullbackSectionsEquiv`) on
  -- the right. Both are restriction of scalars along `i.app U`, so they agree by definition.
  exact Iff.rfl

/-- Over affine opens, a morphism out of a pulled-back module is bijective on sections if
it sends the pullback of the source basis section to the target basis section. -/
theorem bijective_app_of_pullback_basis {X Y : Scheme.{u}} (g : X ⟶ Y) {U : Y.Opens}
    {M : Y.Modules} [M.IsQuasicoherent] {N : X.Modules}
    (φ : (Scheme.Modules.pullback g).obj M ⟶ N)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (g ⁻¹ᵁ U))
    (eM : Γ(Y, U) ≃ₗ[Γ(Y, U)] Γ(M, U))
    (eN : Γ(X, g ⁻¹ᵁ U) ≃ₗ[Γ(X, g ⁻¹ᵁ U)] Γ(N, g ⁻¹ᵁ U))
    (hφ : φ.app (g ⁻¹ᵁ U) (g.pullbackSections M U (eM 1)) = eN 1) :
    Function.Bijective (φ.app (g ⁻¹ᵁ U)) := by
  let p := g.pullbackSections M U (eM 1)
  have hs : Submodule.span Γ(Y, U) {eM 1} = ⊤ :=
    eq_top_iff.mpr fun m _ ↦ Submodule.mem_span_singleton.mpr ⟨eM.symm m, by
      rw [← eM.map_smul, smul_eq_mul, mul_one, eM.apply_symm_apply]⟩
  have hspan := g.span_singleton_pullbackSections_eq_top M hU hV hs
  have hp (x : Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ U)) :
      ∃ b : Γ(X, g ⁻¹ᵁ U), x = b • p := by
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := x))
    exact ⟨b, hb.symm⟩
  have he (b : Γ(X, g ⁻¹ᵁ U)) : φ.app (g ⁻¹ᵁ U) (b • p) = eN b := by
    rw [Scheme.Modules.Hom.app_smul, hφ, ← eN.map_smul, smul_eq_mul, mul_one]
  refine ⟨fun x x' h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := hp x
    obtain ⟨b', rfl⟩ := hp x'
    rw [he, he] at h
    rw [eN.injective h]
  · obtain ⟨b, rfl⟩ := eN.surjective y
    exact ⟨b • p, he b⟩

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
  (g : Y ⟶ X) (M : X.Modules) (U : X.Opens)
/-- Pullback of sections is linear over the original base in a commuting square over
`Spec S ⟶ Spec R`. The module structures and scalar towers are caller parameters, so this
also preserves the usual actions on global sections when `U = ⊤`. -/
def pullbackSectionsBaseLinear
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module R Γ(M, U)] [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [Module R Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R Γ(X, U) Γ(M, U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U)],
      Γ(M, U) →ₗ[R] Γ((pullback g).obj M, g ⁻¹ᵁ U) := by
  let : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  intro _ _ _ _ _ _
  let : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra R Γ(Y, g ⁻¹ᵁ U) :=
    ((g.app U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
  have := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U C
  have := IsScalarTower.to₁₃₄ R S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)
  exact
    { toFun := g.pullbackSections M U
      map_add' := map_add _
      map_smul' r s := by
        rw [← IsScalarTower.algebraMap_smul Γ(X, U) r s, map_smulₛₗ]
        have hr : (g.app U).hom (algebraMap R Γ(X, U) r) =
            algebraMap R Γ(Y, g ⁻¹ᵁ U) r := rfl
        rw [hr, IsScalarTower.algebraMap_smul Γ(Y, g ⁻¹ᵁ U), RingHom.id_apply] }
/-- The base-linear pullback has the same values as the canonical semilinear section map. -/
@[simp]
lemma pullbackSectionsBaseLinear_apply
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module R Γ(M, U)] [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [Module R Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R Γ(X, U) Γ(M, U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U)],
      ∀ s : Γ(M, U), g.pullbackSectionsBaseLinear M U C s = g.pullbackSections M U s := by
  intro _ _ _ _ _ _ s
  rfl

/-- Pullback along a structure morphism respects the base-ring action on global sections. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.pullbackSectionsLE_ΓSpecIso_inv_smul
    {A : Type u} [CommRing A] {Z : Scheme.{u}} [Z.Over (Spec (.of A))]
    (F : (Spec (.of A)).Modules) (r : A) (s : Γ(F, ⊤)) :
    (Z ↘ Spec (.of A)).pullbackSectionsLE F ⊤ ⊤ (Z ↘ Spec (.of A)).preimage_top.ge
        ((Scheme.ΓSpecIso (.of A)).inv r • s) =
      r • (Z ↘ Spec (.of A)).pullbackSectionsLE F ⊤ ⊤ (Z ↘ Spec (.of A)).preimage_top.ge s := by
  rw [map_smulₛₗ, base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]

/-- Affine base change of quasicoherent sections over the original base ring. No flatness,
finiteness, or Noetherian hypothesis is needed. Caller-supplied module structures are retained. -/
theorem isBaseChange_pullbackSections [M.IsQuasicoherent]
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (hU : IsAffineOpen U) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module R Γ(M, U)] [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [Module R Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R Γ(X, U) Γ(M, U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U)],
      IsBaseChange S (g.pullbackSectionsBaseLinear M U H.toCommSq) := by
  let : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  intro _ _ _ _ _ _
  let : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra R Γ(Y, g ⁻¹ᵁ U) :=
    ((g.app U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
  have := IsScalarTower.to₁₃₄ R S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)
  have : Algebra.IsPushout R S Γ(X, U) Γ(Y, g ⁻¹ᵁ U) :=
    Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  let e : Γ(Y, g ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(Y, g ⁻¹ᵁ U)]
      Γ((pullback g).obj M, g ⁻¹ᵁ U) := g.pullbackSectionsEquiv M hU (hU.preimage g)
  refine IsBaseChange.of_equiv
    ((Algebra.IsPushout.cancelBaseChange R S Γ(X, U) Γ(Y, g ⁻¹ᵁ U) Γ(M, U)).symm.trans
      (e.restrictScalars S)) ?_
  intro s
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]
  exact g.pullbackSectionsEquiv_one_tmul M hU (hU.preimage g) s
/-- **Flat sections stay flat after base change.** If the sections of a quasi-coherent sheaf `M`
over an affine open `U` of `X` form a flat `R`-module, then for every base change `Y = X ×_R S`
along a ring map `R → S`, the sections of the pullback `g^* M` over `g⁻¹ U` form a flat
`S`-module, being the base change `S ⊗_R Γ(M, U)`. -/
theorem flat_sectionsBase_pullback [M.IsQuasicoherent]
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (hU : IsAffineOpen U)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))] :
    Module.Flat S (((sectionsBasePresheafFunctor S).obj ((pullback g).obj M)).obj
      (op (g ⁻¹ᵁ U))) := by
  -- The actions of `R` on sections over `U`, and of `S` and `R` on sections over `g⁻¹ U`, as in
  -- `isBaseChange_pullbackSections`.
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let : Module R Γ(M, U) := sectionsBaseModule R M U
  have : IsScalarTower R Γ(X, U) Γ(M, U) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  let : Module S Γ((pullback g).obj M, g ⁻¹ᵁ U) :=
    sectionsBaseModule S ((pullback g).obj M) (g ⁻¹ᵁ U)
  have : IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R Γ((pullback g).obj M, g ⁻¹ᵁ U) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U) := .of_algebraMap_smul fun _ _ ↦ rfl
  -- The object of `sectionsBasePresheafFunctor R` over `U` is `ModuleCat.of R Γ(M, U)` for the
  -- action `sectionsBaseModule R M U`, so its flatness is that of `Γ(M, U)` by definition; the
  -- same holds for the conclusion over `g⁻¹ U`.
  have : Module.Flat R Γ(M, U) :=
    ‹Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))›
  exact Module.Flat.of_linearEquiv (g.isBaseChange_pullbackSections M U H hU).equiv.symm
end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
  (g : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

/-- On a finite family of affine opens, the product of the pullbacks of sections is a base change
from `R` to `S`, for the actions of the base rings through functions. -/
private lemma isBaseChange_pi_pullbackSectionsBaseLinear {ι : Type*} [Finite ι] (V : ι → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) :
    letI := fun i ↦ sectionsBaseModule R M (V i)
    letI := fun i ↦ sectionsBaseModule S ((pullback g).obj M) (g ⁻¹ᵁ V i)
    letI : ∀ i, Module R Γ((pullback g).obj M, g ⁻¹ᵁ V i) :=
      fun _ ↦ Module.compHom _ (algebraMap R S)
    haveI : ∀ i, IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ V i) :=
      fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
    letI : ∀ i, Algebra R Γ(X, V i) :=
      fun i ↦ ((X.baseRingToStructurePresheaf R).app (op (V i))).hom.toAlgebra
    letI : ∀ i, Algebra S Γ(Y, g ⁻¹ᵁ V i) :=
      fun i ↦ ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ V i))).hom.toAlgebra
    haveI : ∀ i, IsScalarTower R Γ(X, V i) Γ(M, V i) :=
      fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
    haveI : ∀ i, IsScalarTower S Γ(Y, g ⁻¹ᵁ V i) Γ((pullback g).obj M, g ⁻¹ᵁ V i) :=
      fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange S (LinearMap.pi fun i ↦
      g.pullbackSectionsBaseLinear M (V i) H.toCommSq ∘ₗ LinearMap.proj i) := by
  let := fun i ↦ sectionsBaseModule R M (V i)
  let := fun i ↦ sectionsBaseModule S ((pullback g).obj M) (g ⁻¹ᵁ V i)
  let : ∀ i, Module R Γ((pullback g).obj M, g ⁻¹ᵁ V i) :=
    fun _ ↦ Module.compHom _ (algebraMap R S)
  have : ∀ i, IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ V i) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  let : ∀ i, Algebra R Γ(X, V i) :=
    fun i ↦ ((X.baseRingToStructurePresheaf R).app (op (V i))).hom.toAlgebra
  let : ∀ i, Algebra S Γ(Y, g ⁻¹ᵁ V i) :=
    fun i ↦ ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ V i))).hom.toAlgebra
  have : ∀ i, IsScalarTower R Γ(X, V i) Γ(M, V i) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ i, IsScalarTower S Γ(Y, g ⁻¹ᵁ V i) Γ((pullback g).obj M, g ⁻¹ᵁ V i) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  exact IsBaseChange.pi _ fun i ↦ g.isBaseChange_pullbackSections M (V i) H (hV i)

/-- **Flat base change of sections over a quasi-compact open is injective.** Let `X` be a scheme
over `R`, let `R → S` be flat and let `Y = X ×_R S` with projection `g : Y ⟶ X`. For a
quasi-coherent sheaf `M` on `X` and a quasi-compact open `U` of `X`, the map
`S ⊗[R] Γ(U, M) → Γ(g⁻¹ U, g^* M)`, `s ⊗ m ↦ s • g^* m`, is injective. -/
theorem liftBaseChange_pullbackSectionsBaseLinear_injective [Module.Flat R S] {U : X.Opens}
    (hU : IsCompact (U : Set X)) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module R Γ(M, U)] [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [Module R Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R Γ(X, U) Γ(M, U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U)],
      Function.Injective ((g.pullbackSectionsBaseLinear M U H.toCommSq).liftBaseChange S) := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  intro _ _ _ _ _ _
  -- Cover `U` by finitely many affine opens `V i`.
  obtain ⟨s, hs, hsU⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  have := hs.to_subtype
  let V : s → X.Opens := fun i ↦ i.val
  have hVU (i : s) : V i ≤ U := hsU ▸ le_biSup (fun j : X.affineOpens ↦ (j : X.Opens)) i.property
  have hUV : U ≤ ⨆ i, V i := by rw [hsU, iSup_subtype']
  let := fun i ↦ sectionsBaseModule R M (V i)
  let := fun i ↦ sectionsBaseModule S ((pullback g).obj M) (g ⁻¹ᵁ V i)
  let : ∀ i, Module R Γ((pullback g).obj M, g ⁻¹ᵁ V i) :=
    fun _ ↦ Module.compHom _ (algebraMap R S)
  have : ∀ i, IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ V i) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  -- Restriction to the cover is injective, and the pullback of sections on the cover is a base
  -- change.
  refine LinearMap.liftBaseChange_injective_of_isBaseChange S
    (f := sectionsRestrictPiBaseLinear R M V hVU)
    (f' := sectionsRestrictPiBaseLinear S ((pullback g).obj M) (fun i ↦ g ⁻¹ᵁ V i)
      fun i ↦ g.preimage_mono (hVU i)) ?_
    (isBaseChange_pi_pullbackSectionsBaseLinear g M H V fun i ↦ i.val.property)
    (sectionsRestrictPiBaseLinear_injective R M V hVU hUV)
  ext x i
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.coe_proj, Function.eval,
    LinearMap.restrictScalars_apply, sectionsRestrictPiBaseLinear_apply,
    pullbackSectionsBaseLinear_apply]
  exact (g.pullbackSections_restrict M U (homOfLE (hVU i)) x).symm

/-- Flat base change of sections over an open `U` covered by finitely many affine opens `V i`,
given quasi-compact opens `W' p ≤ V (a p) ⊓ V (b p)` containing all pairwise intersections. -/
private lemma isBaseChange_pullbackSectionsBaseLinear_of_cover [Module.Flat R S] {U : X.Opens}
    {ι κ : Type u} [Finite ι] [Finite κ] (V : ι → X.Opens) (hV : ∀ i, IsAffineOpen (V i))
    (hVU : ∀ i, V i ≤ U) (hUV : U ≤ ⨆ i, V i) (W' : κ → X.Opens) (a b : κ → ι)
    (ha : ∀ p, W' p ≤ V (a p)) (hb : ∀ p, W' p ≤ V (b p))
    (hab : ∀ i j, ∃ p, a p = i ∧ b p = j ∧ V i ⊓ V j ≤ W' p)
    (hW' : ∀ p, IsCompact (W' p : Set X)) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module R Γ(M, U)] [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [Module R Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R Γ(X, U) Γ(M, U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U)],
      IsBaseChange S (g.pullbackSectionsBaseLinear M U H.toCommSq) := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
  intro _ _ _ _ _ _
  have hUV' : g ⁻¹ᵁ U ≤ ⨆ i, g ⁻¹ᵁ V i :=
    (g.preimage_mono hUV).trans_eq (Scheme.Hom.preimage_iSup _ _)
  have hab' (i j : ι) : ∃ p, a p = i ∧ b p = j ∧ g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j ≤ g ⁻¹ᵁ W' p :=
    (hab i j).imp fun _ ⟨hpa, hpb, hp⟩ ↦ ⟨hpa, hpb, g.preimage_mono hp⟩
  let N := (pullback g).obj M
  let := fun i ↦ sectionsBaseModule R M (V i)
  let := fun i ↦ sectionsBaseModule S N (g ⁻¹ᵁ V i)
  let : ∀ i, Module R Γ(N, g ⁻¹ᵁ V i) := fun _ ↦ Module.compHom _ (algebraMap R S)
  have : ∀ i, IsScalarTower R S Γ(N, g ⁻¹ᵁ V i) := fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  let := fun p ↦ sectionsBaseModule R M (W' p)
  let := fun p ↦ sectionsBaseModule S N (g ⁻¹ᵁ W' p)
  let : ∀ p, Module R Γ(N, g ⁻¹ᵁ W' p) := fun _ ↦ Module.compHom _ (algebraMap R S)
  have : ∀ p, IsScalarTower R S Γ(N, g ⁻¹ᵁ W' p) := fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  let : ∀ p, Algebra R Γ(X, W' p) :=
    fun p ↦ ((X.baseRingToStructurePresheaf R).app (op (W' p))).hom.toAlgebra
  let : ∀ p, Algebra S Γ(Y, g ⁻¹ᵁ W' p) :=
    fun p ↦ ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W' p))).hom.toAlgebra
  have : ∀ p, IsScalarTower R Γ(X, W' p) Γ(M, W' p) := fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ p, IsScalarTower S Γ(Y, g ⁻¹ᵁ W' p) Γ(N, g ⁻¹ᵁ W' p) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  -- Compare the two kernels of the differences of restrictions to the `W' p`.
  refine IsBaseChange.of_left_exact_of_injective S
    (h₃ := LinearMap.pi fun p ↦ g.pullbackSectionsBaseLinear M (W' p) H.toCommSq ∘ₗ
      LinearMap.proj p)
    (f := sectionsRestrictPiBaseLinear R M V hVU) (g := sectionsDiffPiBaseLinear R M V W' a b ha hb)
    (f' := sectionsRestrictPiBaseLinear S N (fun i ↦ g ⁻¹ᵁ V i) fun i ↦ g.preimage_mono (hVU i))
    (g' := sectionsDiffPiBaseLinear S N (fun i ↦ g ⁻¹ᵁ V i) (fun p ↦ g ⁻¹ᵁ W' p) a b
      (fun p ↦ g.preimage_mono (ha p)) fun p ↦ g.preimage_mono (hb p)) ?_ ?_
    (isBaseChange_pi_pullbackSectionsBaseLinear g M H V hV)
    ((LinearMap.liftBaseChange_pi_injective_iff S _).mpr fun p ↦
      liftBaseChange_pullbackSectionsBaseLinear_injective g M H (hW' p))
    (exact_sectionsRestrictPiBaseLinear R M V W' a b ha hb hVU hUV hab)
    (sectionsRestrictPiBaseLinear_injective R M V hVU hUV)
    (exact_sectionsRestrictPiBaseLinear S N _ _ a b _ _ _ hUV' hab')
    (sectionsRestrictPiBaseLinear_injective S N _ _ hUV')
  · ext x i
    simpa using (g.pullbackSections_restrict M U (homOfLE (hVU i)) x).symm
  · ext x p
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.coe_proj, Function.eval,
      LinearMap.restrictScalars_apply, sectionsDiffPiBaseLinear_apply,
      pullbackSectionsBaseLinear_apply, map_sub]
    rw [← g.pullbackSections_restrict M (V (a p)) (homOfLE (ha p)),
      ← g.pullbackSections_restrict M (V (b p)) (homOfLE (hb p))]
    -- `(Opens.map g.base).map (homOfLE _)` is an inclusion of opens; such morphisms are unique.
    rfl

/-- **Flat base change of sections over a quasi-compact quasi-separated open.** Let `X` be a scheme
over `R`, let `R → S` be flat and let `Y = X ×_R S` with projection `g : Y ⟶ X`. For a
quasi-coherent sheaf `M` on `X` and a quasi-compact quasi-separated open `U` of `X`, pulling back
sections exhibits `Γ(g⁻¹ U, g^* M)` as the base change `S ⊗[R] Γ(U, M)`. -/
theorem isBaseChange_pullbackSections_of_isQuasiSeparated [Module.Flat R S] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ U) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U))).hom.toAlgebra
    ∀ [Module R Γ(M, U)] [Module S Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [Module R Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R Γ(X, U) Γ(M, U)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ U) Γ((pullback g).obj M, g ⁻¹ᵁ U)]
      [IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ U)],
      IsBaseChange S (g.pullbackSectionsBaseLinear M U H.toCommSq) := by
  intro _ _ _ _ _ _
  -- Cover `U` by finitely many affine opens; their pairwise intersections are quasi-compact.
  obtain ⟨s, hs, hsU⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  have := hs.to_subtype
  have hVU (i : s) : (i.val : X.Opens) ≤ U :=
    hsU ▸ le_biSup (fun j : X.affineOpens ↦ (j : X.Opens)) i.property
  exact isBaseChange_pullbackSectionsBaseLinear_of_cover g M H (fun i : s ↦ i.val)
      (fun i ↦ i.val.property)
    hVU (by rw [hsU, iSup_subtype']) (fun p : s × s ↦ p.1.val ⊓ p.2.val) Prod.fst Prod.snd
    (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right) (fun i j ↦ ⟨(i, j), rfl, rfl, le_rfl⟩)
    fun p ↦ hU' _ _ (hVU p.1) p.1.val.val.isOpen p.1.val.property.isCompact
        (hVU p.2) p.2.val.val.isOpen
      p.2.val.property.isCompact

/-- **Base change of global sections.** Let `Y = X ×_R S` with projection `g : Y ⟶ X`. For a
quasi-coherent sheaf `M` on `X`, pulling back global sections exhibits the global sections of
`g^* M` as the base change `S ⊗[R] Γ(X, M)`, when `X` is affine, or when `X` is quasi-compact and
quasi-separated and `R → S` is flat. -/
private theorem isBaseChange_pullbackSections_top
    (hX : IsAffine X ∨ (Module.Flat R S ∧ CompactSpace X ∧ QuasiSeparatedSpace X)) :
    letI : Algebra R Γ(X, ⊤) :=
      ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ ⊤) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
    ∀ [Module R Γ(M, ⊤)] [Module S Γ((pullback g).obj M, g ⁻¹ᵁ ⊤)]
      [Module R Γ((pullback g).obj M, g ⁻¹ᵁ ⊤)]
      [IsScalarTower R Γ(X, ⊤) Γ(M, ⊤)]
      [IsScalarTower S Γ(Y, g ⁻¹ᵁ ⊤) Γ((pullback g).obj M, g ⁻¹ᵁ ⊤)]
      [IsScalarTower R S Γ((pullback g).obj M, g ⁻¹ᵁ ⊤)],
      IsBaseChange S (g.pullbackSectionsBaseLinear M ⊤ H.toCommSq) := by
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra S Γ(Y, g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  intro _ _ _ _ _ _
  rcases hX with hX | ⟨_, _, _⟩
  · exact g.isBaseChange_pullbackSections M ⊤ H (isAffineOpen_top X)
  · exact g.isBaseChange_pullbackSections_of_isQuasiSeparated M H
      (by simpa using isCompact_univ (X := X)) (by simpa using isQuasiSeparated_univ (X := X))

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S}

/-- Pulling back sections along `g'` in a commutative square
`g' ≫ f = f' ≫ g` (with `g' : X' ⟶ X`, `f : X ⟶ S`, `f' : X' ⟶ S'`, `g : S' ⟶ S`), from an open
`UX` lying over an open `W` of `S` to an open `UY ⊆ g'⁻¹ UX` lying over an open `W' ⊆ g⁻¹ W` of
`S'`, as a map linear over `Γ(S, W)`. Here `Γ(S, W)` acts on `Γ(S', W')`, `Γ(X, UX)` and
`Γ(X', UY)` through `g.appLE`, `f.appLE` and `f'.appLE`; the module structures on the sections are
caller parameters compatible with these. -/
def pullbackSectionsLEBaseLinear (g' : X' ⟶ X) (M : X.Modules) (w : CommSq g' f' f g)
    {W : S.Opens} {W' : S'.Opens} (h : W' ≤ g ⁻¹ᵁ W) {UX : X.Opens} (eX : UX ≤ f ⁻¹ᵁ W)
    {UY : X'.Opens} (eY : UY ≤ g' ⁻¹ᵁ UX) (eY' : UY ≤ f' ⁻¹ᵁ W') :
    letI : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
    letI : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
    letI : Algebra Γ(S', W') Γ(X', UY) := (f'.appLE W' UY eY').hom.toAlgebra
    ∀ [Module Γ(S, W) Γ(M, UX)] [Module Γ(S', W') Γ((pullback g').obj M, UY)]
      [Module Γ(S, W) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(X, UX) Γ(M, UX)]
      [IsScalarTower Γ(S', W') Γ(X', UY) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj M, UY)],
      Γ(M, UX) →ₗ[Γ(S, W)] Γ((pullback g').obj M, UY) := by
  letI : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
  letI : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
  letI : Algebra Γ(S', W') Γ(X', UY) := (f'.appLE W' UY eY').hom.toAlgebra
  intro _ _ _ _ _ _
  refine
    { toFun := g'.pullbackSectionsLE M UX UY eY
      map_add' := map_add _
      map_smul' r s := ?_ }
  -- Both ring maps `Γ(S, W) ⟶ Γ(X', UY)` are `appLE` of the common composite of the square.
  have hr : (g'.appLE UX UY eY) ((f.appLE W UX eX) r) =
      (f'.appLE W' UY eY') (g.appLE W W' h r) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    simp only [w.w]
  rw [← IsScalarTower.algebraMap_smul Γ(X, UX) r s, map_smulₛₗ, RingHom.id_apply,
    ← IsScalarTower.algebraMap_smul Γ(S', W') r (g'.pullbackSectionsLE M UX UY eY s),
    ← IsScalarTower.algebraMap_smul Γ(X', UY) (algebraMap Γ(S, W) Γ(S', W') r)]
  exact congrArg (· • g'.pullbackSectionsLE M UX UY eY s) hr

/-- The base-linear pullback of sections has the values of `Scheme.Hom.pullbackSectionsLE`. -/
@[simp]
lemma pullbackSectionsLEBaseLinear_apply (g' : X' ⟶ X) (M : X.Modules) (w : CommSq g' f' f g)
    {W : S.Opens} {W' : S'.Opens} (h : W' ≤ g ⁻¹ᵁ W) {UX : X.Opens} (eX : UX ≤ f ⁻¹ᵁ W)
    {UY : X'.Opens} (eY : UY ≤ g' ⁻¹ᵁ UX) (eY' : UY ≤ f' ⁻¹ᵁ W') :
    letI : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
    letI : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
    letI : Algebra Γ(S', W') Γ(X', UY) := (f'.appLE W' UY eY').hom.toAlgebra
    ∀ [Module Γ(S, W) Γ(M, UX)] [Module Γ(S', W') Γ((pullback g').obj M, UY)]
      [Module Γ(S, W) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(X, UX) Γ(M, UX)]
      [IsScalarTower Γ(S', W') Γ(X', UY) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj M, UY)] (s : Γ(M, UX)),
      pullbackSectionsLEBaseLinear g' M w h eX eY eY' s = g'.pullbackSectionsLE M UX UY eY s := by
  intro _ _ _ _ _ _ s
  rfl

/-- Pulling sections back along the inclusion of the open subscheme `UX` identifies the sections
of `M` over `UX` with the global sections of the pullback to `UX`, linearly over `Γ(S, W)`. -/
private lemma exists_linearEquiv_pullbackSectionsLE_ι (M : X.Modules) {W : S.Opens}
    (hW : IsAffineOpen W) {UX : X.Opens} (eX : UX ≤ f ⁻¹ᵁ W) :
    letI : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
    letI : UX.toScheme.Over (Spec (.of Γ(S, W))) := ⟨f.resLE W UX eX ≫ hW.isoSpec.hom⟩
    letI : Algebra Γ(S, W) Γ(UX.toScheme, ⊤) :=
      ((UX.toScheme.baseRingToStructurePresheaf Γ(S, W)).app (op ⊤)).hom.toAlgebra
    ∀ [Module Γ(S, W) Γ(M, UX)] [Module Γ(S, W) Γ((pullback UX.ι).obj M, ⊤)]
      [IsScalarTower Γ(S, W) Γ(X, UX) Γ(M, UX)]
      [IsScalarTower Γ(S, W) Γ(UX.toScheme, ⊤) Γ((pullback UX.ι).obj M, ⊤)],
      ∃ e : Γ(M, UX) ≃ₗ[Γ(S, W)] Γ((pullback UX.ι).obj M, ⊤),
        ∀ s, e s = UX.ι.pullbackSectionsLE M UX ⊤ (by simp) s := by
  let : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
  let : UX.toScheme.Over (Spec (.of Γ(S, W))) := ⟨f.resLE W UX eX ≫ hW.isoSpec.hom⟩
  let : Algebra Γ(S, W) Γ(UX.toScheme, ⊤) :=
    ((UX.toScheme.baseRingToStructurePresheaf Γ(S, W)).app (op ⊤)).hom.toAlgebra
  intro _ _ _ _
  refine ⟨LinearEquiv.ofBijective
    { toFun := UX.ι.pullbackSectionsLE M UX ⊤ (by simp)
      map_add' := map_add _
      map_smul' r m := by
        rw [← IsScalarTower.algebraMap_smul Γ(X, UX) r m, map_smulₛₗ, RingHom.id_apply,
          ← IsScalarTower.algebraMap_smul Γ(UX.toScheme, ⊤) r,
          algebraMap_baseRingToStructurePresheaf_eq_appLE f hW UX eX ⊤ r,
          RingHom.algebraMap_toAlgebra] }
    (Scheme.Modules.bijective_pullbackSectionsLE_ι M UX ⊤ rfl), fun _ ↦ rfl⟩

/-- Pulling sections back along the inclusions of the open subschemes `UX` and `UY` identifies the
sections of `g'^* M` over `UY` with the global sections of the pullback of the pullback of `M` to
`UX` along `UY ⟶ UX`, linearly over `Γ(S', W')`. -/
private lemma exists_linearEquiv_pullbackSectionsLE_pullback (g' : X' ⟶ X) (M : X.Modules)
    {W' : S'.Opens} (hW' : IsAffineOpen W') {UX : X.Opens} {UY : X'.Opens}
    (eY : UY ≤ g' ⁻¹ᵁ UX) (eY' : UY ≤ f' ⁻¹ᵁ W') :
    letI : Algebra Γ(S', W') Γ(X', UY) := (f'.appLE W' UY eY').hom.toAlgebra
    letI : UY.toScheme.Over (Spec (.of Γ(S', W'))) := ⟨f'.resLE W' UY eY' ≫ hW'.isoSpec.hom⟩
    letI : Algebra Γ(S', W') Γ(UY.toScheme, g'.resLE UX UY eY ⁻¹ᵁ ⊤) :=
      ((UY.toScheme.baseRingToStructurePresheaf Γ(S', W')).app
        (op (g'.resLE UX UY eY ⁻¹ᵁ ⊤))).hom.toAlgebra
    ∀ [Module Γ(S', W') Γ((pullback g').obj M, UY)]
      [Module Γ(S', W') Γ((pullback (g'.resLE UX UY eY)).obj ((pullback UX.ι).obj M),
        g'.resLE UX UY eY ⁻¹ᵁ ⊤)]
      [IsScalarTower Γ(S', W') Γ(X', UY) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S', W') Γ(UY.toScheme, g'.resLE UX UY eY ⁻¹ᵁ ⊤)
        Γ((pullback (g'.resLE UX UY eY)).obj ((pullback UX.ι).obj M), g'.resLE UX UY eY ⁻¹ᵁ ⊤)],
      ∃ e : Γ((pullback g').obj M, UY) ≃ₗ[Γ(S', W')]
          Γ((pullback (g'.resLE UX UY eY)).obj ((pullback UX.ι).obj M), g'.resLE UX UY eY ⁻¹ᵁ ⊤),
        ∀ x, e x = ((pullbackComp (g'.resLE UX UY eY) UX.ι).inv.app M).app
          (g'.resLE UX UY eY ⁻¹ᵁ ⊤)
          (((pullbackCongr (g'.resLE_comp_ι eY).symm).hom.app M).app (g'.resLE UX UY eY ⁻¹ᵁ ⊤)
            (((pullbackComp UY.ι g').hom.app M).app (g'.resLE UX UY eY ⁻¹ᵁ ⊤)
              (UY.ι.pullbackSectionsLE ((pullback g').obj M) UY (g'.resLE UX UY eY ⁻¹ᵁ ⊤)
                ((Scheme.Hom.preimage_top _).trans_le (by simp)) x))) := by
  let : Algebra Γ(S', W') Γ(X', UY) := (f'.appLE W' UY eY').hom.toAlgebra
  let : UY.toScheme.Over (Spec (.of Γ(S', W'))) := ⟨f'.resLE W' UY eY' ≫ hW'.isoSpec.hom⟩
  let : Algebra Γ(S', W') Γ(UY.toScheme, g'.resLE UX UY eY ⁻¹ᵁ ⊤) :=
    ((UY.toScheme.baseRingToStructurePresheaf Γ(S', W')).app
      (op (g'.resLE UX UY eY ⁻¹ᵁ ⊤))).hom.toAlgebra
  intro _ _ _ _
  let g₀ := g'.resLE UX UY eY
  let T := g₀ ⁻¹ᵁ ⊤
  have hc : UY.ι ≫ g' = g₀ ≫ UX.ι := (g'.resLE_comp_ι eY).symm
  let e₀ : Γ((pullback g').obj M, UY) →+ Γ((pullback g₀).obj ((pullback UX.ι).obj M), T) :=
    (((pullbackComp g₀ UX.ι).inv.app M).app T).hom.comp
      ((((pullbackCongr hc).hom.app M).app T).hom.comp
        ((((pullbackComp UY.ι g').hom.app M).app T).hom.comp
          (UY.ι.pullbackSectionsLE ((pullback g').obj M) UY T (by simp)).toAddMonoidHom))
  have he₀ : Function.Bijective e₀ :=
    (ConcreteCategory.bijective_of_isIso (((pullbackComp g₀ UX.ι).inv.app M).app T)).comp
      ((ConcreteCategory.bijective_of_isIso (((pullbackCongr hc).hom.app M).app T)).comp
        ((ConcreteCategory.bijective_of_isIso (((pullbackComp UY.ι g').hom.app M).app T)).comp
          (Scheme.Modules.bijective_pullbackSectionsLE_ι ((pullback g').obj M) UY T
            (Scheme.Hom.preimage_top _))))
  refine ⟨LinearEquiv.ofBijective
    { toFun := e₀
      map_add' := map_add e₀
      map_smul' a x := by
        simp only [e₀, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe]
        rw [← IsScalarTower.algebraMap_smul Γ(X', UY) a x, map_smulₛₗ, Hom.app_smul, Hom.app_smul,
          Hom.app_smul, RingHom.id_apply, ← IsScalarTower.algebraMap_smul Γ(UY.toScheme, T) a,
          algebraMap_baseRingToStructurePresheaf_eq_appLE f' hW' UY eY' T a,
          RingHom.algebraMap_toAlgebra] }
    he₀, fun _ ↦ rfl⟩

/-- Base change of sections over affine opens of the bases, either for an affine open `UX`, or for
a quasi-compact quasi-separated `UX` and flat `g`. The square restricts to a cartesian square of
open subschemes `UY ⟶ UX` over `W' ⟶ W`, that is over `Spec Γ(S', W') ⟶ Spec Γ(S, W)`, and pulling
back sections along the inclusions of `UX` and `UY` identifies the claim with the base change of
global sections there (`Scheme.Hom.isBaseChange_pullbackSections` and
`Scheme.Hom.isBaseChange_pullbackSections_of_isQuasiSeparated`). -/
private lemma isBaseChange_pullbackSectionsLEBaseLinear_aux (g' : X' ⟶ X) (M : X.Modules)
    [M.IsQuasicoherent] (H : IsPullback g' f' f g) {W : S.Opens} (hW : IsAffineOpen W)
    {W' : S'.Opens} (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W) {UX : X.Opens}
    (eX : UX ≤ f ⁻¹ᵁ W) (hUX : IsAffineOpen UX ∨
      (Flat g ∧ IsCompact (UX : Set X) ∧ IsQuasiSeparated (UX : Set X)))
    {UY : X'.Opens} (hUY : UY = g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ W') :
    letI : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
    letI : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
    letI : Algebra Γ(S', W') Γ(X', UY) :=
      (f'.appLE W' UY (hUY.le.trans inf_le_right)).hom.toAlgebra
    ∀ [Module Γ(S, W) Γ(M, UX)] [Module Γ(S', W') Γ((pullback g').obj M, UY)]
      [Module Γ(S, W) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(X, UX) Γ(M, UX)]
      [IsScalarTower Γ(S', W') Γ(X', UY) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj M, UY)],
      IsBaseChange Γ(S', W') (pullbackSectionsLEBaseLinear g' M H.toCommSq h eX
        (hUY.le.trans inf_le_left) (hUY.le.trans inf_le_right)) := by
  have eY : UY ≤ g' ⁻¹ᵁ UX := hUY.le.trans inf_le_left
  have eY' : UY ≤ f' ⁻¹ᵁ W' := hUY.le.trans inf_le_right
  let : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
  let : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
  let : Algebra Γ(S', W') Γ(X', UY) := (f'.appLE W' UY eY').hom.toAlgebra
  intro _ _ _ _ _ _
  -- Outline: restrict the square to the open subschemes `UY ⟶ UX` over `W' ⟶ W`, a cartesian
  -- square over `Spec Γ(S', W') ⟶ Spec Γ(S, W)`; apply the global base change theorem to the
  -- pullback `M₀` of `M` to `UX`; transport it along the identifications `eM` and `eN` of
  -- sections over `UX` and `UY` with global sections of the open subschemes.
  -- The restriction of the square to `UY ⟶ UX` over `W' ⟶ W`, as a square over
  -- `Spec Γ(S', W') ⟶ Spec Γ(S, W)`.
  let g₀ : UY.toScheme ⟶ UX.toScheme := g'.resLE UX UY eY
  let : UX.toScheme.Over (Spec (.of Γ(S, W))) := ⟨f.resLE W UX eX ≫ hW.isoSpec.hom⟩
  let : UY.toScheme.Over (Spec (.of Γ(S', W'))) := ⟨f'.resLE W' UY eY' ≫ hW'.isoSpec.hom⟩
  have H₀ : IsPullback g₀ (UY.toScheme ↘ Spec (.of Γ(S', W')))
      (UX.toScheme ↘ Spec (.of Γ(S, W)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W) Γ(S', W')))) :=
    (Scheme.Hom.isPullback_resLE H h eX hUY).paste_vert
      (IsPullback.of_vert_isIso ⟨(Scheme.Opens.toSpecΓ_SpecMap_appLE g W W' h).symm⟩)
  -- The pullback of `M` to `UX` and the base change of its global sections.
  let R := Γ(S, W)
  let A := Γ(S', W')
  let M₀ := (pullback UX.ι).obj M
  let T := g₀ ⁻¹ᵁ ⊤
  let : Module R Γ(M₀, ⊤) := sectionsBaseModule R M₀ ⊤
  let : Algebra R Γ(UX.toScheme, ⊤) :=
    ((UX.toScheme.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  have : IsScalarTower R Γ(UX.toScheme, ⊤) Γ(M₀, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module A Γ((pullback g₀).obj M₀, T) := sectionsBaseModule A ((pullback g₀).obj M₀) T
  let : Algebra A Γ(UY.toScheme, T) :=
    ((UY.toScheme.baseRingToStructurePresheaf A).app (op T)).hom.toAlgebra
  have : IsScalarTower A Γ(UY.toScheme, T) Γ((pullback g₀).obj M₀, T) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R Γ((pullback g₀).obj M₀, T) := Module.compHom _ (algebraMap R A)
  have : IsScalarTower R A Γ((pullback g₀).obj M₀, T) := .of_algebraMap_smul fun _ _ ↦ rfl
  have key : IsBaseChange A (g₀.pullbackSectionsBaseLinear M₀ ⊤ H₀.toCommSq) := by
    refine isBaseChange_pullbackSections_top g₀ M₀ H₀ (hUX.imp id fun ⟨hfl, hc, hq⟩ => ?_)
    have : Module.Flat R A := HasRingHomProperty.appLE @Flat g hfl ⟨W, hW⟩ ⟨W', hW'⟩ h
    exact ⟨this, isCompact_iff_compactSpace.mp hc,
      (isQuasiSeparated_iff_quasiSeparatedSpace _ UX.isOpen).mp hq⟩
  -- Pulling sections back to the open subschemes `UX` and `UY` identifies them with global
  -- sections there, linearly over the base rings.
  obtain ⟨eM, heM⟩ := exists_linearEquiv_pullbackSectionsLE_ι (f := f) M hW eX
  obtain ⟨eN, heN⟩ := exists_linearEquiv_pullbackSectionsLE_pullback (f' := f') g' M hW' eY eY'
  have hc : UY.ι ≫ g' = g₀ ≫ UX.ι := (g'.resLE_comp_ι eY).symm
  refine (IsBaseChange.iff_of_equiv_comm eM eN (LinearMap.ext fun s ↦ ?_)).mpr key
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
  rw [pullbackSectionsBaseLinear_apply, pullbackSectionsLEBaseLinear_apply, heM, heN,
    Scheme.Hom.pullbackSectionsLE_comp_hom g' M UX UY.ι UY eY,
    Scheme.Hom.pullbackSectionsLE_congr _ M UX T _ hc,
    Scheme.Hom.pullbackSectionsLE_comp UX.ι M UX g₀ ⊤ (by simp) le_rfl,
    Scheme.Hom.pullbackSectionsLE_self]

/-- **Flat base change of sections over affine opens of the bases.** Let
`g' ≫ f = f' ≫ g` be a cartesian square with `g : S' ⟶ S` flat, and `M` a quasi-coherent sheaf on
`X`. For affine opens `W` of `S` and `W' ⊆ g⁻¹ W` of `S'`, a quasi-compact quasi-separated open
`UX ⊆ f⁻¹ W` of `X` and `UY = g'⁻¹ UX ∩ f'⁻¹ W'`, pulling back sections exhibits `Γ(UY, g'^* M)` as
the base change `Γ(S', W') ⊗[Γ(S, W)] Γ(UX, M)`. -/
theorem isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated (g' : X' ⟶ X)
    (M : X.Modules) [M.IsQuasicoherent] (H : IsPullback g' f' f g) [Flat g] {W : S.Opens}
    (hW : IsAffineOpen W) {W' : S'.Opens} (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W)
    {UX : X.Opens} (eX : UX ≤ f ⁻¹ᵁ W) (hUX : IsCompact (UX : Set X))
    (hUX' : IsQuasiSeparated (UX : Set X))
    {UY : X'.Opens} (hUY : UY = g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ W') :
    letI : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
    letI : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
    letI : Algebra Γ(S', W') Γ(X', UY) :=
      (f'.appLE W' UY (hUY.le.trans inf_le_right)).hom.toAlgebra
    ∀ [Module Γ(S, W) Γ(M, UX)] [Module Γ(S', W') Γ((pullback g').obj M, UY)]
      [Module Γ(S, W) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(X, UX) Γ(M, UX)]
      [IsScalarTower Γ(S', W') Γ(X', UY) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj M, UY)],
      IsBaseChange Γ(S', W') (pullbackSectionsLEBaseLinear g' M H.toCommSq h eX
        (hUY.le.trans inf_le_left) (hUY.le.trans inf_le_right)) :=
  isBaseChange_pullbackSectionsLEBaseLinear_aux g' M H hW hW' h eX
    (.inr ⟨inferInstance, hUX, hUX'⟩) hUY

/-- **Base change of sections over affine opens.** Let `g' ≫ f = f' ≫ g` be a cartesian square
and `M` a quasi-coherent sheaf on `X`. For affine opens `W` of `S`, `W' ⊆ g⁻¹ W` of `S'` and
`UX ⊆ f⁻¹ W` of `X`, and `UY = g'⁻¹ UX ∩ f'⁻¹ W'`, pulling back sections exhibits `Γ(UY, g'^* M)`
as the base change `Γ(S', W') ⊗[Γ(S, W)] Γ(UX, M)`. No flatness is needed. -/
theorem isBaseChange_pullbackSectionsLEBaseLinear (g' : X' ⟶ X) (M : X.Modules)
    [M.IsQuasicoherent] (H : IsPullback g' f' f g) {W : S.Opens} (hW : IsAffineOpen W)
    {W' : S'.Opens} (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W) {UX : X.Opens}
    (eX : UX ≤ f ⁻¹ᵁ W) (hUX : IsAffineOpen UX) {UY : X'.Opens}
    (hUY : UY = g' ⁻¹ᵁ UX ⊓ f' ⁻¹ᵁ W') :
    letI : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
    letI : Algebra Γ(S, W) Γ(X, UX) := (f.appLE W UX eX).hom.toAlgebra
    letI : Algebra Γ(S', W') Γ(X', UY) :=
      (f'.appLE W' UY (hUY.le.trans inf_le_right)).hom.toAlgebra
    ∀ [Module Γ(S, W) Γ(M, UX)] [Module Γ(S', W') Γ((pullback g').obj M, UY)]
      [Module Γ(S, W) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(X, UX) Γ(M, UX)]
      [IsScalarTower Γ(S', W') Γ(X', UY) Γ((pullback g').obj M, UY)]
      [IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj M, UY)],
      IsBaseChange Γ(S', W') (pullbackSectionsLEBaseLinear g' M H.toCommSq h eX
        (hUY.le.trans inf_le_left) (hUY.le.trans inf_le_right)) :=
  isBaseChange_pullbackSectionsLEBaseLinear_aux g' M H hW hW' h eX (.inl hUX) hUY

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]

/-- **Base change of sections over affine opens inside the inverse image.** For affine opens `U`
of `X` and `V ≤ g⁻¹ U` of `Y`, and `M` quasi-coherent, pulling back sections along `g` and
restricting them to `V` exhibits `Γ(V, g^* M)` as the base change
`Γ(Y, V) ⊗[Γ(X, U)] Γ(U, M)` along `g.appLE U V hVU`. Unlike `pullbackSectionsEquiv`, the inverse
image `g⁻¹ U` need not be affine. The `Γ(X, U)`-algebra structure on `Γ(Y, V)`, which must be
given by `g.appLE U V hVU`, the `Γ(X, U)`-module structure on `Γ(V, g^* M)` and the linear map
are caller parameters. -/
theorem isBaseChange_pullbackSectionsLE {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) [Algebra Γ(X, U) Γ(Y, V)]
    (hA : ∀ r, algebraMap Γ(X, U) Γ(Y, V) r = g.appLE U V hVU r)
    [Module Γ(X, U) Γ((pullback g).obj M, V)]
    [IsScalarTower Γ(X, U) Γ(Y, V) Γ((pullback g).obj M, V)]
    (φ : Γ(M, U) →ₗ[Γ(X, U)] Γ((pullback g).obj M, V))
    (hφ : ∀ s, φ s = g.pullbackSectionsLE M U V hVU s) : IsBaseChange Γ(Y, V) φ := by
  obtain rfl : ‹Algebra Γ(X, U) Γ(Y, V)› = (g.appLE U V hVU).hom.toAlgebra :=
    Algebra.algebra_ext _ _ hA
  -- Apply the base change theorem for cartesian squares to the square with identity verticals.
  -- Its statement lets the identities act on functions through `(𝟙 _).appLE`, so the two
  -- corresponding scalar towers are supplied explicitly.
  have h := @isBaseChange_pullbackSectionsLEBaseLinear _ _ _ _ _ _ _ g M _
    (IsPullback.id_vert g) U hU V hV hVU U le_rfl hU V (by simpa using hVU) _ _ _
    (@IsScalarTower.of_algebraMap_smul _ _ _ _ _
      (Scheme.Hom.appLE (𝟙 X) U U le_rfl).hom.toAlgebra _ _
      fun r s ↦ by rw [RingHom.algebraMap_toAlgebra, appLE_eq_id_of_eq_id rfl _ le_rfl]; rfl)
    (@IsScalarTower.of_algebraMap_smul _ _ _ _ _
      (Scheme.Hom.appLE (𝟙 Y) V V le_rfl).hom.toAlgebra _ _
      fun r s ↦ by rw [RingHom.algebraMap_toAlgebra, appLE_eq_id_of_eq_id rfl _ le_rfl]; rfl) _
  convert h using 1
  exact LinearMap.ext hφ

/-- Pullback of sections over an affine pair exhibits `Γ(g^* M, V)` as the base change of
`Γ(M, U)`, with the scalar actions on both `Γ(Y, V)` and `Γ(g^* M, V)` induced by `g.appLE`.
The linear map is `pullbackSectionsLE` with scalars restricted along this ring map. -/
theorem isBaseChange_pullbackSectionsLE_appLE {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    let := (g.appLE U V hVU).hom.toAlgebra
    let := Module.compHom Γ((pullback g).obj M, V) (g.appLE U V hVU).hom
    let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ((pullback g).obj M, V)
    IsBaseChange Γ(Y, V)
      ((g.pullbackSectionsLE M U V hVU).toLinearMapOfCompHom fun _ _ ↦ rfl) := by
  intro _ _ _
  refine g.isBaseChange_pullbackSectionsLE M hU hV hVU (fun _ ↦ rfl) _ ?_
  intro s
  rw [LinearMap.coe_toLinearMapOfCompHom]

/-- For affine opens `U` and `V ≤ g⁻¹ U`, the sections over `V` of the pullback of a quasi-coherent
module `M` are spanned over `Γ(Y, V)` by the pullbacks of the sections of `M` over `U`. -/
theorem span_range_pullbackSectionsLE {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    Submodule.span Γ(Y, V) (Set.range (g.pullbackSectionsLE M U V hVU)) = ⊤ := by
  let := (g.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback g).obj M, V) (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ((pullback g).obj M, V)
  have h := (g.isBaseChange_pullbackSectionsLE_appLE M hU hV hVU).span_range_eq_top
  rwa [LinearMap.coe_toLinearMapOfCompHom] at h

/-- Pullback of sections to affine opens `U` and `V ≤ g⁻¹ U` is injective whenever the scalar-unit
map `m ↦ 1 ⊗ m` into `Γ(Y, V) ⊗[Γ(X, U)] Γ(M, U)` is injective. -/
theorem pullbackSectionsLE_injective_of_tensorProduct_mk_injective
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    [Algebra Γ(X, U) Γ(Y, V)] (hA : ∀ r, algebraMap Γ(X, U) Γ(Y, V) r = g.appLE U V hVU r)
    (hinj : Function.Injective (TensorProduct.mk Γ(X, U) Γ(Y, V) Γ(M, U) 1)) :
    Function.Injective (g.pullbackSectionsLE M U V hVU) := by
  obtain rfl : ‹Algebra Γ(X, U) Γ(Y, V)› = (g.appLE U V hVU).hom.toAlgebra :=
    Algebra.algebra_ext _ _ hA
  let := (g.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback g).obj M, V) (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ((pullback g).obj M, V)
  have hb := g.isBaseChange_pullbackSectionsLE_appLE M hU hV hVU
  intro x y he
  exact (LinearMap.injective_iff_tensorProduct_mk_injective hb.liftBaseChange_injective).mpr hinj
    (by simpa only [LinearMap.coe_toLinearMapOfCompHom] using he)

-- Adapted from roed-math/TauCeti-w2-fresh, lookahead/StableReduction/relative-ampleness,
-- commit efa6fc8f3735.
/-- Pullback of sections to affine opens `U` and `V ≤ g⁻¹ U` is injective when the
coordinate-ring map `g.appLE U V hVU` is faithfully flat. -/
theorem pullbackSectionsLE_injective {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (h : (g.appLE U V hVU).hom.FaithfullyFlat) :
    Function.Injective (g.pullbackSectionsLE M U V hVU) := by
  let := (g.appLE U V hVU).hom.toAlgebra
  have : Module.FaithfullyFlat Γ(X, U) Γ(Y, V) := h
  exact g.pullbackSectionsLE_injective_of_tensorProduct_mk_injective M hU hV hVU (fun _ ↦ rfl)
    (Module.FaithfullyFlat.tensorProduct_mk_injective Γ(M, U))

/-- Pullback of sections to affine opens `U` and `V ≤ g⁻¹ U` is injective when `Γ(M, U)` is flat
over `Γ(X, U)` and the coordinate-ring map `g.appLE U V hVU` is injective. -/
theorem pullbackSectionsLE_injective_of_flat {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) [Module.Flat Γ(X, U) Γ(M, U)]
    (hinj : Function.Injective (g.appLE U V hVU)) :
    Function.Injective (g.pullbackSectionsLE M U V hVU) := by
  let := (g.appLE U V hVU).hom.toAlgebra
  have : FaithfulSMul Γ(X, U) Γ(Y, V) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  exact g.pullbackSectionsLE_injective_of_tensorProduct_mk_injective M hU hV hVU (fun _ ↦ rfl)
    (Module.Flat.tensorProduct_mk_injective Γ(X, U) Γ(M, U) Γ(Y, V))

/-- Over affine opens with faithfully flat coordinate-ring map, pulling back sections of a
quasi-coherent module is injective. -/
theorem pullbackSections_injective {U : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (g ⁻¹ᵁ U)) (h : (g.app U).hom.FaithfullyFlat) :
    Function.Injective (g.pullbackSections M U) := by
  have hf : (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom.FaithfullyFlat := by
    simpa only [appLE_eq_app] using h
  intro s t hst
  apply g.pullbackSectionsLE_injective M hU hV le_rfl hf
  rw [g.pullbackSectionsLE_self M U s, g.pullbackSectionsLE_self M U t, hst]

/-- Pulling back global sections from a field spectrum to any nonempty scheme over that field
is injective. In particular this applies to residue-field extensions. -/
theorem pullbackSections_injective_of_field {k : Type u} [Field k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) [Nonempty Y] (N : (Spec (.of k)).Modules) :
    Function.Injective (g.pullbackSections N ⊤) := by
  let y : Y := Classical.choice ‹Nonempty Y›
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  have : Nontrivial Γ(Y, U) := (Y.presheaf.germ U y hyU).hom.domain_nontrivial
  have hk : IsField Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField k)
  let := hk.toField
  have hUtop : U ≤ g ⁻¹ᵁ ⊤ := by simp
  let := (g.appLE ⊤ U hUtop).hom.toAlgebra
  have hf : (g.appLE ⊤ U hUtop).hom.FaithfullyFlat := by
    exact inferInstanceAs (Module.FaithfullyFlat Γ(Spec (.of k), ⊤) Γ(Y, U))
  intro s t hst
  apply g.pullbackSectionsLE_injective N (isAffineOpen_top _) hU hUtop hf
  rw [pullbackSectionsLE_apply, pullbackSectionsLE_apply, hst]

/-- Variant of `isBaseChange_pullbackSectionsLE` for a morphism `α : g^* M ⟶ N` inducing an
isomorphism on sections over `V`, such as a component of a pulled-back graded algebra:
pulling back sections to `V` and applying `α.app V` is a base change along `g.appLE U V hVU`. -/
theorem isBaseChange_app_pullbackSectionsLE_of_isIso {N : Y.Modules}
    (α : (pullback g).obj M ⟶ N) {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) [IsIso (α.app V)] [Algebra Γ(X, U) Γ(Y, V)]
    (hA : ∀ r, algebraMap Γ(X, U) Γ(Y, V) r = g.appLE U V hVU r)
    [Module Γ(X, U) Γ(N, V)] [IsScalarTower Γ(X, U) Γ(Y, V) Γ(N, V)]
    (φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, V))
    (hφ : ∀ s, φ s = α.app V (g.pullbackSectionsLE M U V hVU s)) : IsBaseChange Γ(Y, V) φ := by
  obtain rfl : ‹Algebra Γ(X, U) Γ(Y, V)› = (g.appLE U V hVU).hom.toAlgebra :=
    Algebra.algebra_ext _ _ hA
  let := (g.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback g).obj M, V) (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ((pullback g).obj M, V)
  let e : Γ((pullback g).obj M, V) ≃ₗ[Γ(Y, V)] Γ(N, V) :=
    LinearEquiv.ofBijective (α.appₗ V)
      (by rw [Scheme.Modules.Hom.coe_appₗ]; exact ConcreteCategory.bijective_of_isIso (α.app V))
  refine (IsBaseChange.iff_of_equiv_comm (.refl _ _) e ?_).mp
    (g.isBaseChange_pullbackSectionsLE_appLE M hU hV hVU)
  ext s
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_toLinearMapOfCompHom]
  exact (hφ s).trans (Scheme.Modules.Hom.appₗ_apply α V _).symm

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

section SectionsPullbackExtend

open CategoryTheory.Limits TopologicalSpace TensorProduct

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}
  (C : CommSq g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

/-- The presheaf of `R'`-modules of sections of `g^* M` over the inverse images of the opens of
`X`. -/
private abbrev pullbackSectionsPresheaf (g : Y ⟶ X) (M : X.Modules) :
    X.Opensᵒᵖ ⥤ ModuleCat.{u} R' :=
  (Opens.map g.base).op ⋙ (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)

section SectionsPullback

variable (M : X.Modules) (W : X.Opens)

include C in
/-- Pulling back sections over `W` along `g`, as an `R`-linear map: this is
`Scheme.Hom.pullbackSectionsBaseLinear`, for the actions of `R` and `R'` on sections through
`Scheme.baseRingToStructurePresheaf`. -/
private def sectionsPullbackApp :
    ((sectionsBasePresheafFunctor R).obj M).obj (op W) ⟶
      (pullbackSectionsPresheaf (R' := R') g M ⋙
        ModuleCat.restrictScalars (algebraMap R R')).obj (op W) := by
  letI : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  letI : Algebra R' Γ(Y, g ⁻¹ᵁ W) :=
    ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  letI := sectionsBaseModule R M W
  letI := sectionsBaseModule R' ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ W)
  letI : Module R Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    Module.compHom _ (algebraMap R R')
  letI : Module R ((pullbackSectionsPresheaf (R' := R') g M).obj (op W)) :=
    Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R Γ(X, W) Γ(M, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower R' Γ(Y, g ⁻¹ᵁ W) Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower R R' Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  exact ModuleCat.ofHom (g.pullbackSectionsBaseLinear M W C)

private lemma sectionsPullbackApp_hom_apply (x : Γ(M, W)) :
    (sectionsPullbackApp C M W).hom x = g.pullbackSections M W x := by
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : Algebra R' Γ(Y, g ⁻¹ᵁ W) :=
    ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  let := sectionsBaseModule R M W
  let := sectionsBaseModule R' ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ W)
  let : Module R Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    Module.compHom _ (algebraMap R R')
  have : IsScalarTower R Γ(X, W) Γ(M, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R' Γ(Y, g ⁻¹ᵁ W) Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R R' Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  exact g.pullbackSectionsBaseLinear_apply M W C x

end SectionsPullback

/-- Pulling back sections along `g`, as a morphism of presheaves of `R`-modules on `X`. -/
private def sectionsPullback (M : X.Modules) :
    (sectionsBasePresheafFunctor R).obj M ⟶
      pullbackSectionsPresheaf (R' := R') g M ⋙ ModuleCat.restrictScalars (algebraMap R R') where
  app W := sectionsPullbackApp C M W.unop
  naturality _ _ i := by
    ext (x : Γ(M, _))
    exact (sectionsPullbackApp_hom_apply C M _ _).trans
      ((g.pullbackSections_restrict M _ i.unop x).symm.trans
        (congrArg _ (sectionsPullbackApp_hom_apply C M _ x).symm))

/-- The morphism of presheaves of `R'`-modules `R' ⊗[R] Γ(M, -) ⟶ Γ(g^* M, g⁻¹ -)` on `X`,
`s ⊗ m ↦ s • g^* m`: the adjoint, under extension and restriction of scalars along `R → R'`, of
pulling back sections along `g` (`AlgebraicGeometry.Scheme.Hom.pullbackSectionsBaseLinear`). -/
def sectionsPullbackExtend (M : X.Modules) :
    (sectionsBasePresheafFunctor R).obj M ⋙ ModuleCat.extendScalars (algebraMap R R') ⟶
      (Opens.map g.base).op ⋙
        (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M) where
  app W := ((ModuleCat.extendRestrictScalarsAdj (algebraMap R R')).homEquiv _ _).symm
    ((sectionsPullback C M).app W)
  naturality W V i := by
    rw [Functor.comp_map, ← Adjunction.homEquiv_naturality_left_symm,
      (sectionsPullback C M).naturality, Functor.comp_map,
      Adjunction.homEquiv_naturality_right_symm]

/-- `sectionsPullbackExtend` is adjoint to pulling back sections along `g`: its adjoint under
extension and restriction of scalars along `R → R'` sends a section `m` of `M` to `g^* m`. -/
theorem extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply (M : X.Modules)
    (W : X.Opensᵒᵖ) (m : Γ(M, W.unop)) :
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap R R')).homEquiv _ _
      ((sectionsPullbackExtend C M).app W)).hom m = g.pullbackSections M W.unop m := by
  dsimp only [sectionsPullbackExtend]
  rw [Equiv.apply_symm_apply]
  exact sectionsPullbackApp_hom_apply C M W.unop m

/-- The scalar extension of the pullback of sections sends a unit tensor to the pulled-back
section. -/
@[simp↓]
theorem sectionsPullbackExtend_app_oneTmul (M : X.Modules) (W : X.Opensᵒᵖ)
    (m : Γ(M, W.unop)) :
    (sectionsPullbackExtend C M).app W
      (ModuleCat.ExtendScalars.oneTmul (algebraMap R R') _ m) =
        g.pullbackSections M W.unop m := by
  exact (congrArg (fun x ↦ (sectionsPullbackExtend C M).app W x)
    (ModuleCat.ExtendScalars.oneTmul_apply (algebraMap R R')
      (((sectionsBasePresheafFunctor R).obj M).obj W) m)).trans <|
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply ((sectionsPullbackExtend C M).app W)
      m).symm.trans
      (extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply C M W m)

/-- Over any open `U`, the image of the scalar extension of the pullback of sections is the
span of the pulled-back sections over the receiving base ring. -/
theorem range_sectionsPullbackExtend_app (M : X.Modules) (U : X.Opens) :
    letI := sectionsBaseModule R' ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
    LinearMap.range ((sectionsPullbackExtend C M).app (op U)).hom =
      Submodule.span R' (Set.range (g.pullbackSections M U)) := by
  let a := (sectionsPullbackExtend C M).app (op U)
  let e := ModuleCat.extendScalarsHomEquivSemilinearMap (algebraMap R R')
    (((sectionsBasePresheafFunctor R).obj M).obj (op U))
    (((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)).obj
      (op (g ⁻¹ᵁ U)))
  have he : Set.range (e a) = Set.range (g.pullbackSections M U) := by
    congr 1
    funext m
    rw [ModuleCat.extendScalarsHomEquivSemilinearMap_apply]
    exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply a m).symm.trans
      (extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply C M (op U) m)
  have hr := ModuleCat.range_extendScalarsHomEquivSemilinearMap_symm (algebraMap R R') (e a)
  -- Express the inverse scalar extension adjunction using `e` so its inverse law applies.
  change LinearMap.range (e.symm (e a)).hom = _ at hr
  rwa [Equiv.symm_apply_apply, he] at hr

/-- On an affine open, sections of `g^* M` are the base change of sections of `M`, so the
adjoint of the pullback of sections is an isomorphism. -/
theorem isIso_sectionsPullbackExtend_app (M : X.Modules) [M.IsQuasicoherent] {W : X.Opens}
    (hW : IsAffineOpen W) : IsIso ((sectionsPullbackExtend H.toCommSq M).app (op W)) := by
  let : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : Algebra R' Γ(Y, g ⁻¹ᵁ W) :=
    ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  let := sectionsBaseModule R M W
  let := sectionsBaseModule R' ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ W)
  let : Module R Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    Module.compHom _ (algebraMap R R')
  have : IsScalarTower R Γ(X, W) Γ(M, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R' Γ(Y, g ⁻¹ᵁ W) Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R R' Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have h := ModuleCat.isIso_extendRestrictScalarsAdj_homEquiv_symm_of_isBaseChange
    (g.isBaseChange_pullbackSections M W H hW)
  have e : (sectionsPullback H.toCommSq M).app (op W) = ModuleCat.ofHom
      (g.pullbackSectionsBaseLinear M W H.toCommSq) ≫
        (ModuleCat.restrictScalarsAlgebraMapIso _).inv :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ (sectionsPullbackApp_hom_apply H.toCommSq M W x).trans
      ((g.pullbackSectionsBaseLinear_apply M W H.toCommSq x).symm.trans
        (ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (R := R) (S := R')
          Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) _).symm))
  -- The component of `sectionsPullbackExtend` is the adjoint of that of `sectionsPullback`.
  dsimp only [sectionsPullbackExtend]
  rw [e]
  exact h

end SectionsPullbackExtend

section GlobalSectionsSMul

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- In a commuting square over affine bases, pullback of global sections carries the action of the
base ring `R` to the action of the base ring `A`. The scalar action uses the carrier over `⊤`,
definitionally the inverse image of `⊤`. -/
theorem pullbackSections_base_smul_of_commSq {A : Type u} [CommRing A] [Algebra R A]
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {j : Y ⟶ X}
    (H : CommSq j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))
    (M : X.Modules) (r : R) (s : Γ(M, ⊤)) :
    j.pullbackSections M ⊤ (r • s) =
      HSMul.hSMul (β := Γ((Scheme.Modules.pullback j).obj M, ⊤))
        (algebraMap R A r) (j.pullbackSections M ⊤ s) :=
  ((j.pullbackSections M ⊤).map_smulₛₗ _ s).trans
    (congrArg (fun c : Γ(Y, ⊤) ↦ HSMul.hSMul (β := Γ((Scheme.Modules.pullback j).obj M, ⊤))
      c (j.pullbackSections M ⊤ s)) (Scheme.Hom.appTop_baseRingToGlobalSections_of_comp_eq H.w r))

end GlobalSectionsSMul

end TauCeti.AlgebraicGeometry
