/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic

/-!
# Local lattices and regular extension for rational difference connections

For rational difference connections `E` and `F` on `(X, σ)`, a rational horizontal morphism
(resp. isomorphism) extends uniquely to a regular horizontal morphism (resp. isomorphism) iff its
generic-fiber map sends `E.bundle.localLattice x` into (resp. onto) `F.bundle.localLattice x` at
every point `x : X`, and in dimension at most one it suffices to check codimension-one points. The
local lattice conditions on `E.connectionIso` also translate directly to conditions on the
semilinear operator `Φ = A⁻¹ ∘ σ_X` of `E.toFrobeniusModule`.

The inverse image of the pullback lattice under the connection is the Frobenius image of
the lattice at `σ.hom x` (`coe_modifiedLattice_connectionIso`).
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}

/-- A rational horizontal morphism extends (uniquely) to a regular horizontal morphism iff its
generic-fiber map preserves local lattices at every point `x : X`. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_forall_point
    {E F : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) :
    (∃! φ : E ⟶ F, (toWithRationalHom σ).map φ = f) ↔
      ∀ x : X, ∀ v ∈ E.bundle.localLattice x,
        (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice x := by
  exact (existsUnique_toWithRationalHom_map_eq_iff_existsUnique_genericFiber_map_eq f).trans
    (existsUnique_genericFiber_map_eq_iff_forall_point _)

/-- On an integral scheme of dimension at most one, a rational horizontal morphism extends
(uniquely) to a regular horizontal morphism iff it preserves codimension-one local lattices. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_forall_codimensionOnePoint
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    {E F : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) :
    (∃! φ : E ⟶ F, (toWithRationalHom σ).map φ = f) ↔
      ∀ p : CodimensionOnePoint X, ∀ v ∈ E.bundle.localLattice (p : X),
        (WithRationalHom.fiberMap f).hom v ∈ F.bundle.localLattice (p : X) :=
  (existsUnique_toWithRationalHom_map_eq_iff_existsUnique_genericFiber_map_eq f).trans
    (existsUnique_genericFiber_map_eq_iff_forall_codimensionOnePoint hX _)

/-- A rational horizontal isomorphism extends (uniquely) to a regular isomorphism iff its
generic-fiber map carries each local lattice of `E.bundle` onto that of `F.bundle`. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_point
    {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (∃! φ : E ≅ F, (toWithRationalHom σ).mapIso φ = e) ↔
      ∀ x : X,
        (E.bundle.localLattice x).map
            ((WithRationalHom.fiberMap e.hom).hom.hom.restrictScalars (X.stalkSubring x)) =
          F.bundle.localLattice x := by
  have hcrit := existsUnique_genericFiber_mapIso_eq_iff_forall_point (WithRationalHom.fiberIso e)
  rw [WithRationalHom.fiberIso_hom] at hcrit
  exact (existsUnique_toWithRationalHom_mapIso_eq_iff_existsUnique_genericFiber_mapIso_eq e).trans
    hcrit

/-- On an integral scheme of dimension at most one, a rational horizontal isomorphism extends
(uniquely) to a regular isomorphism iff it maps codimension-one local lattices onto target ones. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_forall_codimensionOnePoint
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    {E F : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (∃! φ : E ≅ F, (toWithRationalHom σ).mapIso φ = e) ↔
      ∀ p : CodimensionOnePoint X,
        (E.bundle.localLattice (p : X)).map
            ((WithRationalHom.fiberMap e.hom).hom.hom.restrictScalars (X.stalkSubring (p : X))) =
          F.bundle.localLattice (p : X) := by
  have hcodim := existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint hX
    (WithRationalHom.fiberIso e)
  rw [WithRationalHom.fiberIso_hom] at hcodim
  exact (existsUnique_toWithRationalHom_mapIso_eq_iff_existsUnique_genericFiber_mapIso_eq e).trans
    hcodim

private theorem localLattice_pullback_set (E : RationalDifferenceConnection σ) (x : X) :
    (((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x : Set _) =
      pullbackGenericSemilinear σ.hom E.bundle '' (E.bundle.localLattice (σ.hom x) : Set _) :=
  Set.ext (mem_localLattice_pullback_iff_of_iso σ E.bundle x)

private theorem frobenius_eq_comp (E : RationalDifferenceConnection σ) :
    ⇑E.toFrobeniusModule.obj.frobenius =
      E.connectionIso.inv.hom ∘ pullbackGenericSemilinear σ.hom E.bundle :=
  funext (toFrobeniusModule_frobenius_apply_eq_connectionIso_inv_pullbackGenericSemilinear E)

/-- In the original generic fibre the inverse image of the pullback lattice under the
connection is the Frobenius image of the lattice at the shifted point. -/
theorem coe_modifiedLattice_connectionIso (A : RationalDifferenceConnection σ) (x : X) :
    (modifiedLattice A.connectionIso x : Set _) =
      A.toFrobeniusModule.obj.frobenius '' (A.bundle.localLattice (σ.hom x) : Set _) := by
  rw [coe_modifiedLattice, localLattice_pullback_set, frobenius_eq_comp, Set.image_comp]

/-- The inverse image of the pullback lattice under the connection is the
Frobenius image of the lattice at the next point. -/
theorem image_frobenius_localLattice (A : RationalDifferenceConnection σ) (x : X) :
    A.toFrobeniusModule.obj.frobenius '' (A.bundle.localLattice (σ.hom x) : Set _) =
      (modifiedLattice A.connectionIso x : Set _) := by
  rw [modifiedLattice_def, Submodule.map_coe, LinearMap.coe_restrictScalars,
    frobenius_eq_comp, Set.image_comp, localLattice_pullback_set]

/-- A rational horizontal isomorphism transports the Frobenius image of a local
lattice into the original generic fiber. -/
theorem image_frobenius_modifiedLattice {A B : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B) (x : X) :
    A.toFrobeniusModule.obj.frobenius ''
        (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) : Set _) =
      (WithRationalHom.fiberIso e).inv.hom '' (modifiedLattice B.connectionIso x : Set _) := by
  have h : Function.Semiconj (WithRationalHom.fiberIso e).inv.hom
      B.toFrobeniusModule.obj.frobenius A.toFrobeniusModule.obj.frobenius := by
    rw [WithRationalHom.fiberIso_inv, WithRationalHom.fiberMap_hom]
    exact FrobeniusModuleCat.map_frobenius e.inv.hom.hom
  rw [modifiedLattice_def, Submodule.map_coe, LinearMap.coe_restrictScalars,
    ← image_frobenius_localLattice B x]
  exact (h.set_image _).symm

/-- Frobenius on the generic fiber, viewed as a semilinear map over the stalk-subring
isomorphism `Scheme.stalkSubringEquivOfIso σ x : X.stalkSubring (σ.hom x) ≃+* X.stalkSubring x`
from the successor's stalk subring to the stalk subring at `x`. -/
noncomputable def frobeniusStalk (A : RationalDifferenceConnection σ) (x : X) :
    ((genericFiber X).obj A.bundle).obj →ₛₗ[(Scheme.stalkSubringEquivOfIso σ x :
      X.stalkSubring (σ.hom x) →+* X.stalkSubring x)]
      ((genericFiber X).obj A.bundle).obj :=
  (A.connectionIso.inv.hom.hom.restrictScalars (X.stalkSubring x)).comp
    (pullbackGenericSemilinearStalkOfIso σ A.bundle x)

/-- `frobeniusStalk` is the stalk-restricted connection inverse composed with the
stalk-restricted pullback map. -/
theorem frobeniusStalk_def (A : RationalDifferenceConnection σ) (x : X) :
    A.frobeniusStalk x =
      (A.connectionIso.inv.hom.hom.restrictScalars (X.stalkSubring x)).comp
        (pullbackGenericSemilinearStalkOfIso σ A.bundle x) :=
  (rfl)

/-- Restricting the scalar rings does not change the underlying Frobenius function. -/
@[simp] theorem coe_frobeniusStalk (A : RationalDifferenceConnection σ) (x : X) :
    ⇑(A.frobeniusStalk x) = ⇑A.toFrobeniusModule.obj.frobenius := by
  rw [frobenius_eq_comp]
  funext v
  rw [frobeniusStalk_def, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    pullbackGenericSemilinearStalkOfIso_apply, Function.comp_apply]

/-- Frobenius is bijective after restriction to the stalk subrings. -/
theorem frobeniusStalk_bijective (A : RationalDifferenceConnection σ) (x : X) :
    Function.Bijective (A.frobeniusStalk x) := by
  rw [coe_frobeniusStalk]
  exact A.frobenius_bijective

/-- Frobenius carries the successor lattice to the inverse image of the pullback lattice. -/
theorem map_frobeniusStalk_localLattice (A : RationalDifferenceConnection σ) (x : X) :
    (A.bundle.localLattice (σ.hom x)).map (A.frobeniusStalk x) =
      modifiedLattice A.connectionIso x := by
  rw [frobeniusStalk_def, Submodule.map_comp, ← localLattice_pullback_of_iso, modifiedLattice_def]

/-- Frobenius preserves and reflects covers of stalk submodules. -/
@[simp] theorem map_frobeniusStalk_covBy_iff (A : RationalDifferenceConnection σ) (x : X)
    (L M : Submodule (X.stalkSubring (σ.hom x)) ((genericFiber X).obj A.bundle).obj) :
    L.map (A.frobeniusStalk x) ⋖ M.map (A.frobeniusStalk x) ↔ L ⋖ M :=
  apply_covBy_apply_iff (Submodule.orderIsoMapComapOfBijective _ (A.frobeniusStalk_bijective x))

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Frobenius preimages of free stalk submodules are free. -/
instance free_comap_frobeniusStalk (A : RationalDifferenceConnection σ) (x : X)
    (L : Submodule (X.stalkSubring x) ((genericFiber X).obj A.bundle).obj)
    [Module.Free (X.stalkSubring x) L] :
    Module.Free (X.stalkSubring (σ.hom x)) (L.comap (A.frobeniusStalk x)) := by
  let e := LinearEquiv.ofBijective (A.frobeniusStalk x) (A.frobeniusStalk_bijective x)
  exact Module.Free.of_equiv (e.ofSubmodule' L).symm

/-- Frobenius preimages of full lattices are full lattices at the successor. -/
instance isFullLattice_comap_frobeniusStalk (A : RationalDifferenceConnection σ) (x : X)
    (L : Submodule (X.stalkSubring x) ((genericFiber X).obj A.bundle).obj)
    [L.IsFullLattice X.functionField] :
    (L.comap (A.frobeniusStalk x)).IsFullLattice X.functionField := by
  have h := A.frobeniusStalk_bijective x
  have hfg : (L.comap (A.frobeniusStalk x)).FG := by
    apply Submodule.fg_of_fg_map_injective _ h.injective
    rw [Submodule.map_comap_eq_of_surjective h.surjective]
    exact Submodule.IsLattice.fg X.functionField _
  refine { __ := Submodule.IsLattice.of_fg X.functionField hfg, span_eq_top := ?_ }
  have : RingHomSurjective σ.hom.functionFieldMap.hom := by
    rw [← Scheme.Hom.functionFieldEquiv_toRingHom]
    exact ⟨(Scheme.Hom.functionFieldEquiv σ.hom).surjective⟩
  rw [Submodule.comap_coe, coe_frobeniusStalk,
    Submodule.span_preimage_eq (Submodule.nonempty _)
      (fun v _ ↦ A.frobenius_bijective.surjective v),
    Submodule.IsFullLattice.span_eq_top, Submodule.comap_top]

/-- Test both covering relations for a rationally isomorphic connection using the
replacement lattices and Frobenius in the original generic fiber. -/
theorem covBy_connectionIso_iff_of_iso (A : RationalDifferenceConnection σ)
    {B : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B) (x : X) :
    (B.bundle.localLattice x ⋖ modifiedLattice B.connectionIso x ↔
      modifiedLattice (WithRationalHom.fiberIso e) x ⋖
        (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x)).map (A.frobeniusStalk x)) ∧
    (modifiedLattice B.connectionIso x ⋖ B.bundle.localLattice x ↔
      (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x)).map (A.frobeniusStalk x) ⋖
        modifiedLattice (WithRationalHom.fiberIso e) x) := by
  let u := WithRationalHom.fiberIso e
  let f : ((genericFiber X).obj B.bundle).obj ≃ₗ[X.stalkSubring x]
      ((genericFiber X).obj A.bundle).obj :=
    ((finiteProjectiveModules _).ι.mapIso u.symm).toLinearEquiv.restrictScalars (X.stalkSubring x)
  have hf : f.toLinearMap = u.inv.hom.hom.restrictScalars (X.stalkSubring x) := by
    unfold f
    rw [ModuleCat.fullSubcategory_toLinearEquiv_restrictScalars, Iso.symm_hom]
  have hB : (B.bundle.localLattice x).map f.toLinearMap = modifiedLattice u x := by
    rw [hf, modifiedLattice_def]
  have hM : (modifiedLattice B.connectionIso x).map f.toLinearMap =
      (modifiedLattice u (σ.hom x)).map (A.frobeniusStalk x) :=
    SetLike.coe_injective (by
      rw [hf, Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.map_coe,
        coe_frobeniusStalk]
      exact (image_frobenius_modifiedLattice e x).symm)
  let o := Submodule.orderIsoMapComap f
  exact ⟨by simpa only [o, Submodule.orderIsoMapComap_apply, hB, hM] using
      (apply_covBy_apply_iff o (a := B.bundle.localLattice x)
        (b := modifiedLattice B.connectionIso x)).symm,
    by simpa only [o, Submodule.orderIsoMapComap_apply, hB, hM] using
      (apply_covBy_apply_iff o (a := modifiedLattice B.connectionIso x)
        (b := B.bundle.localLattice x)).symm⟩

/-- A rational isomorphism preserving the lattices at a point and its successor
preserves simple zeros and poles at that point. -/
theorem covBy_connectionIso_iff_of_modifiedLattice_eq (A : RationalDifferenceConnection σ)
    {B : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B) {x : X}
    (hx : modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x)
    (hs : modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) =
      A.bundle.localLattice (σ.hom x)) :
    (B.bundle.localLattice x ⋖ modifiedLattice B.connectionIso x ↔
      A.bundle.localLattice x ⋖ modifiedLattice A.connectionIso x) ∧
    (modifiedLattice B.connectionIso x ⋖ B.bundle.localLattice x ↔
      modifiedLattice A.connectionIso x ⋖ A.bundle.localLattice x) := by
  simpa only [hx, hs, map_frobeniusStalk_localLattice] using A.covBy_connectionIso_iff_of_iso e x

section
variable {A B : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B)

/-- At a regular point the new lattice is the Frobenius image of the new lattice
at its successor. This condition is also sufficient. -/
theorem modifiedLattice_connectionIso_eq_iff (x : X) :
    modifiedLattice B.connectionIso x = B.bundle.localLattice x ↔
      A.toFrobeniusModule.obj.frobenius ''
          (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) : Set _) =
        (modifiedLattice (WithRationalHom.fiberIso e) x : Set _) := by
  let u := WithRationalHom.fiberIso e
  have hi : Function.LeftInverse u.hom.hom u.inv.hom := Iso.inv_hom_id_apply u
  rw [image_frobenius_modifiedLattice, modifiedLattice_def (WithRationalHom.fiberIso e),
    Submodule.map_coe, LinearMap.coe_restrictScalars, hi.injective.image_injective.eq_iff,
    SetLike.coe_set_eq]

/-- Regularity of the target at a point prescribes the successor lattice as a
Frobenius preimage in the source generic fiber. -/
theorem modifiedLattice_connectionIso_eq_iff_eq_comap (x : X) :
    modifiedLattice B.connectionIso x = B.bundle.localLattice x ↔
      modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) =
        (modifiedLattice (WithRationalHom.fiberIso e) x).comap (A.frobeniusStalk x) := by
  rw [modifiedLattice_connectionIso_eq_iff e]
  conv_rhs =>
    rw [← SetLike.coe_set_eq, Submodule.comap_coe, coe_frobeniusStalk,
      Set.eq_preimage_iff_image_eq A.frobenius_bijective]

end

/-- `A⁻¹` preserves local lattices iff `Φ` sends `localLattice (σ x)` into `localLattice x`. -/
theorem mapsTo_connectionIso_inv_localLattice_iff_mapsTo_frobenius
    (E : RationalDifferenceConnection σ) (x : X) :
    Set.MapsTo E.connectionIso.inv.hom
      (((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x : Set _)
      (E.bundle.localLattice x : Set _) ↔
    Set.MapsTo E.toFrobeniusModule.obj.frobenius (E.bundle.localLattice (σ.hom x) : Set _)
      (E.bundle.localLattice x : Set _) := by
  rw [localLattice_pullback_set, Set.mapsTo_image_iff, frobenius_eq_comp]

/-- `A` maps `localLattice x` into `localLattice (σ^* E) x` iff every vector in `localLattice x`
is in the `Φ`-image of `localLattice (σ x)`. -/
theorem mapsTo_connectionIso_localLattice_iff_surjOn_frobenius
    (E : RationalDifferenceConnection σ) (x : X) :
    Set.MapsTo E.connectionIso.hom.hom (E.bundle.localLattice x : Set _)
      (((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x : Set _) ↔
    Set.SurjOn E.toFrobeniusModule.obj.frobenius (E.bundle.localLattice (σ.hom x) : Set _)
      (E.bundle.localLattice x : Set _) := by
  have hi : Function.LeftInverse E.connectionIso.hom.hom E.connectionIso.inv.hom :=
    Iso.inv_hom_id_apply E.connectionIso
  have hj : Function.RightInverse E.connectionIso.hom.hom E.connectionIso.inv.hom :=
    Iso.hom_inv_id_apply E.connectionIso
  rw [localLattice_pullback_set, frobenius_eq_comp, Set.SurjOn, Set.image_comp,
    Set.image_eq_preimage_of_inverse hi hj, Set.mapsTo_iff_subset_preimage]

/-- `A` identifies `localLattice x` with `localLattice (σ^* E) x` iff `Φ` maps
`localLattice (σ x)` onto `localLattice x`. -/
theorem connectionIso_map_localLattice_eq_iff_image_frobenius_eq
    (E : RationalDifferenceConnection σ) (x : X) :
    (E.bundle.localLattice x).map
        (E.connectionIso.hom.hom.hom.restrictScalars (X.stalkSubring x)) =
      ((FiniteLocallyFreeSheaf.pullback σ.hom).obj E.bundle).localLattice x ↔
      E.toFrobeniusModule.obj.frobenius '' (E.bundle.localLattice (σ.hom x) : Set _) =
        (E.bundle.localLattice x : Set _) := by
  rw [ModuleCat.fullSubcategory_map_submodule_eq_iff, Set.image_eq_iff_surjOn_mapsTo]
  exact and_congr (mapsTo_connectionIso_localLattice_iff_surjOn_frobenius E x)
    (mapsTo_connectionIso_inv_localLattice_iff_mapsTo_frobenius E x)

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
