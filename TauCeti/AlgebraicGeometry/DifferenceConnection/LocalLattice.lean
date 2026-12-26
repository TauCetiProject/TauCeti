/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.RegularLocus

/-!
# Local lattices and regular extension for rational difference connections

For rational difference connections `E` and `F` on `(X, σ)`, a rational horizontal morphism
(resp. isomorphism) extends uniquely to a regular horizontal morphism (resp. isomorphism) iff its
generic-fiber map sends `E.bundle.localLattice x` into (resp. onto) `F.bundle.localLattice x` at
every point `x : X`, and in dimension at most one it suffices to check codimension-one points. The
local lattice conditions on `E.connectionIso` also translate directly to conditions on the
semilinear operator `Φ = A⁻¹ ∘ σ_X` of `E.toFrobeniusModule`.

On a Noetherian space, for all but finitely many codimension-one points `x`, Frobenius sends
the lattice at `σ.hom x` onto the lattice at `x`. The exceptional codimension-one points are
called singular points.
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

/-- Frobenius maps the lattice at `σ.hom x` onto the lattice at `x` at all but finitely
many codimension-one points `x`. At these singular points either inclusion may fail,
even when the determinant has order zero. -/
theorem finite_setOfPred_image_frobenius_ne [NoetherianSpace X]
    (E : RationalDifferenceConnection σ) :
    {x : CodimensionOnePoint X |
      E.toFrobeniusModule.obj.frobenius '' (E.bundle.localLattice (σ.hom x) : Set _) ≠
        (E.bundle.localLattice x : Set _)}.Finite := by
  simpa only [connectionIso_map_localLattice_eq_iff_image_frobenius_eq, ne_eq] using
    FiniteLocallyFreeSheaf.finite_setOfPred_map_localLattice_ne E.connectionIso

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
