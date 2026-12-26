/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.LocalLattice
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Completion

/-!
# Extension of horizontal maps from completed local data

On an integral locally Noetherian scheme of dimension at most one, the scalar extensions of
a rational horizontal map at codimension-one points detect whether it extends regularly.
It suffices for completion to be faithfully flat at those points.
-/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
  [∀ p : CodimensionOnePoint X,
    Module.FaithfullyFlat (X.stalkSubring p) (X.completedStalkSubring p)]
  (hX : ∀ y : X, Order.coheight y ≤ 1) {E F : RationalDifferenceConnection σ}

include hX

/-- On an integral scheme of dimension at most one with faithfully flat completions at
codimension-one points, a rational horizontal map extends uniquely iff it carries the completed
source lattice into the completed target lattice at every such point. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_map_completedLocalLattice_le
    (f : (toWithRationalHom σ).obj E ⟶ (toWithRationalHom σ).obj F) :
    (∃! φ : E ⟶ F, (toWithRationalHom σ).map φ = f) ↔
      ∀ p : CodimensionOnePoint X,
        (E.bundle.completedLocalLattice p).map
          (((WithRationalHom.fiberMap f).hom.hom.restrictScalars (X.stalkSubring p)).baseChange
            (X.completedStalkSubring p)) ≤ F.bundle.completedLocalLattice p := by
  exact (existsUnique_toWithRationalHom_map_eq_iff_existsUnique_genericFiber_map_eq f).trans
    (existsUnique_genericFiber_map_eq_iff_map_completedLocalLattice_le hX _)

/-- On an integral scheme of dimension at most one with faithfully flat completions at
codimension-one points, a rational horizontal isomorphism extends uniquely iff it identifies
the completed lattices at all such points. -/
theorem existsUnique_toWithRationalHom_mapIso_eq_iff_map_completedLocalLattice_eq
    (e : (toWithRationalHom σ).obj E ≅ (toWithRationalHom σ).obj F) :
    (∃! φ : E ≅ F, (toWithRationalHom σ).mapIso φ = e) ↔
      ∀ p : CodimensionOnePoint X,
        (E.bundle.completedLocalLattice p).map
          (((WithRationalHom.fiberMap e.hom).hom.hom.restrictScalars (X.stalkSubring p)).baseChange
            (X.completedStalkSubring p)) = F.bundle.completedLocalLattice p := by
  have h := existsUnique_genericFiber_mapIso_eq_iff_map_completedLocalLattice_eq hX
    (WithRationalHom.fiberIso e)
  rw [WithRationalHom.fiberIso_hom] at h
  exact (existsUnique_toWithRationalHom_mapIso_eq_iff_existsUnique_genericFiber_mapIso_eq e).trans h

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
