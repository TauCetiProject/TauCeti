/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Subring
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.RingTheory.OrderOfVanishing.Basic

/-!
# Lattice index and the order of the determinant

At a codimension-one point, the order of the determinant of an automorphism of a
function-field vector space is the index of the image of any full lattice in it.
-/

public section

open TopologicalSpace
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry

variable {X : Scheme} [IsIntegral X]

/-- An automorphism of a generic vector space changes any full lattice by the order
of its determinant at the codimension-one point. -/
theorem CodimensionOnePoint.lengthIndex_map_right_self_eq_ord_det
    [IsLocallyNoetherian X] (p : CodimensionOnePoint X) {V : Type*}
    [AddCommGroup V] [Module X.functionField V] [Module (X.stalkSubring p) V]
    [IsScalarTower (X.stalkSubring p) X.functionField V]
    (L : Submodule (X.stalkSubring p) V) [L.IsFullLattice X.functionField]
    (e : V ≃ₗ[X.functionField] V) :
    L.lengthIndex (L.map (e.toLinearMap.restrictScalars (X.stalkSubring p))) =
      X.ord (LinearEquiv.det e : X.functionField) p := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk (p : X)) := krullDimLE_of_coheight_le p.property.le
  have hd := Submodule.lengthIndex_map_right_self_eq_log_ordFrac_det X.functionField
    L e.isUnit_det'.ne_zero
  have ho := TauCeti.Ring.ordFrac_map_of_ringEquiv (X.stalkSubringEquiv p)
    (RingHom.id X.functionField) (fun b ↦ (Scheme.coe_stalkSubringEquiv_apply (p : X) b).symm)
    (LinearMap.det e.toLinearMap)
  rw [RingHom.id_apply] at ho
  rw [ho] at hd
  rw [X.ord_eq_unzero_ordHom p.property (LinearEquiv.det e).ne_zero, WithZero.toAdd_unzero_eq_log,
    LinearEquiv.coe_det, Scheme.ordHom]
  exact hd

end TauCeti.AlgebraicGeometry
