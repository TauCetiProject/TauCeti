/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import Mathlib.Tactic.Bound.Init
import TauCeti.GroupTheory.PresentedGroup

/-!
# The attaching word of a closed orientable handle polygon

For positive genus, the boundary read in traversal order has the blocks `aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹` in
increasing handle order.
With Mathlib's fundamental-group multiplication (`FundamentalGroup.mul_def`), the last edge
traversed is the leftmost factor. The native word therefore has blocks `Bᵢ⁻¹ Aᵢ⁻¹ Bᵢ Aᵢ` in
decreasing handle order.

The native relator is the inverse of `orientableRelator g 0`, so the native presentation
`nativeBoundaryEquivOrientable` preserves the generators. The equivalence
`orientableEquivGeometricBoundary` then sends each generator to the inverse of the corresponding
geometric generator. The comparison `generatorInversion_nativeBoundaryRelator` holds already in the
free group.

## References

* TeichmullerGeometry §4.3.
* A. Hatcher, *Algebraic Topology*, Proposition 1.26(a) and the surface example on pp. 50–51.
* The normal-closure and presentation comparisons adapt shuxuezhuyi's
  [`HandleRelatorAlgebra.lean`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/Genus/HandleRelatorAlgebra.lean)
  under the [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open MulOpposite

namespace TauCeti.SurfaceGroup

open _root_.FreeGroup (of)

universe u

variable {G : Type u} [Group G] {g : ℕ}

/-- The handle boundary word for a group whose multiplication composes paths in reverse traversal
order. The ordered commutator product is taken in the opposite group. -/
def nativeBoundaryWord (a b : Fin g → G) : G :=
  unop (commutatorProduct g fun i ↦ (op (a i), op (b i)))

/-- The native boundary word becomes the traversal-order commutator product in the opposite
group. -/
theorem op_nativeBoundaryWord (a b : Fin g → G) :
    op (nativeBoundaryWord a b) = commutatorProduct g fun i ↦ (op (a i), op (b i)) :=
  op_unop _

/-- The native boundary word is the inverse of the closed orientable surface word. -/
theorem nativeBoundaryWord_eq_inv (a b : Fin g → G) :
    nativeBoundaryWord a b = (orientableWord a b Fin.elim0)⁻¹ := by
  apply op_injective
  rw [op_nativeBoundaryWord, ← orientableWord_inv_eq_commutatorProduct]
  change _ = (MulEquiv.inv' G).toMonoidHom (orientableWord a b Fin.elim0)
  rw [map_orientableWord]
  congr 1
  funext j
  exact j.elim0

/-- In the native word the order of both the edges and the handles is reversed. -/
theorem nativeBoundaryWord_def (a b : Fin g → G) :
    nativeBoundaryWord a b = (List.ofFn fun i ↦ (b i)⁻¹ * (a i)⁻¹ * b i * a i).reverse.prod := by
  simp [nativeBoundaryWord_eq_inv, orientableWord_def, List.prod_inv_reverse,
    List.map_ofFn, Function.comp_def, mul_assoc]

/-- The first-traverse relator in the free group on the handle generators. -/
def geometricBoundaryRelator (g : ℕ) : FreeGroup (OrientableGenerator g 0) :=
  commutatorProduct g fun i ↦ (of (.a i), of (.b i))

theorem geometricBoundaryRelator_def (g : ℕ) :
    geometricBoundaryRelator g = commutatorProduct g fun i ↦ (of (.a i), of (.b i)) := (rfl)

/-- The relator read with native loop multiplication, in the free group on the handle
generators. -/
def nativeBoundaryRelator (g : ℕ) : FreeGroup (OrientableGenerator g 0) :=
  nativeBoundaryWord (fun i ↦ of (.a i)) (fun i ↦ of (.b i))

theorem nativeBoundaryRelator_def (g : ℕ) :
    nativeBoundaryRelator g = nativeBoundaryWord (fun i ↦ of (.a i)) (fun i ↦ of (.b i)) := (rfl)

/-- The native boundary relator is the inverse of the defining closed orientable relator. -/
theorem nativeBoundaryRelator_eq_inv (g : ℕ) :
    nativeBoundaryRelator g = (orientableRelator g 0)⁻¹ := by
  rw [nativeBoundaryRelator_def, nativeBoundaryWord_eq_inv, orientableRelator_def]
  congr 2
  funext j
  exact j.elim0

/-- Inversion of each free generator sends the defining closed orientable relator to the
traversal-order relator. -/
theorem generatorInversion_orientableRelator (g : ℕ) :
    FreeGroup.generatorInversion (orientableRelator g 0) = geometricBoundaryRelator g := by
  rw [orientableRelator_def, geometricBoundaryRelator_def,
    ← orientableWord_inv_eq_commutatorProduct]
  change FreeGroup.generatorInversion.toMonoidHom (orientableWord _ _ _) = _
  rw [map_orientableWord]
  simp only [MulEquiv.coe_toMonoidHom, FreeGroup.generatorInversion_of]
  congr 1
  funext j
  exact j.elim0

/-- Sending native free generators to the inverses of the geometric ones sends the native
boundary relator to the inverse of the geometric relator. -/
theorem generatorInversion_nativeBoundaryRelator (g : ℕ) :
    FreeGroup.generatorInversion (nativeBoundaryRelator g) = (geometricBoundaryRelator g)⁻¹ := by
  rw [nativeBoundaryRelator_eq_inv, map_inv, generatorInversion_orientableRelator]

/-- The native boundary relator and the defining closed orientable relator have the same
normal closure. -/
theorem normalClosure_nativeBoundaryRelator (g : ℕ) :
    Subgroup.normalClosure {nativeBoundaryRelator g} =
      Subgroup.normalClosure {orientableRelator g 0} := by
  rw [nativeBoundaryRelator_eq_inv,
    ← Subgroup.normalClosure_closure_eq_normalClosure (s := {(orientableRelator g 0)⁻¹}),
    Subgroup.closure_singleton_inv, Subgroup.normalClosure_closure_eq_normalClosure]

/-- The native boundary presentation identifies with the closed orientable surface group
by preserving each generator. -/
def nativeBoundaryEquivOrientable (g : ℕ) :
    PresentedGroup {nativeBoundaryRelator g} ≃* Orientable g 0 :=
  PresentedGroup.equivOfNormalClosureEq (normalClosure_nativeBoundaryRelator g)

@[simp]
theorem nativeBoundaryEquivOrientable_mk (g : ℕ) (w : FreeGroup (OrientableGenerator g 0)) :
    nativeBoundaryEquivOrientable g (PresentedGroup.mk {nativeBoundaryRelator g} w) =
      PresentedGroup.mk {orientableRelator g 0} w :=
  PresentedGroup.equivOfNormalClosureEq_mk _ _

@[simp]
theorem nativeBoundaryEquivOrientable_of (g : ℕ) (x : OrientableGenerator g 0) :
    nativeBoundaryEquivOrientable g (PresentedGroup.of x) =
      (PresentedGroup.of x : Orientable g 0) :=
  PresentedGroup.equivOfNormalClosureEq_of _ _

/-- The closed orientable surface group identifies with the traversal-order presentation by
sending each generator to the inverse of the corresponding geometric generator. -/
def orientableEquivGeometricBoundary (g : ℕ) :
    Orientable g 0 ≃* PresentedGroup {geometricBoundaryRelator g} := by
  refine QuotientGroup.congr (Subgroup.normalClosure {orientableRelator g 0})
    (Subgroup.normalClosure {geometricBoundaryRelator g}) FreeGroup.generatorInversion ?_
  rw [Subgroup.map_normalClosure _ _ FreeGroup.generatorInversion.surjective, Set.image_singleton]
  change Subgroup.normalClosure {FreeGroup.generatorInversion (orientableRelator g 0)} = _
  rw [generatorInversion_orientableRelator]

@[simp]
theorem orientableEquivGeometricBoundary_mk (g : ℕ) (w : FreeGroup (OrientableGenerator g 0)) :
    orientableEquivGeometricBoundary g (PresentedGroup.mk {orientableRelator g 0} w) =
      PresentedGroup.mk {geometricBoundaryRelator g} (FreeGroup.generatorInversion w) :=
  QuotientGroup.congr_mk' _ _ _ _ _

@[simp]
theorem orientableEquivGeometricBoundary_of (g : ℕ) (x : OrientableGenerator g 0) :
    orientableEquivGeometricBoundary g (PresentedGroup.of x) =
      (PresentedGroup.of x)⁻¹ := by
  simpa only [PresentedGroup.of, FreeGroup.generatorInversion_of, map_inv] using
    orientableEquivGeometricBoundary_mk g (of x)

end TauCeti.SurfaceGroup
