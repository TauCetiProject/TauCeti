/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.ResidueDegree

/-!
# Residue fields at closed points are finite over global functions

Let `f : X ⟶ Y` be a morphism locally of finite type to an affine Jacobson scheme, for instance a
scheme of finite type over a field. The residue field `κ(x)` at a closed point `x` of `X` is a
finite extension of the residue field of its image (Hilbert's Nullstellensatz), so evaluation
at `x` makes `κ(x)` a finite algebra over the global functions of `X`. For the extension
`κ(f x) ⟶ κ(x)` at a closed point no hypothesis on `Y` is needed: it is finite since `κ(x)` is of
finite type over `κ(f x)`, so the residue degree at a closed point is nonzero.

This is the finiteness that bounds the jump `dim H⁰(X, 𝒪_X(D + x)) - dim H⁰(X, 𝒪_X(D))` by the
degree of a closed point `x` of a curve.

In the specialization order, in which the generic points are maximal, the closed points are the
points of height zero.

## Main declarations

* `AlgebraicGeometry.Scheme.height_eq_zero_iff_isClosed_singleton`: a point has height zero exactly
  when it is closed;
* `AlgebraicGeometry.Scheme.finite_Γevaluation_of_isClosed`: the evaluation map
  `Γ(X, ⊤) ⟶ κ(x)` at a closed point is finite;
* `AlgebraicGeometry.Scheme.Hom.finite_residueFieldMap_of_isClosed`: for `f` locally of finite
  type, with no hypothesis on its target, the extension `κ(f x) ⟶ κ(x)` at a closed point is
  finite;
* `AlgebraicGeometry.Scheme.Hom.residueDegree_ne_zero_of_isClosed`: hence the residue degree
  `[κ(x) : κ(f x)]` at a closed point is finite and nonzero.

The input is Mathlib's `isFinite_iff_locallyOfFiniteType_of_jacobsonSpace`, applied to
`Spec κ(x) ⟶ X ⟶ Y` for the global functions and to `Spec κ(x) ⟶ Spec κ(f x)` for the residue
field extension, as in Mathlib's `AlgebraicGeometry.residueFieldIsoBase`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- A point of a scheme has height zero in the specialization order exactly when it is closed. -/
theorem _root_.AlgebraicGeometry.Scheme.height_eq_zero_iff_isClosed_singleton {X : Scheme.{u}}
    {x : X} : Order.height x = 0 ↔ IsClosed {x} := by
  refine ⟨fun h ↦ isClosed_of_closure_subset fun w hw ↦ ?_, Scheme.height_of_isClosed⟩
  have hwx : w ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hw)
  exact (Scheme.le_iff_specializes.mp (Order.height_eq_zero.mp h hwx)).antisymm
    (Scheme.le_iff_specializes.mp hwx) |>.eq

/-- At a closed point `x` of a scheme locally of finite type over an affine Jacobson scheme, the
residue field `κ(x)` is a finite algebra over the global functions via evaluation at `x`. -/
theorem _root_.AlgebraicGeometry.Scheme.finite_Γevaluation_of_isClosed {X Y : Scheme.{u}}
    [IsAffine Y] [JacobsonSpace Y] (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X}
    (hx : IsClosed {x}) : (X.Γevaluation x).hom.Finite := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  -- Since `Y` is affine, `Spec κ(x) ⟶ Y` factors through `Spec Γ(X, ⊤)`; the first factor is
  -- `Spec` of evaluation at `x`, and it is finite because the second factor is separated.
  have : IsFinite ((X.fromSpecResidueField x ≫ X.toSpecΓ) ≫ Spec.map f.appTop) := by
    rw [Category.assoc, ← Scheme.toSpecΓ_naturality, ← Category.assoc]
    infer_instance
  have : IsFinite (X.fromSpecResidueField x ≫ X.toSpecΓ) :=
    IsFinite.of_comp _ (Spec.map f.appTop)
  rw [Scheme.fromSpecResidueField, Category.assoc, Scheme.fromSpecStalk_toSpecΓ,
    ← Spec.map_comp] at this
  exact (IsFinite.SpecMap_iff _).mp this

/-- At a closed point `x` of `X`, the residue field extension `κ(f x) ⟶ κ(x)` of a morphism
`f : X ⟶ Y` locally of finite type is finite: `κ(x)` is of finite type over `κ(f x)`, hence
finite by Zariski's lemma. No hypothesis on `Y` is needed. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.finite_residueFieldMap_of_isClosed {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x}) :
    (f.residueFieldMap x).hom.Finite := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : LocallyOfFiniteType (Spec.map (f.residueFieldMap x) ≫ Y.fromSpecResidueField (f x)) := by
    rw [f.SpecMap_residueFieldMap_fromSpecResidueField x]
    infer_instance
  have := locallyOfFiniteType_of_comp (Spec.map (f.residueFieldMap x)) (Y.fromSpecResidueField _)
  exact (IsFinite.SpecMap_iff _).mp (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr this)

/-- At a closed point `x` of a scheme locally of finite type over a scheme `Y`, the residue field
extension `κ(f x) ⟶ κ(x)` is finite, so its residue degree is nonzero. For a scheme of finite type
over a field `k` this says that closed points have finite degree over `k`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.residueDegree_ne_zero_of_isClosed
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x}) :
    f.residueDegree x ≠ 0 :=
  (f.residueDegree_ne_zero_iff x).mpr (f.finite_residueFieldMap_of_isClosed hx)

end AlgebraicGeometry

end TauCeti
