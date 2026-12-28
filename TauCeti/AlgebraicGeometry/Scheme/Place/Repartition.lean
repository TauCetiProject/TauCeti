/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Place.Injective
public import TauCeti.FieldTheory.FunctionField.Repartition.Basic

/-!
# The repartition of a rational function outside an open subset

Let `X` be an integral scheme over a field `k`, with Noetherian underlying space and discrete
valuation rings at its codimension-one points, and let `V` be an open subset of `X`. This file
defines the repartition equal to a rational function `f` at the places of the codimension-one points
outside `V` and to zero at every other place. Applied to the coefficient of a differential in a
basis `dt`, it is used to represent a Mayer–Vietoris class on a curve by a repartition.

## Main declarations

* `AlgebraicGeometry.Scheme.Opens.repartitionOutside`: the `k`-linear map sending `f` to this
  repartition;
* `AlgebraicGeometry.Scheme.Opens.repartitionOutside_apply`: its entry at an arbitrary place;
* `AlgebraicGeometry.Scheme.Opens.repartitionOutside_apply_toPlace_of_mem` and
  `AlgebraicGeometry.Scheme.Opens.repartitionOutside_apply_toPlace_of_notMem`: its entry is `0` at
  the place of a codimension-one point of `V`, for separated `X`, and `f` at the place of a
  codimension-one point outside `V`.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II, Section 5, for repartitions.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Definition 1.5.2, for repartitions.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Opens

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [TopologicalSpace.NoetherianSpace X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

open Classical in
/-- The repartition with entry `f` at the places of the codimension-one points outside an open
subset `V`, and `0` at every other place, as a `k`-linear map in the rational function `f`. -/
def repartitionOutside (V : X.Opens) :
    X.functionField →ₗ[k] ↥(repartitionSpace k X.functionField) :=
  LinearMap.codRestrict _
    (LinearMap.pi fun P ↦ if ∃ y : CodimensionOnePoint X, (y : X) ∉ V ∧
      X.toPlace (k := k) (y : X) = P then LinearMap.id else 0) fun f ↦ by
    -- `f` is regular on a nonempty open subset, which misses finitely many codimension-one points.
    obtain ⟨U, hU, a, rfl⟩ := X.presheaf.exists_germ_eq f
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    refine mem_repartitionSpace_iff_finite.mpr
      (((CodimensionOnePoint.finite_setOfPred_notMem U).image fun y : CodimensionOnePoint X ↦
        X.toPlace (k := k) (y : X)).subset fun P hP ↦ ?_)
    rw [Set.mem_ofPred_eq, LinearMap.pi_apply] at hP
    split_ifs at hP with h
    · obtain ⟨y, -, rfl⟩ := h
      refine ⟨y, fun hy ↦ hP ?_, rfl⟩
      rw [LinearMap.id_apply, ← X.algebraMap_germ_eq_germToFunctionField hy,
        ← Place.mem_integers_iff]
      exact X.algebraMap_stalk_mem_toPlace_integers (y : X) _
    · simp at hP

open Classical in
/-- The entry of `V.repartitionOutside f` at a place `P` is `f` if `P` is the place of a
codimension-one point outside `V`, and `0` otherwise. -/
theorem repartitionOutside_apply (V : X.Opens) (f : X.functionField)
    (P : Place k X.functionField) :
    (V.repartitionOutside (k := k) f : Place k X.functionField → X.functionField) P =
      if ∃ y : CodimensionOnePoint X, (y : X) ∉ V ∧ X.toPlace (k := k) (y : X) = P
        then f else 0 := by
  rw [repartitionOutside, LinearMap.codRestrict_apply, LinearMap.pi_apply]
  split_ifs
  · rw [LinearMap.id_apply]
  · rw [LinearMap.zero_apply]

/-- On a separated scheme, at the place of a codimension-one point of `V`, the repartition
`V.repartitionOutside f` has entry `0`. -/
@[simp]
theorem repartitionOutside_apply_toPlace_of_mem [X.IsSeparated] (V : X.Opens)
    (f : X.functionField) {y : CodimensionOnePoint X} (hy : (y : X) ∈ V) :
    (V.repartitionOutside (k := k) f : Place k X.functionField → X.functionField)
      (X.toPlace (k := k) (y : X)) = 0 := by
  rw [repartitionOutside_apply, ite_eq_right]
  exact fun ⟨_, hz, h⟩ ↦ hz (toPlace_eq_iff.mp h ▸ hy)

/-- At the place of a codimension-one point outside `V`, the repartition `V.repartitionOutside f`
has entry `f`. -/
@[simp]
theorem repartitionOutside_apply_toPlace_of_notMem (V : X.Opens)
    (f : X.functionField) {y : CodimensionOnePoint X} (hy : (y : X) ∉ V) :
    (V.repartitionOutside (k := k) f : Place k X.functionField → X.functionField)
      (X.toPlace (k := k) (y : X)) = f := by
  rw [repartitionOutside_apply, ite_eq_left ⟨y, hy, rfl⟩]

end

end AlgebraicGeometry.Scheme.Opens
