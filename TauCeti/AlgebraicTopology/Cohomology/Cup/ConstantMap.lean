/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The pullback of cohomology rings along a constant map

The constant map `X → Y` at a point `y` factors through a point, so its pullback
`H^*(Y; k) → H^*(X; k)` kills the classes of positive degree and sends a class of degree zero to its
value at `y`. This is the map on cohomology rings induced by the projection of a bundle on a fibre:
classes of the base restrict to constants on the fibres of a bundle over it.

## Main results

* `TopCat.singularCohomologyAlgHom_const`: the pullback of a class `x` along the constant map at
  `y` is the constant `x₀(y)`, where `x₀` is the component of degree zero of `x`.
-/

public section

noncomputable section

open CategoryTheory DirectSum MonoidalCategory

universe w

namespace TopCat

variable {k : Type w} [CommRing k] {X Y : TopCat.{w}}

/-- **The pullback along a constant map**: a class `x ∈ H^*(Y; k)` pulls back along the constant map
`X → Y` at `y` to the constant given by the value at `y` of its component of degree zero. In
particular classes of positive degree pull back to zero. -/
@[simp]
theorem singularCohomologyAlgHom_const (y : Y)
    (x : ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    singularCohomologyAlgHom (TopCat.const (X := X) y) x =
      algebraMap k _ (TauCeti.singularCohomologyZeroEval y (x 0)) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, DirectSum.zero_apply]
  | add x x' hx hx' => simp only [map_add, DirectSum.add_apply, hx, hx']
  | of n a =>
    rw [singularCohomologyAlgHom_of]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [DirectSum.of_eq_same, algebraMap_singularCohomology,
        TauCeti.singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul]
    · have h0 : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
          (M := 𝟙_ (ModuleCat.{w} k)) (TopCat.const (X := X) y) n = 0 :=
        singularCohomologyMap_eq_zero_of_nullhomotopic (by
          rw [show (TopCat.const (X := X) y).hom = ContinuousMap.const X y from
            ContinuousMap.ext fun _ ↦ TopCat.const_apply _ _]
          exact ContinuousMap.nullhomotopic_of_constant y) hn
      rw [h0, DirectSum.of_eq_of_ne _ _ _ hn.symm, map_zero, map_zero]
      -- The zero morphism of `ModuleCat` is the zero function.
      exact map_zero _

end TopCat
