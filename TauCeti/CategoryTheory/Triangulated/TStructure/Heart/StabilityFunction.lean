/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.StabilityFunction
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.WeakStabilityFunction
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Stability functions on the heart of a t-structure

Let `t` be a t-structure on an essentially small triangulated category `C`, with heart `A`. An
additive map `W : K₀(C) →+ ℂ` gives an additive map `K₀(A) →+ ℂ`, its composite with the map
`K₀(A) →+ K₀(C)` induced by the inclusion. When the value of `W` at every nonzero object of `A` has
positive argument, this is a stability function on `A`. As a weak stability function it is the one
of `TauCeti.CategoryTheory.Triangulated.TStructure.Heart.WeakStabilityFunction`. Pre-stability
conditions are described through such functions in
`TauCeti.CategoryTheory.Triangulated.StabilityCondition.Heart`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.stabilityFunction`: the stability function on the heart
  of a t-structure given by an additive map `K₀(C) →+ ℂ`.

## Main results

* `CategoryTheory.Triangulated.TStructure.toWeakStabilityFunction_stabilityFunction`: as a weak
  stability function it is `CategoryTheory.Triangulated.TStructure.weakStabilityFunction`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Proposition 5.3.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

namespace CategoryTheory.Triangulated.TStructure

open TauCeti

variable [IsTriangulated C] (t : TStructure C) (W : TriangulatedK0.{w} C →+ ℂ)
  (hW : ∀ X, t.heart X → ¬ IsZero X → 0 < (W (TriangulatedK0.of X)).arg)

/-- The stability function on the heart of a t-structure `t` given by an additive map
`W : K₀(C) →+ ℂ` whose value at each nonzero object of the heart has positive argument: its central
charge is the composite of `W` with the map `K₀(A) →+ K₀(C)` induced by the inclusion of the
heart `A`. -/
noncomputable def stabilityFunction : StabilityFunction.{w} t.heart.FullSubcategory where
  centralCharge := W.comp t.heartToTriangulatedK0
  arg_pos X hX := by
    rw [AddMonoidHom.comp_apply, heartToTriangulatedK0_of]
    refine hW _ X.property ?_
    rw [← ObjectProperty.ι_obj]
    exact mt t.heart.ι.isZero_of_isZero_obj hX

/-- The central charge of `t.stabilityFunction W hW` is the composite of `W` with the map
`K₀(A) →+ K₀(C)`. -/
@[simp]
lemma stabilityFunction_centralCharge :
    (t.stabilityFunction W hW).centralCharge = W.comp t.heartToTriangulatedK0 :=
  (rfl)

/-- The central charge of an object `X` of the heart for `t.stabilityFunction W hW` is the value of
`W` at the class of `X` in `K₀(C)`. -/
lemma stabilityFunction_centralCharge_of (X : t.heart.FullSubcategory) :
    (t.stabilityFunction W hW).centralCharge (AbelianK0.of X) = W (TriangulatedK0.of X.obj) := by
  rw [stabilityFunction_centralCharge, AddMonoidHom.comp_apply, heartToTriangulatedK0_of]

/-- The stability function on the heart given by `W`, as a weak stability function, is the weak
stability function on the heart given by `W`. This is not a `simp` lemma: it would hide
`(t.stabilityFunction W hW).toWeakStabilityFunction` from the `simp` lemmas about it. -/
lemma toWeakStabilityFunction_stabilityFunction :
    (t.stabilityFunction W hW).toWeakStabilityFunction =
      t.weakStabilityFunction W fun X hX h ↦ hW X hX fun h₀ ↦
        h (by rw [TriangulatedK0.of_eq_zero_of_isZero h₀, map_zero]) := by
  ext1
  rw [StabilityFunction.toWeakStabilityFunction_centralCharge, stabilityFunction_centralCharge,
    weakStabilityFunction_centralCharge]

end CategoryTheory.Triangulated.TStructure
