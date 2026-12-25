/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Heart

/-!
# Weak stability functions on the heart of a t-structure

Let `t` be a t-structure on an essentially small triangulated category `C`, with heart `A`. An
additive map `W : K₀(C) →+ ℂ` gives an additive map `K₀(A) →+ ℂ`, its composite with the map
`K₀(A) →+ K₀(C)` induced by the inclusion. When the value of `W` at every object of `A` is zero or
has positive argument, this is a weak stability function on `A`. Weak pre-stability conditions are
described through such functions in
`TauCeti.CategoryTheory.Triangulated.StabilityCondition.WeakPreStability.Heart`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.weakStabilityFunction`: the weak stability function on
  the heart of a t-structure given by an additive map `K₀(C) →+ ℂ`.

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  *Stability conditions in families*, Publ. Math. IHÉS 133 (2021), Lemma 14.4.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

namespace CategoryTheory.Triangulated.TStructure

open TauCeti

variable [IsTriangulated C] (t : TStructure C) (W : TriangulatedK0.{w} C →+ ℂ)
  (hW : ∀ X, t.heart X → W (TriangulatedK0.of X) ≠ 0 → 0 < (W (TriangulatedK0.of X)).arg)

/-- The weak stability function on the heart of a t-structure `t` given by an additive map
`W : K₀(C) →+ ℂ` whose value at each object of the heart is zero or has positive argument: its
central charge is the composite of `W` with the map `K₀(A) →+ K₀(C)` induced by the inclusion of the
heart `A`. -/
noncomputable def weakStabilityFunction : WeakStabilityFunction.{w} t.heart.FullSubcategory where
  centralCharge := W.comp t.heartToTriangulatedK0
  arg_pos X hX := by
    rw [AddMonoidHom.comp_apply, heartToTriangulatedK0_of] at hX ⊢
    exact hW _ X.property hX

/-- The central charge of `t.weakStabilityFunction W hW` is the composite of `W` with the map
`K₀(A) →+ K₀(C)`. -/
lemma weakStabilityFunction_centralCharge :
    (t.weakStabilityFunction W hW).centralCharge = W.comp t.heartToTriangulatedK0 :=
  (rfl)

/-- The central charge of an object `X` of the heart for `t.weakStabilityFunction W hW` is the
value of `W` at the class of `X` in `K₀(C)`. -/
@[simp]
lemma weakStabilityFunction_centralCharge_of (X : t.heart.FullSubcategory) :
    (t.weakStabilityFunction W hW).centralCharge (AbelianK0.of X) =
      W (TriangulatedK0.of X.obj) := by
  rw [weakStabilityFunction_centralCharge, AddMonoidHom.comp_apply, heartToTriangulatedK0_of]

end CategoryTheory.Triangulated.TStructure
