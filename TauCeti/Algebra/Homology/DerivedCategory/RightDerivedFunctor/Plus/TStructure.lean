/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.TStructure.Induced
import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-!
# The bounded below right derived functor is left t-exact

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough injectives,
and let `RF : D⁺(C) ⥤ D⁺(D)` be its bounded below right derived functor. It is left t-exact for the
canonical t-structures (`CategoryTheory.Functor.leftTExact_rightDerivedFunctorPlus`). Indeed an
object with cohomology only in degrees `≥ n` is isomorphic to a complex of injective objects in
degrees `≥ n`, and `RF` is computed by applying `F` to it. No exactness of `F` is needed.

In terms of cohomology, for an object `X` of `D⁺(C)`:

* if `Hⁱ(X) = 0` for all `i < a`, then `Hⁱ(RF(X)) = 0` for all `i < a`
  (`CategoryTheory.Functor.isZero_homology_rightDerivedFunctorPlus_obj_of_forall_lt`);
* the map `Hⁱ(RF(τ_{≤ a} X)) ⟶ Hⁱ(RF(X))` induced by `τ_{≤ a} X ⟶ X` is an isomorphism for `i ≤ a`
  (`CategoryTheory.Functor.isIso_homologyFunctor_map_rightDerivedFunctorPlus_map_truncLEι_app`).

The unbounded right derived functor, which needs K-injective resolutions, preserves lower bounds by
`CategoryTheory.Functor.isGE_rightDerivedFunctor_obj`.

## References

* [Stacks Project, Lemma 13.16.1 (Tag 05TC)](https://stacks.math.columbia.edu/tag/05TC)
-/

public section

open CategoryTheory DerivedCategory Limits

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C] [HasDerivedCategory.{w} C]
  [Category* D] [Abelian D] [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]

/-- The bounded below right derived functor sends an object whose cohomology vanishes in degrees
below `n` to an object whose cohomology vanishes in degrees below `n`. -/
instance isGE_rightDerivedFunctorPlus_obj (X : Plus C) (n : ℤ) [X.IsGE n] :
    (F.rightDerivedFunctorPlus.obj X).IsGE n := by
  obtain ⟨L, _, ⟨e⟩⟩ := X.exists_injective_nonempty_iso n
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  -- `F(K)` is a complex in degrees `≥ n`, and it computes `RF(X)`
  have : TStructure.t.IsGE
      ((CochainComplex.Plus.ι D ⋙ Q).obj (F.mapCochainComplexPlus.obj K)) n := by
    dsimp [K]
    infer_instance
  rw [← Plus.isGE_ι_obj_iff]
  exact TStructure.t.isGE_of_iso ((Plus.QCompιIso D).symm.app (F.mapCochainComplexPlus.obj K) ≪≫
    Plus.ι.mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso e)) n

/-- **The bounded below right derived functor is left t-exact.** -/
instance leftTExact_rightDerivedFunctorPlus :
    F.rightDerivedFunctorPlus.LeftTExact Plus.TStructure.t Plus.TStructure.t :=
  .mk _ _ _ fun _ _ ↦ inferInstance

/-- If `Hⁱ(X) = 0` for all `i < a`, then `Hⁱ(RF(X)) = 0` for all `i < a`. -/
lemma isZero_homology_rightDerivedFunctorPlus_obj_of_forall_lt {X : Plus C} {a : ℤ}
    (hX : ∀ i < a, IsZero ((Plus.homologyFunctor C i).obj X)) {i : ℤ} (hi : i < a) :
    IsZero ((Plus.homologyFunctor D i).obj (F.rightDerivedFunctorPlus.obj X)) :=
  -- `Plus.homologyFunctor C i` is `Plus.ι ⋙ homologyFunctor C i` by definition
  have : X.IsGE a := (Plus.isGE_ι_obj_iff X a).1 ((isGE_iff _ a).2 hX)
  Plus.isZero_homology_of_isGE _ a i hi

/-- **The bounded below right derived functor commutes with truncation in low degrees.** For an
object `X` of the bounded below derived category, the map `Hⁱ(RF(τ_{≤ a} X)) ⟶ Hⁱ(RF(X))` induced
by `τ_{≤ a} X ⟶ X` is an isomorphism for `i ≤ a`. -/
lemma isIso_homologyFunctor_map_rightDerivedFunctorPlus_map_truncLEι_app (X : Plus C) {i a : ℤ}
    (hi : i ≤ a) :
    IsIso ((Plus.homologyFunctor D i).map
      (F.rightDerivedFunctorPlus.map ((Plus.TStructure.t.truncLEι a).app X))) :=
  have := F.leftTExact_rightDerivedFunctorPlus.comp (ObjectProperty.tExact_ι _ _).leftTExact
  -- `Plus.homologyFunctor D i` is `Plus.ι ⋙ homologyFunctor D i` by definition
  (F.rightDerivedFunctorPlus ⋙ Plus.ι).isIso_homologyFunctor_map_map_truncLEι_app
    Plus.TStructure.t X hi

end CategoryTheory.Functor
