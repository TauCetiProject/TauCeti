/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Unramified
public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace.Point
public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace.Property
public import TauCeti.AlgebraicGeometry.Stack.DeligneMumford
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Diagonal

/-!
# The diagonal of a Deligne-Mumford stack is unramified

The diagonal of a Deligne-Mumford stack `X` is unramified. For an étale atlas `U ⟶ X`, the
projection `U ×_X U ⟶ U` is étale, so `U ×_X U ⟶ U × U` is unramified, and this is the base change
of the diagonal of `X` along the smooth cover `U × U ⟶ X × X`. This is the direction of Stacks,
Theorem 101.21.6 (06N3), which does not need a slice of a smooth atlas.

The automorphism group space of every object of `X` is a base change of the inertia of `X`, hence of
the diagonal. So the automorphism groups of the objects of a Deligne-Mumford stack are unramified,
in particular those of its field-valued points.

## Main results

* `TauCeti.AlgebraicGeometry.IsDeligneMumford.unramifiedSpace_diagonal`: the diagonal is
  unramified.
* `TauCeti.AlgebraicGeometry.IsDeligneMumford.unramifiedSpace_toBase`: automorphism group spaces are
  unramified over the base.
* `TauCeti.AlgebraicGeometry.IsDeligneMumford.automorphismGroupHas_unramified`: the automorphism
  group at every point is unramified.

## References

* [Stacks Project, Theorem 101.21.6](https://stacks.math.columbia.edu/tag/06N3)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.IsDeligneMumford

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {X : StackInGroupoids.{u}}

/-- **The diagonal of a Deligne-Mumford stack is unramified.** -/
@[stacks 06N3 "a Deligne-Mumford stack has an unramified diagonal"]
theorem unramifiedSpace_diagonal (hX : IsDeligneMumford X) :
    RepresentableProperty Spaces.UnramifiedSpace (StackInGroupoids.diagonal X) := by
  obtain ⟨U, a, ha⟩ := hX.atlas
  -- `U ×_X U ⟶ U × U ⟶ U` is étale, so its first factor is unramified.
  have h := (StackInGroupoids.representableProperty_fst_prodPair_comp_fst_iff a a).2
    ((ha.etale.baseChange a).of_le fun _ _ _ ↦ Spaces.UnramifiedSpace.of_etale)
  have h' := RepresentableProperty.of_comp_ofSheafMap (.yoneda_obj _) (.yoneda_obj _)
    (hX.diagonal.baseChange _) _ h
  rw [Spaces.unramifiedSpace_def] at h' ⊢
  exact (ha.smoothAtlas.representableProperty_diagonal_iff hX.diagonal).2 h'

/-- **Automorphism group spaces are unramified.** For an object `x` over a scheme `T` of a
Deligne-Mumford stack, the automorphism group space `G_x ⟶ T` is unramified. -/
theorem unramifiedSpace_toBase (hX : IsDeligneMumford X) {T : Scheme.{u}}
    (x : X.toSchPseudofunctor.obj (.mk (.op T))) :
    Spaces.UnramifiedSpace (StackInGroupoids.automorphismGroupSpace.toBase x).hom :=
  hX.unramifiedSpace_diagonal.automorphismGroupSpace_toBase x

/-- **Automorphism groups of points are unramified.** The automorphism group of a Deligne-Mumford
stack at each of its points is unramified over the field of definition of a representative. -/
theorem automorphismGroupHas_unramified (hX : IsDeligneMumford X)
    (p : X.toSchPseudofunctor.pointSet) :
    StackInGroupoids.AutomorphismGroupHas (GroupSpaceProperty.etaleLocal @Unramified) p :=
  -- The structure morphism of `G_x` is by definition the projection of the presheaf of pairs.
  (StackInGroupoids.automorphismGroupHas_iff_forall
    GroupSpaceProperty.isInvariant_etaleLocal_unramified hX.diagonal p).2 fun x _ ↦
      (GroupSpaceProperty.etaleLocal_iff _ _).2
        (Spaces.unramifiedSpace_def ▸ hX.unramifiedSpace_toBase x.obj)

end TauCeti.AlgebraicGeometry.IsDeligneMumford
