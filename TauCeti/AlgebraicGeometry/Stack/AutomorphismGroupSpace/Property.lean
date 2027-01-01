/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace.Point
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property

/-!
# Properties of the diagonal pass to the inertia and to automorphism group spaces

Let `X` be a stack in groupoids over schemes. The inertia projection `I_X ⟶ X` is a base change of
the diagonal of `X`, and the automorphism group space `G_x ⟶ T` of an object `x` over `T` is a base
change of the inertia projection. So every representable property of the diagonal, such as being
unramified, locally of finite type or a monomorphism, holds for both.

## Main results

* `TauCeti.AlgebraicGeometry.RepresentableProperty.inertia_π`: the inertia projection.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.automorphismGroupSpace_toBase`: automorphism
  group spaces.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.automorphismGroupHas_etaleLocal`: automorphism
  groups at points.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.RepresentableProperty

open _root_.AlgebraicGeometry StackInGroupoids

universe u

variable {P : MorphismProperty SchemePresheaf.{u}} {X : StackInGroupoids.{u}}

/-- If the diagonal of `X` has the representable property `P`, so does the inertia projection
`I_X ⟶ X`. -/
theorem inertia_π (h : RepresentableProperty P (diagonal X)) :
    RepresentableProperty P (inertia.π X) :=
  inertia.π_eq X ▸ h.baseChange (diagonal X)

/-- If the diagonal of `X` has the representable property `P`, then the structure morphism `G_x ⟶ T`
of the automorphism group space of every object `x` of `X` over a scheme `T` has `P`. -/
theorem automorphismGroupSpace_toBase (h : RepresentableProperty P (diagonal X)) {T : Scheme.{u}}
    (x : X.toSchPseudofunctor.obj (.mk (.op T))) : P (automorphismGroupSpace.toBase x).hom := by
  have hφ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((automorphismGroupSpace.toTwoFiberProduct x).app S).toFunctor.IsEquivalence :=
    (Hom.isFiberwiseEquiv_iff _).1 (automorphismGroupSpace.isFiberwiseEquiv_toTwoFiberProduct x)
      S.as.unop
  -- `G_x` presents `T ×_X I_X`. Isomorphic morphisms to the stack of a scheme are equal, since its
  -- fibres are discrete.
  refine ((representableProperty_iff _ _).1 h.inertia_π).2 (yonedaPoint x)
    (automorphismGroupSpace.toTwoFiberProduct x) _ hφ ?_
  rw [ofSheafMap_def]
  exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
    (automorphismGroupSpace.toTwoFiberProductCompFst x)

/-- If the diagonal of `X` has étale locally a property `Q` of morphisms of schemes, then the
automorphism group of `X` at each of its points has `Q` étale locally over the field of definition
of a representative. -/
theorem automorphismGroupHas_etaleLocal {Q : MorphismProperty Scheme.{u}}
    (h : RepresentableProperty (Spaces.EtaleLocal Q) (diagonal X))
    (p : X.toSchPseudofunctor.pointSet) :
    AutomorphismGroupHas (GroupSpaceProperty.etaleLocal Q) p := by
  obtain ⟨x, rfl⟩ := SchPseudofunctor.FieldValuedObject.toPoint_surjective _ p
  -- The structure morphism of `G_x` is by definition the projection of the presheaf of pairs.
  exact (automorphismGroupHas_iff_exists _).2
    ⟨x, rfl, (GroupSpaceProperty.etaleLocal_iff _ _).2 (h.automorphismGroupSpace_toBase x.obj)⟩

end TauCeti.AlgebraicGeometry.RepresentableProperty
