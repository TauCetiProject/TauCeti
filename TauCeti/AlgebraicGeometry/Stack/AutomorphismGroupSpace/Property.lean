/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp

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

/-- Let `P` respect isomorphisms and be tested on schemes over the target. If the diagonal of `X`
has the representable property `P`, then the structure morphism `G_x ⟶ T` of the automorphism group
space of every object `x` of `X` over a scheme `T` has `P`. -/
theorem automorphismGroupSpace_toBase [P.RespectsIso] [Spaces.IsTestedOnSchemes P]
    (h : RepresentableProperty P (diagonal X)) {T : Scheme.{u}}
    (x : X.toSchPseudofunctor.obj (.mk (.op T))) : P (automorphismGroupSpace.toBase x).hom := by
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((automorphismGroupSpace.toTwoFiberProduct x).app S).toFunctor.IsEquivalence :=
    (Hom.isFiberwiseEquiv_iff _).1 (automorphismGroupSpace.isFiberwiseEquiv_toTwoFiberProduct x)
      S.as.unop
  refine (representableProperty_ofSheafMap_iff_of_isAlgebraicSpace
    (automorphismGroupSpace.isAlgebraicSpace x h.isRepresentableBySpaces) (.yoneda_obj T) _).1 ?_
  rw [ofSheafMap_def]
  exact (representableProperty_iff_of_sourceEquiv (automorphismGroupSpace.toTwoFiberProduct x)
    (automorphismGroupSpace.toTwoFiberProductCompFst x).symm).2
      (h.inertia_π.baseChange (yonedaPoint x))

end TauCeti.AlgebraicGeometry.RepresentableProperty
