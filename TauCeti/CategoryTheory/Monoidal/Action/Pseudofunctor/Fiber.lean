/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Pseudofunctor.Basic

/-!
# The action on a fibre of a pseudofunctor

Let `F : LocallyDiscrete D ⥤ᵖ Cat` be a pseudofunctor, `d` an object of `D`, and `ρ` a homomorphism
from a monoid `H` to `End d`. Then `H` acts on the category `F(d)`: the element `h` acts by the
functor `F(ρ h)`, and the associator and the unitor of the action are the composition and unit
comparisons of `F`.

The action depends on `F` and `ρ`, which cannot be recovered from the category `F(d)`. So the action
is an instance on the type synonym `F.ActionFiber ρ` of `F(d)`. Its equivariant objects, in the
sense of `TauCeti.EquivariantObject H (F.ActionFiber ρ)`, are the `H`-equivariant objects of the
fibred category given by `F`.

For `D = Cᵒᵖ` a homomorphism `H →* End (op X)` is a right action of `H` on the object `X` of `C`,
and `h` acts on `F(X)` by pullback along `X ⟶ X`, `x ↦ x h`.

The equations `CategoryTheory.Pseudofunctor.actionFiber_actionObj`, `actionFiber_actionHomRight`,
`actionFiber_actionAssocIso` and `actionFiber_actionUnitIso` express the action by `F`. Their
right-hand sides are objects, morphisms and isomorphisms of `F(d)` and not of the type synonym. So
they are not `simp` lemmas: after rewriting with them, general lemmas like `Iso.hom_inv_id` no
longer apply in `F.ActionFiber ρ`. The `simp` lemmas for equivariant objects are stated in `F(d)`,
in `TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Fiber`.

## Main definitions

* `CategoryTheory.Pseudofunctor.ActionFiber F ρ`: the category `F(d)` with its action of `H`.

## References

* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004], §3.8, for equivariant objects in fibred categories.
-/

public section

universe u v' u'

namespace CategoryTheory.Pseudofunctor

open Bicategory MonoidalCategory MonoidalLeftAction

variable {D : Type*} [Category* D] (F : LocallyDiscrete D ⥤ᵖ Cat.{v', u'}) {d : D}
  {H : Type u} [Monoid H] (ρ : H →* End d)

/-- The category `F(d)`, with the action of a monoid `H` through a homomorphism `ρ : H →* End d`. -/
@[expose]
def ActionFiber (_ρ : H →* End d) : Type u' :=
  F.obj ⟨d⟩

instance : Category.{v'} (F.ActionFiber ρ) :=
  inferInstanceAs (Category (F.obj ⟨d⟩))

/-- The action of `H` on `F(d)` in which `h` acts by the functor `F(ρ h)`. -/
instance : MonoidalLeftAction (Discrete H) (F.ActionFiber ρ) :=
  ((SingleObj.functor ρ).toPseudofunctor.comp F).monoidalLeftAction

variable {ρ}

/-- The element `h` acts on objects of `F(d)` by the functor `F(ρ h)`. -/
lemma actionFiber_actionObj (c : Discrete H) (M : F.ActionFiber ρ) :
    c ⊙ₗ M = (F.map (ρ c.as).asHom.toLoc).toFunctor.obj M :=
  rfl

/-- The element `h` acts on morphisms of `F(d)` by the functor `F(ρ h)`. -/
lemma actionFiber_actionHomRight (c : Discrete H) {M N : F.ActionFiber ρ} (f : M ⟶ N) :
    c ⊴ₗ f = (F.map (ρ c.as).asHom.toLoc).toFunctor.map f :=
  rfl

/-- The associator of the action on `F(d)` is the composition comparison of `F`. -/
lemma actionFiber_actionAssocIso (c c' : Discrete H) (M : F.ActionFiber ρ) :
    αₗ c c' M =
      (Cat.Hom.toNatIso (F.mapComp' (ρ c'.as).asHom.toLoc (ρ c.as).asHom.toLoc
        (ρ (c ⊗ c').as).asHom.toLoc (by simp [← Quiver.Hom.comp_toLoc]))).app M :=
  -- By definition `αₗ c c'` is given by `mapComp c' c` of the composite pseudofunctor, where the
  -- composite of `c'` and `c` in `SingleObj H` is the tensor product `c ⊗ c'` in `Discrete H`.
  congrArg (fun e ↦ (Cat.Hom.toNatIso e).app M)
    ((SingleObj.functor ρ).toPseudofunctor.comp_mapComp_eq_mapComp' F
      (a := ⟨SingleObj.star H⟩) (b := ⟨SingleObj.star H⟩) (c := ⟨SingleObj.star H⟩) c' c)

/-- The unitor of the action on `F(d)` is the unit comparison of `F`. -/
lemma actionFiber_actionUnitIso (M : F.ActionFiber ρ) :
    λₗ[Discrete H] M =
      (Cat.Hom.toNatIso (F.mapId' (ρ 1).asHom.toLoc (by simp))).app M :=
  -- By definition `λₗ` is given by `mapId` of the composite pseudofunctor, where the identity of
  -- `SingleObj H` is the tensor unit of `Discrete H`.
  congrArg (fun e ↦ (Cat.Hom.toNatIso e).app M)
    ((SingleObj.functor ρ).toPseudofunctor.comp_mapId_eq_mapId' F ⟨SingleObj.star H⟩)

end CategoryTheory.Pseudofunctor
