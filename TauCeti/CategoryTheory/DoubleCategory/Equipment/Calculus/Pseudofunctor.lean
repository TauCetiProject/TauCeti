/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Transport

/-!
# Restriction and extension pseudofunctors

The loose hom-categories of an equipment vary contravariantly by restriction and covariantly
by extension along pairs of tight arrows. These actions are pseudofunctors: their coherence
comes from the cleavage and cocleavage of the source–target functor, transported along
`LooseArrow.fiberEquivLooseHom`. In particular, the restriction action is the pseudofunctor
of fibers expressed in loose hom-categories, rather than in the larger categories of fibers.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory Opposite PseudoDoubleCategoryStruct LooseArrow
open scoped CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  [IsEquipment D]

/-- Restriction as a contravariant pseudofunctor on pairs of tight objects, obtained from
the source–target cleavage by the equivalences between fibers and loose hom-categories. -/
-- Expose the object data so components have the concrete loose hom-category types.
@[expose]
noncomputable def restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  srcTgtCleavage.pseudofunctor.transport
    (fun p ↦ fiberEquivLooseHom p.unop.1 p.unop.2)

/-- Extension as a covariant pseudofunctor on pairs of tight objects, obtained from
the source–target cocleavage by the equivalences between fibers and loose hom-categories. -/
-- As for restriction, components use the concrete loose hom-category types.
@[expose]
noncomputable def extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  srcTgtCocleavage.pseudofunctor.transport (fun p ↦ fiberEquivLooseHom p.1 p.2)

@[simp]
theorem restrictPseudofunctor_obj (p : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.obj p = Cat.of (LooseHom p.as.unop.1 p.as.unop.2) := (rfl)

@[simp]
theorem extendPseudofunctor_obj (p : LocallyDiscrete (D × D)) :
    extendPseudofunctor.obj p = Cat.of (LooseHom p.as.1 p.as.2) := (rfl)

/-- The transported pullback functor is restriction along the two tight frames. -/
@[simp]
theorem restrictPseudofunctor_map_toFunctor {p q : LocallyDiscrete (D × D)ᵒᵖ}
    (f : p ⟶ q) :
    (restrictPseudofunctor.map f).toFunctor = restrictFunctor f.as.unop.1 f.as.unop.2 := by
  unfold restrictPseudofunctor
  -- The equivalences have fiber endpoints; matching transport reduces the fiber pseudofunctor.
  erw [Pseudofunctor.transport_map_toFunctor]
  simp only [Pseudofunctor.transport.equivalence]
  erw [fiberEquivLooseHom_inverse, fiberEquivLooseHom_functor]
  refine Functor.hext (fun n ↦ ?_) (fun n n' α ↦ ?_)
  · exact fiberToLooseHom_obj_mk (restrict f.as.unop.1 n f.as.unop.2)
  · erw [Functor.comp_map, Functor.comp_map, looseHomToFiber_map,
      srcTgtCleavage_pullback_map]
    exact (fiberToLooseHom_map_heq _).trans (by rfl)

/-- The transported pushforward functor is extension along the two tight frames. -/
@[simp]
theorem extendPseudofunctor_map_toFunctor {p q : LocallyDiscrete (D × D)} (f : p ⟶ q) :
    (extendPseudofunctor.map f).toFunctor = extendFunctor f.as.1 f.as.2 := by
  unfold extendPseudofunctor
  -- The equivalences have fiber endpoints; matching transport reduces the fiber pseudofunctor.
  erw [Pseudofunctor.transport_map_toFunctor]
  simp only [Pseudofunctor.transport.equivalence]
  erw [fiberEquivLooseHom_inverse, fiberEquivLooseHom_functor]
  refine Functor.hext (fun m ↦ ?_) (fun m m' α ↦ ?_)
  · exact fiberToLooseHom_obj_mk (extend f.as.1 m f.as.2)
  · erw [Functor.comp_map, Functor.comp_map, looseHomToFiber_map,
      srcTgtCocleavage_pushforward_map]
    exact (fiberToLooseHom_map_heq _).trans (by rfl)

end TauCeti.IsEquipment
