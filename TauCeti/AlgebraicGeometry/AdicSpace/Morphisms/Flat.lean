/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flat morphisms of adic spaces

A morphism `f : X ⟶ Y` of adic spaces is *flat* (`TauCeti.AdicSpace.Flat`) if for every point `x`
of `X` the local homomorphism of stalks `𝒪_{Y,f(x)} → 𝒪_{X,x}` is flat. The stalks are taken as
rings, without topology.

## Main definitions

* `TauCeti.AdicSpace.Flat`: flat morphisms of adic spaces.

## Main results

* `TauCeti.AdicSpace.Flat.of_isOpenImmersion`: open immersions are flat.
* `TauCeti.AdicSpace.Flat.comp`: composites of flat morphisms are flat.
* `TauCeti.AdicSpace.Flat.isMultiplicative`: flatness contains the identities and is closed under
  composition.
* `TauCeti.AdicSpace.Flat.respectsIso`: flatness is invariant under isomorphisms of the source and
  of the target.

## References

* B. Zavyalov, *Quotients of admissible formal schemes and adic spaces by finite groups*,
  Appendix B.4.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.6.
-/

public section

open CategoryTheory

namespace TauCeti.AdicSpace

universe u

variable {X Y Z : AdicSpace.{u}}

/-- **Flat morphisms of adic spaces**: `f : X ⟶ Y` is *flat* if every stalk map
`𝒪_{Y,f(x)} → 𝒪_{X,x}` is a flat ring homomorphism.

The type is `MorphismProperty AdicSpace` written out, so that `Flat` is visibly
proposition-valued and its namespace hosts the dot-notation API below. -/
def Flat : ∀ ⦃X Y : AdicSpace.{u}⦄, (X ⟶ Y) → Prop := fun X _ f ↦
  ∀ x : X.obj, (f.hom.stalkMap x).hom.Flat

/-- Unfolding lemma for `TauCeti.AdicSpace.Flat`. -/
theorem flat_iff (f : X ⟶ Y) : Flat f ↔ ∀ x : X.obj, (f.hom.stalkMap x).hom.Flat :=
  Iff.rfl

/-- The stalk maps of a flat morphism are flat. -/
theorem Flat.stalkMap {f : X ⟶ Y} (hf : Flat f) (x : X.obj) : (f.hom.stalkMap x).hom.Flat :=
  hf x

/-- Open immersions of adic spaces are flat. -/
theorem Flat.of_isOpenImmersion (f : X ⟶ Y) [PreAdicSpace.IsOpenImmersion f.hom] : Flat f :=
  fun x ↦ .of_bijective (ConcreteCategory.bijective_of_isIso (f.hom.stalkMap x))

/-- Composites of flat morphisms of adic spaces are flat. -/
theorem Flat.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Flat f) (hg : Flat g) : Flat (f ≫ g) := by
  intro x
  rw [ObjectProperty.FullSubcategory.comp_hom, PreAdicSpace.stalkMap_comp]
  exact .comp (hg _) (hf x)

/-- Flatness is stable under composition, and identities are flat. -/
instance Flat.isMultiplicative : MorphismProperty.IsMultiplicative @Flat.{u} where
  id_mem X := by
    have : PreAdicSpace.IsOpenImmersion (𝟙 X : X ⟶ X).hom :=
      inferInstanceAs (PreAdicSpace.IsOpenImmersion (𝟙 X.obj))
    exact .of_isOpenImmersion _
  comp_mem _ _ hf hg := hf.comp hg

/-- Flatness is invariant under isomorphisms of the source and of the target. -/
instance Flat.respectsIso : MorphismProperty.RespectsIso @Flat.{u} := by
  have : MorphismProperty.IsStableUnderComposition @Flat.{u} :=
    Flat.isMultiplicative.toIsStableUnderComposition
  refine MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ e (_ : IsIso e) ↦ ?_
  have : IsIso e.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e))
  have : PreAdicSpace.IsOpenImmersion e.hom := .of_isIso _
  exact .of_isOpenImmersion e

end TauCeti.AdicSpace
