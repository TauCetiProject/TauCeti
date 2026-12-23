/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# The bounded derived category of finitely generated modules

Let `A` be a left Noetherian ring small in the module universe. The inclusion of
finitely generated left modules into all left modules induces a fully faithful
triangle functor from the bounded derived category into the unbounded derived category.
The functor `TauCeti.FGModuleCat.toBoundedFiniteCohomology` gives a triangle equivalence
with the full subcategory of cohomologically bounded objects with finitely generated
cohomology. This subcategory is triangulated because finite modules are closed under
kernels, cokernels and extensions. No finiteness of projective dimension is required.

## References

* H. Krause, *Homological Theory of Representations* (2021), Proposition 9.2.10,
  applied to the opposite ring for left modules.
* J. Rickard, *Morita theory for derived categories* (1989), Proposition 8.1.
-/

public section

namespace TauCeti.FGModuleCat

open CategoryTheory _root_.DerivedCategory

universe u v w w'

variable (A : Type u) [Ring A] [IsNoetherianRing A]
  [HasDerivedCategory.{w} (FGModuleCat.{v} A)] [HasDerivedCategory.{w'} (ModuleCat.{v} A)]

/-- The canonical functor from the bounded derived category of finite modules to
the unbounded derived category of all modules. -/
noncomputable abbrev boundedDerivedInclusion :
    Bounded (FGModuleCat.{v} A) ⥤ DerivedCategory (ModuleCat.{v} A) :=
  Bounded.ι ⋙ (forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)).mapDerivedCategory

variable [Small.{v} A]

/-- For a left Noetherian `v`-small ring, the canonical functor from the bounded derived
category of finite modules to the derived category of all modules is fully faithful. -/
noncomputable def fullyFaithfulBoundedDerivedInclusion :
    (boundedDerivedInclusion.{u, v, w, w'} A).FullyFaithful :=
  let F := forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)
  have := hasExt_of_hasDerivedCategory (FGModuleCat.{v} A)
  have := hasExt_of_hasDerivedCategory (ModuleCat.{v} A)
  F.fullyFaithfulBoundedιCompMapDerivedCategory F.mapExt_bijective_of_preservesProjectiveObjects

instance : (boundedDerivedInclusion.{u, v, w, w'} A).Full :=
  (fullyFaithfulBoundedDerivedInclusion A).full

instance : (boundedDerivedInclusion.{u, v, w, w'} A).Faithful :=
  (fullyFaithfulBoundedDerivedInclusion A).faithful

/-- The essential image is cut out by boundedness and finite generation of cohomology. -/
theorem essImage_boundedDerivedInclusion :
    (boundedDerivedInclusion.{u, v, w, w'} A).essImage =
      TStructure.t.bounded ⊓ homologyIn (ModuleCat.isFG A) := by
  let F := forget₂ (FGModuleCat.{v} A) (ModuleCat.{v} A)
  -- The full-subcategory `HasForget₂` instance defines `F` as `(ModuleCat.isFG A).ι`.
  have he : F.essImage = ModuleCat.isFG A :=
    (ModuleCat.isFG.{v} A).essImage_ι.trans (ModuleCat.isFG A).isoClosure_eq_self
  exact F.essImage_boundedι_comp_mapDerivedCategory.trans (by rw [he])

/-- An object comes from a bounded complex of finite modules exactly when its cohomology
is bounded and degreewise finitely generated. -/
theorem mem_essImage_boundedDerivedInclusion_iff (X : DerivedCategory (ModuleCat.{v} A)) :
    (boundedDerivedInclusion.{u, v, w, w'} A).essImage X ↔
      TStructure.t.bounded X ∧
        ∀ i : ℤ, Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj X) := by
  rw [essImage_boundedDerivedInclusion]
  exact and_congr_right fun _ ↦ (homologyIn_iff X).trans
    (forall_congr' fun _ ↦ ModuleCat.isFG_iff _)

/-- The canonical triangle equivalence onto the full subcategory of cohomologically bounded
objects with finitely generated cohomology. -/
noncomputable abbrev toBoundedFiniteCohomology :
    Bounded (FGModuleCat.{v} A) ⥤
      (TStructure.t.bounded ⊓ homologyIn (ModuleCat.isFG.{v} A)).FullSubcategory :=
  ObjectProperty.lift _ (boundedDerivedInclusion.{u, v, w, w'} A) fun X ↦
    (essImage_boundedDerivedInclusion.{u, v, w, w'} A) ▸
      (boundedDerivedInclusion.{u, v, w, w'} A).obj_mem_essImage X

/-- Restricting the derived inclusion to its essential image gives an equivalence. -/
instance : (toBoundedFiniteCohomology.{u, v, w, w'} A).IsEquivalence := by
  apply (ObjectProperty.isEquivalence_lift_iff _ _ _).2
  rw [ObjectProperty.isoClosure_eq_self, essImage_boundedDerivedInclusion]

-- Mathlib supplies the triangulated structure on the lift once the target is triangulated.
example : (toBoundedFiniteCohomology.{u, v, w, w'} A).IsTriangulated := by
  infer_instance

end TauCeti.FGModuleCat
