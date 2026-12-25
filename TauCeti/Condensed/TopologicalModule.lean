/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Module
public import Mathlib.Condensed.TopComparison
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The condensed module of a topological module

A topological module `E` over a ring `R` defines a condensed `R`-module `condensedModOfTop R E`
whose sections on a compact Hausdorff space `S` are the continuous maps `S → E`, with pointwise
operations, and whose restriction maps are precomposition. Its underlying condensed set is Mathlib's
`TopCat.toCondensedSet`, which supplies the sheaf condition. This is how topological groups such as
the real line enter condensed mathematics. The analogue for light condensed modules is
`TauCeti.lightCondModOfTop`.

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture I, Example 1.5.
-/

public section

universe u

open CategoryTheory Opposite

namespace TauCeti

variable (R : Type (u + 1)) [Ring R] (E : Type (u + 1)) [AddCommGroup E] [Module R E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul R E]

/-- The presheaf of continuous maps into a topological module, with pointwise operations. -/
private def compHausContinuousMapPresheaf : CompHaus.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} R where
  obj S := ModuleCat.of R C(S.unop, E)
  map f := ModuleCat.ofHom
    { toFun := fun φ ↦ φ.comp f.unop.hom.hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The condensed module of a topological module `E`: its sections on a compact Hausdorff space
`S` are the continuous maps `S → E`. -/
noncomputable def condensedModOfTop : CondensedMod.{u} R where
  obj := compHausContinuousMapPresheaf R E
  property := by
    apply Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp (s := forget (ModuleCat R))
    -- After forgetting the module structure this is the condensed set of `E`.
    exact (TopCat.of E).toCondensedSet.property

/-- Sections of `condensedModOfTop R E`, presented as continuous maps. -/
noncomputable def condensedModOfTopSectionsEquiv (S : CompHaus.{u}) :
    (condensedModOfTop R E).obj.obj (op S) ≃ₗ[R] C(S, E) :=
  LinearEquiv.refl R _

variable {R E}

/-- Restricting a section of `condensedModOfTop R E` is precomposition. -/
@[simp]
theorem condensedModOfTopSectionsEquiv_map_apply {S T : CompHaus.{u}} (f : S ⟶ T)
    (φ : (condensedModOfTop R E).obj.obj (op T)) (x : S) :
    condensedModOfTopSectionsEquiv R E S ((condensedModOfTop R E).obj.map f.op φ) x =
      condensedModOfTopSectionsEquiv R E T φ (f x) :=
  (rfl)

end TauCeti
