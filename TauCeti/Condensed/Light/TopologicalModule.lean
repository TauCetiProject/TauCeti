/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Light.Module
public import Mathlib.Condensed.Light.TopComparison
public import TauCeti.Condensed.TopComparison
public import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# The light condensed module of a topological module

A topological module `E` over a ring `R` defines a light condensed `R`-module whose sections on a
light profinite set `S` are the continuous maps `S → E`, with pointwise operations, and whose
restriction maps are precomposition. Its underlying light condensed set is Mathlib's
`TopCat.toLightCondSet`, which supplies the sheaf condition. This is how topological groups such as
the real line enter the theory of light solid modules. The construction is the case of light
profinite sets of `TauCeti.moduleSheafCompHausLike`.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite

namespace TauCeti

variable (R : Type u) [Ring R] (E : Type u) [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul R E]

/-- The light condensed module of a topological module `E`: its sections on a light profinite set
`S` are the continuous maps `S → E`. -/
noncomputable def lightCondModOfTop : LightCondMod.{u} R :=
  moduleSheafCompHausLike.{u, u} _ R E fun _ _ _ ↦
    (LightProfinite.effectiveEpi_iff_surjective _).mp

/-- Sections of `lightCondModOfTop R E`, presented as continuous maps. -/
noncomputable def lightCondModOfTopSectionsEquiv (S : LightProfinite.{u}) :
    (lightCondModOfTop R E).obj.obj (op S) ≃ₗ[R] C(S, E) :=
  moduleSheafCompHausLikeSectionsEquiv.{u, u} _ R E _ S

variable {R E}

/-- Restricting a section of `lightCondModOfTop R E` is precomposition. -/
@[simp]
lemma lightCondModOfTopSectionsEquiv_map_apply {S T : LightProfinite.{u}} (f : S ⟶ T)
    (φ : (lightCondModOfTop R E).obj.obj (op T)) (x : S) :
    lightCondModOfTopSectionsEquiv R E S ((lightCondModOfTop R E).obj.map f.op φ) x =
      lightCondModOfTopSectionsEquiv R E T φ (f x) :=
  moduleSheafCompHausLikeSectionsEquiv_map_apply.{u, u} _ R E _ f φ x

/-- Sections of `lightCondModOfTop R E` on a triple product agree if they agree at every point. -/
lemma lightCondModOfTop_sections_ext₃ {A B C : LightProfinite.{u}}
    {x y : (lightCondModOfTop R E).obj.obj (op (A ⊗ (B ⊗ C)))}
    (h : ∀ a b c, lightCondModOfTopSectionsEquiv R E _ x (LightProfinite.prodMk a
      (LightProfinite.prodMk b c)) =
        lightCondModOfTopSectionsEquiv R E _ y (LightProfinite.prodMk a
          (LightProfinite.prodMk b c))) : x = y := by
  apply (lightCondModOfTopSectionsEquiv R E _).injective
  refine ContinuousMap.ext fun p ↦ ?_
  induction p using LightProfinite.prodMk_induction with | h a p
  induction p using LightProfinite.prodMk_induction with | h b c
  exact h a b c

end TauCeti
