/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Evaluation of holomorphic bundle sections

Evaluation at a point `p` gives a morphism from the sheaf of holomorphic sections of a
holomorphic vector bundle `V` to the skyscraper sheaf with fibre `V p`. This morphism is an
epimorphism: a constant section in a local holomorphic frame realizes every fibre value.
Its kernel on each open set consists of the sections vanishing at `p` when that open contains
`p`. For a point-twisted line bundle, this evaluation extracts the newly permitted coefficient.

The construction follows the stalk evaluation for the holomorphic structure sheaf in
`TauCeti.Geometry.Manifold.Complex.StructureSheaf.Evaluation`, with values in the original
bundle fibre. The local interpretation is that of Forster, *Lectures on Riemann Surfaces*, §16.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicSectionSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

/-- Evaluation of a germ of a holomorphic bundle section at its base point, in the original
bundle fibre. -/
def stalkEval (p : X) :
    TopCat.Presheaf.stalk (holomorphicSectionSheaf I F V).obj p ⟶ ModuleCat.of ℂ (V p) :=
  colimit.desc _
    { pt := ModuleCat.of ℂ (V p)
      ι :=
        { app := fun U ↦ ModuleCat.ofHom (sectionEval I F V U.unop.val p U.unop.property)
          naturality := by
            intro U W h
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro s
            -- Read the cocone equation in the original fibres, through the module wrappers.
            change sectionEval I F V _ p _
              ((holomorphicSectionSheaf I F V).obj.map
                ((OpenNhds.inclusion (X := TopCat.of X) p).map h.unop).op s) =
              sectionEval I F V _ p _ s
            erw [sectionEval_apply, sectionEval_apply, map_apply] } }

/-- Taking a germ and evaluating gives the value of the original section. -/
@[reassoc (attr := simp)]
theorem germ_stalkEval (p : X) (U : Opens X) (hp : p ∈ U) :
    TopCat.Presheaf.germ (holomorphicSectionSheaf I F V).obj U p hp ≫ stalkEval I F V p =
      ModuleCat.ofHom (sectionEval I F V U p hp) :=
  colimit.ι_desc _ _

variable (p : X) [∀ U : Opens (TopCat.of X), Decidable (p ∈ U)]

/-- Evaluation as a morphism to the skyscraper sheaf with fibre `V p` at `p`. -/
def evaluationToSkyscraper : holomorphicSectionSheaf I F V ⟶
    skyscraperSheaf (X := TopCat.of X) p (ModuleCat.of ℂ (V p)) :=
  ⟨StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf
    (X := TopCat.of X) p (stalkEval I F V p)⟩

/-- On an open containing `p`, skyscraper evaluation is ordinary evaluation in the fibre. -/
theorem evaluationToSkyscraper_app_of_mem (U : Opens X) (hp : p ∈ U) :
    (evaluationToSkyscraper I F V p).hom.app (op U) =
      ModuleCat.ofHom (sectionEval I F V U p hp) ≫
        eqToHom (by simp only [skyscraperSheaf_obj_obj, ite_eq_left hp]) := by
  simp only [evaluationToSkyscraper,
    StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app,
    ← Category.assoc, germ_stalkEval]
  exact dite_eq_left hp

/-- On global sections, skyscraper evaluation followed by the identification of the global
sections of the skyscraper with the fibre is evaluation at `p`. -/
theorem evaluationToSkyscraper_app_top_comp_skyscraperSheafGlobalSectionsIso_hom :
    (evaluationToSkyscraper I F V p).hom.app (op ⊤) ≫
        (Topology.skyscraperSheafGlobalSectionsIso (X := TopCat.of X) p _).hom =
      ModuleCat.ofHom (sectionEval I F V ⊤ p (Opens.mem_top p)) := by
  rw [evaluationToSkyscraper_app_of_mem _ _ _ _ _ (Opens.mem_top p)]
  simp [Topology.skyscraperSheafGlobalSectionsIso_hom]

/-- The kernel of skyscraper evaluation consists exactly of the sections vanishing at `p`
when their domain contains `p`. -/
@[simp]
theorem evaluationToSkyscraper_app_eq_zero_iff (U : Opens X)
    (s : (holomorphicSectionSheaf I F V).obj.obj (op U)) :
    (evaluationToSkyscraper I F V p).hom.app (op U) s = 0 ↔
      ∀ hp : p ∈ U, s ⟨p, hp⟩ = 0 := by
  by_cases hp : p ∈ U
  · rw [evaluationToSkyscraper_app_of_mem I F V p U hp, ConcreteCategory.comp_apply,
      LinearMap.map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1]
    -- The sheaf section carrier is opaque; identify the underlying evaluation linear map.
    change sectionEval I F V U p hp s = 0 ↔ ∀ h : p ∈ U, s ⟨p, h⟩ = 0
    rw [sectionEval_apply]
    exact ⟨fun h _ ↦ h, fun h ↦ h hp⟩
  · have := Topology.subsingleton_skyscraperSheaf_obj_of_notMem (X := TopCat.of X) p
      (ModuleCat.of ℂ (V p)) hp
    exact iff_of_true (Subsingleton.elim _ _) (fun h ↦ (hp h).elim)

/-- Evaluation onto the fibre skyscraper is an epimorphism for a holomorphic vector bundle.
Surjectivity is local; the bundle need not have any nonzero global holomorphic sections. -/
instance evaluationToSkyscraper_epi [ContMDiffVectorBundle ω F V I] :
    Epi (evaluationToSkyscraper I F V p) := by
  have : Sheaf.IsLocallySurjective (evaluationToSkyscraper I F V p) := ⟨by
    intro U s x hx
    let τ := trivializationAt F V x
    let W : Opens X := U ⊓ ⟨τ.baseSet, τ.open_baseSet⟩
    have hxW : x ∈ W := ⟨hx, mem_baseSet_trivializationAt F V x⟩
    let r := (skyscraperSheaf (X := TopCat.of X) p (ModuleCat.of ℂ (V p))).obj.map
      (homOfLE (show W ≤ U from inf_le_left)).op s
    refine ⟨W, homOfLE inf_le_left, ?_, hxW⟩
    by_cases hp : p ∈ W
    · -- Unpack membership in the image sieve into the local lifting equation.
      change ∃ t, (evaluationToSkyscraper I F V p).hom.app (op W) t = r
      simp only [evaluationToSkyscraper_app_of_mem I F V p W hp, ConcreteCategory.comp_apply,
        ModuleCat.hom_ofHom]
      -- Name the identification of the skyscraper fibre, then compose the two surjections.
      generalize_proofs _ hV
      exact ((ConcreteCategory.bijective_of_isIso (eqToHom hV)).2.comp
        (τ.sectionEval_surjective (I := I) (U := W) (fun _ hy ↦ hy.2) p hp)) r
    · have := Topology.subsingleton_skyscraperSheaf_obj_of_notMem (X := TopCat.of X) p
        (ModuleCat.of ℂ (V p)) hp
      exact ⟨0, Subsingleton.elim _ _⟩⟩
  exact (Sheaf.isLocallySurjective_iff_epi' _ _).1 this

end TauCeti.holomorphicSectionSheaf
