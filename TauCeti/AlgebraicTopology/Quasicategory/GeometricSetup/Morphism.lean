/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup

/-!
# Morphisms of geometric setups

Only pullbacks along admissible edges are required to be preserved. Thus every setup
admits the identity functor as a morphism to any larger setup on the same simplicial set.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

variable {C D B : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)} {G : Set (B _⦋1⦌)}

/-- A morphism of geometric setups carries admissible edges to admissible edges and
preserves pullbacks along admissible edges. -/
structure IsGeometricSetupHom (E : Set (C _⦋1⦌)) (F : Set (D _⦋1⦌)) (f : C ⟶ D) : Prop where
  /-- Admissibility is preserved. -/
  mapsTo : Set.MapsTo (f.app (op ⦋1⦌)) E F
  /-- Pullbacks of admissible edges are preserved. -/
  isPullbackSquare {s : Δ[1] ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (he : (square.edgeFst s 1).edge ∈ E) : IsPullbackSquare (s ≫ f)

lemma IsGeometricSetupHom.id (E : Set (C _⦋1⦌)) : IsGeometricSetupHom E E (𝟙 C) where
  mapsTo _ h := h
  isPullbackSquare hs _ := by simpa

lemma IsGeometricSetupHom.comp {f : C ⟶ D} {g : D ⟶ B}
    (hf : IsGeometricSetupHom E F f) (hg : IsGeometricSetupHom F G g) :
    IsGeometricSetupHom E G (f ≫ g) where
  mapsTo := hg.mapsTo.comp hf.mapsTo
  isPullbackSquare hs he := by
    rw [← Category.assoc]
    apply hg.isPullbackSquare (hf.isPullbackSquare hs he)
    rw [square.edgeFst_edge] at he ⊢
    exact hf.mapsTo he

/-- The inclusion of a smaller class of admissible edges into a larger one. -/
lemma IsGeometricSetupHom.of_subset {E' : Set (C _⦋1⦌)} (h : E ⊆ E') :
    IsGeometricSetupHom E E' (𝟙 C) where
  mapsTo _ hs := h hs
  isPullbackSquare hs _ := by simpa

/-- A functor between full setups is a morphism exactly when it preserves pullbacks. -/
lemma isGeometricSetupHom_univ_iff (f : C ⟶ D) :
    IsGeometricSetupHom Set.univ Set.univ f ↔
      ∀ s : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare s → IsPullbackSquare (s ≫ f) :=
  ⟨fun h _ hs ↦ h.isPullbackSquare hs (Set.mem_univ _),
    fun h ↦ ⟨fun _ _ ↦ Set.mem_univ _, fun hs _ ↦ h _ hs⟩⟩

end SSet
