/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Cartesian
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Cone

/-!
# Base change between slices

A diagram of arrows into the target of an arbitrary edge pulls back to a diagram
of arrows into its source, provided the original arrows are admissible. The map
of the underlying diagrams is Cartesian, and projected pullbacks are preserved.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {C A : SSet.{u}} {x y : C _⦋0⦌} {E : Set (C _⦋1⦌)}

/-- The family of arrows associated to a diagram in a slice. -/
noncomputable def slice.family (p : A ⟶ slice (yonedaEquiv.symm y)) :
    Homotopy (p ≫ slice.π _) (const y) :=
  .mk' (p ▷ Δ[1] ≫ (slice.tautological y).h)
    (by rw [ι₀_comp_assoc, (slice.tautological y).h₀])
    (by rw [ι₁_comp_assoc, (slice.tautological y).h₁, comp_const])

lemma slice.family_component (p : A ⟶ slice (yonedaEquiv.symm y)) (a : A _⦋0⦌) :
    ((slice.family p).component a).edge = slice.arrow (p.app _ a) := by
  rw [Homotopy.component_edge, family, Homotopy.mk'_h, lift_whiskerRight_assoc, const_comp,
    ← Homotopy.component_edge, tautological_component]

/-- Base change of a diagram in the slice over the target of an edge. -/
structure SliceBaseChange (p : A ⟶ slice (yonedaEquiv.symm y)) (f : C.Edge x y) where
  /-- A coherent family of pullback squares. -/
  family : BaseChangeFamily (slice.family p) f
  /-- The new diagram in the slice over the source. -/
  map : A ⟶ slice (yonedaEquiv.symm x)
  /-- Forgetting the maps to the source recovers the diagram of pullbacks. -/
  map_π : map ≫ slice.π _ = family.diagram
  /-- The new diagram uses the exact pullback legs. -/
  arrow_eq (a : A _⦋0⦌) : slice.arrow (map.app _ a) = (family.arrows.component a).edge

variable {p : A ⟶ slice (yonedaEquiv.symm y)} {f : C.Edge x y}

namespace SliceBaseChange

variable (B : SliceBaseChange p f)

/-- Each component of the new diagram is the base change of the corresponding
arrow of the old one. -/
theorem pullback (a : A _⦋0⦌) :
    ∃ s : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare s ∧
      (square.edgeFst s 1).edge = slice.arrow (p.app _ a) ∧
      (square.edgeSnd s 1).edge = f.edge ∧
      (square.edgeFst s 0).edge = slice.arrow (B.map.app _ a) :=
  ⟨B.family.atObj a, B.family.cartesian a, (B.family.top_edge a).trans
    (slice.family_component p a), B.family.right_edge a,
    (B.family.bottom_edge a).trans (B.arrow_eq a).symm⟩

lemma arrow_mem (hE : IsGeometricSetup C E)
    (h : ∀ a : A _⦋0⦌, slice.arrow (p.app _ a) ∈ E) (a : A _⦋0⦌) :
    slice.arrow (B.map.app _ a) ∈ E := by
  rw [B.arrow_eq]
  exact B.family.arrows_mem hE (fun b ↦ by rw [slice.family_component]; exact h b) a

variable [Quasicategory C]

lemma map_mem (hE : IsGeometricSetup C E) {e : A _⦋1⦌}
    (h : (p ≫ slice.π _).app _ e ∈ E) : (B.map ≫ slice.π _).app _ e ∈ E := by
  rw [B.map_π]
  exact B.family.diagram_mem hE h

lemma isPullbackSquare_map {s : Δ[1] ⊗ Δ[1] ⟶ A}
    (h : IsPullbackSquare (s ≫ p ≫ slice.π _)) :
    IsPullbackSquare (s ≫ B.map ≫ slice.π _) := by
  rw [B.map_π]
  exact B.family.isPullbackSquare_diagram h

end SliceBaseChange

/-- An arbitrary diagram of admissible arrows into the target admits base change. -/
theorem IsGeometricSetup.exists_sliceBaseChange [Quasicategory C] (hE : IsGeometricSetup C E)
    (p : A ⟶ slice (yonedaEquiv.symm y)) (f : C.Edge x y)
    (h : ∀ a : A _⦋0⦌, slice.arrow (p.app _ a) ∈ E) :
    Nonempty (SliceBaseChange p f) := by
  obtain ⟨B⟩ := hE.exists_baseChangeFamily (slice.family p) f
    (fun a ↦ by rw [slice.family_component]; exact h a)
  obtain ⟨F, hF, h⟩ := slice.exists_lift B.arrows
  exact ⟨B, F, hF, h⟩

/-- In a full setup base change is defined on the entire slice. -/
theorem IsGeometricSetup.exists_baseChange [Quasicategory C] (h : IsGeometricSetup C Set.univ)
    (f : C.Edge x y) : Nonempty (SliceBaseChange (𝟙 (slice (yonedaEquiv.symm y))) f) :=
  h.exists_sliceBaseChange _ f fun _ ↦ Set.mem_univ _

end SSet
