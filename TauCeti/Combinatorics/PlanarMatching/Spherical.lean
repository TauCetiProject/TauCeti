/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.Combinatorics.PlanarMatching.Pivotal
import TauCeti.Combinatorics.PlanarMatching.Closure

/-!
# Spherical structure and quantum dimensions of the Temperley–Lieb diagram category

Combining the trivial pivotal structure on `TauCeti.TLDiagCat` with the diagram-level closure
identity `TauCeti.TLDiagram.leftClosure_eq_rightClosure` shows that `TLDiagCat` is a spherical
pivotal category (`SphericalCategory TLDiagCat`), in which the quantum dimension of every object
`X : TLDiagCat` is the `X.as`-th power of the closed circle
(`TauCeti.TLDiagCat.quantumDim_eq_circle_pow`).

## Main definitions

* `SphericalCategory TauCeti.TLDiagCat`: the spherical structure on `TLDiagCat`.

## Main results

* `TauCeti.TLDiagCat.quantumDim_eq_circle_pow`: `quantumDim X =
  ((End.of TLDiagCat.circle) ^ X.as).asHom`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace TLDiagCat

/-- Isolates the definitional identifications `Xᘁ = X` and `Xᘁᘁ = X` in `leftTrace f` so that
`diagram_coevaluation` and `diagram_evaluation` rewrite the loop without dependent `Hom`
mismatches. -/
private theorem leftTrace_eq_closure {X : TLDiagCat} (f : X ⟶ X) :
    leftTrace f = η_ X X ≫ X ◁ f ≫ ε_ X X := by
  have h : leftTrace f = η_ X X ≫ X ◁ (Iso.refl X).inv ≫ X ◁ f ≫ ε_ X X := by
    rw [leftTrace_eq_pivotalIsoApp, pivotalIsoApp_eq_refl]
    rfl
  rw [h, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Isolates the definitional identifications `Xᘁ = X` and `Xᘁᘁ = X` in `rightTrace f` so that
`diagram_coevaluation` and `diagram_evaluation` rewrite the loop without dependent `Hom`
mismatches. -/
private theorem rightTrace_eq_closure {X : TLDiagCat} (f : X ⟶ X) :
    rightTrace f = η_ X X ≫ f ▷ X ≫ ε_ X X := by
  have h : rightTrace f = η_ X X ≫ f ▷ X ≫ (Iso.refl X).hom ▷ X ≫ ε_ X X := by
    rw [rightTrace_eq_pivotalIsoApp, pivotalIsoApp_eq_refl]
    rfl
  rw [h, Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- `TLDiagCat` is a **spherical category**: the left and right traces of every endomorphism agree,
by `TauCeti.TLDiagram.leftClosure_eq_rightClosure`. -/
instance : SphericalCategory TLDiagCat where
  leftTrace_eq_rightTrace {X} f := by
    rw [leftTrace_eq_closure, rightTrace_eq_closure]
    refine hom_ext ?_
    rw [diagram_comp, diagram_comp, diagram_comp, diagram_comp, diagram_whiskerLeft,
      diagram_whiskerRight, diagram_coevaluation, diagram_evaluation]
    exact TLDiagram.leftClosure_eq_rightClosure f.diagram

/-- The quantum dimension of `X` in `TLDiagCat` is the `X.as`-th power of the closed circle. -/
@[simp]
theorem quantumDim_eq_circle_pow (X : TLDiagCat) :
    quantumDim X = ((End.of circle) ^ X.as).asHom := by
  rw [← trace_id, trace_eq_leftTrace, leftTrace_eq_closure, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  refine hom_ext ?_
  rw [diagram_comp, diagram_coevaluation, diagram_evaluation, TLDiagram.nestedCup_comp_nestedCap,
    diagram_circle_pow]

end TLDiagCat

end TauCeti
