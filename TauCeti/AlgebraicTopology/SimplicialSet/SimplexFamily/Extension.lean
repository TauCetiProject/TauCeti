/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.MatchingExtension
public import TauCeti.AlgebraicTopology.SimplicialSet.SimplexFamily
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Types.Monomorphisms
import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder.Diagram
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Coproduct

/-!
# Extending compatible families over the category of simplices

A simplicial space admitting matching lifts gives a presheaf on the category of
simplices that admits extensions along objectwise monic weak homotopy equivalences.
The mapping cylinder reduces arbitrary objectwise weak homotopy equivalences to
this case, at the expense of replacing strict equality with a path.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

open CategoryTheory Limits MonoidalCategory Simplicial

universe u

namespace SSet

variable {K : SSet.{u}} {N M : K.Elements ⥤ SSet.{u}} {A : SimplicialObject SSet.{u}}

public instance (i : N ⟶ M) [Mono i] : Mono (simplexFamilyMap i) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((simplexFamilyMap i).app n) := by
    change Mono (Limits.Sigma.map (fun x : K.obj n ↦ i.app (K.elementsMk n x)))
    infer_instance
  exact NatTrans.mono_of_mono_app _

/-- Maps into a simplicial space with matching lifts can be extended across
objectwise monic weak homotopy equivalences of families over the simplices. -/
public theorem exists_extension_simplexFamily (ha : A.HasMatchingLifts) (i : N ⟶ M)
    [Mono i] (hi : ∀ x, IsWeakHomotopyEquivalence (i.app x))
    (g : N ⟶ Functor.Elements.π K ⋙ A) :
    ∃ t : M ⟶ Functor.Elements.π K ⋙ A, i ≫ t = g := by
  have h (n : SimplexCategoryᵒᵖ) : IsWeakHomotopyEquivalence ((simplexFamilyMap i).app n) :=
    isWeakHomotopyEquivalence_sigma_map (fun x : K.obj n ↦ i.app (K.elementsMk n x))
      (fun _ ↦ hi _)
  obtain ⟨t, ht⟩ := ha.exists_extension (simplexFamilyMap i) h
    ((simplexFamilyHomEquiv N A).symm g)
  refine ⟨simplexFamilyHomEquiv M A t, ?_⟩
  rw [← simplexFamilyHomEquiv_naturality, ht, Equiv.apply_symm_apply]

open mappingCylinder

/-- Descend a map along an objectwise weak equivalence up to a single path
natural in the entire category of simplices. -/
public theorem exists_descent_path_simplexFamily (ha : A.HasMatchingLifts) (p : N ⟶ M)
    (hp : ∀ x, IsWeakHomotopyEquivalence (p.app x)) (g : N ⟶ Functor.Elements.π K ⋙ A) :
    ∃ (t : M ⟶ Functor.Elements.π K ⋙ A) (H : N ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ A),
      (∀ x, ι₀ ≫ H.app x = g.app x) ∧ ∀ x, ι₁ ≫ H.app x = p.app x ≫ t.app x := by
  have h (x : K.Elements) : IsWeakHomotopyEquivalence ((diagramSource p).app x) := by
    have := hp x
    infer_instance
  obtain ⟨r, hr⟩ := exists_extension_simplexFamily ha (diagramSource p) h g
  refine ⟨diagramTarget p ≫ r, diagramPath p ≫ r, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [NatTrans.comp_app, ι₀_diagramPath_assoc, ← hr]
    rfl
  · rw [NatTrans.comp_app, ι₁_diagramPath_assoc]
    rfl

/-- For an objectwise weak homotopy equivalence of families, descend up to paths.
The same choice works for every section after every change of base. -/
public theorem exists_descent_simplexFamily (ha : A.HasMatchingLifts) (p : N ⟶ M)
    (hp : ∀ x, IsWeakHomotopyEquivalence (p.app x)) (g : N ⟶ Functor.Elements.π K ⋙ A) :
    ∃ t : M ⟶ Functor.Elements.π K ⋙ A, ∀ ⦃L : SSet.{u}⦄ (f : L ⟶ K)
      (s : (Functor.const L.Elements).obj Δ[0] ⟶ f.mapElements ⋙ N),
      ∃ H : (Functor.const L.Elements).obj Δ[1] ⟶ Functor.Elements.π L ⋙ A,
        (∀ x, stdSimplex.δ 1 ≫ H.app x = s.app x ≫ g.app (f.mapElements.obj x)) ∧
        ∀ x, stdSimplex.δ 0 ≫ H.app x =
          s.app x ≫ p.app (f.mapElements.obj x) ≫ t.app (f.mapElements.obj x) := by
  obtain ⟨t, H, h₀, h₁⟩ := exists_descent_path_simplexFamily ha p hp g
  refine ⟨t, fun L f s ↦
    ⟨sectionTensor f.mapElements s ≫ Functor.whiskerLeft f.mapElements H, ?_, ?_⟩⟩
  · intro x
    rw [NatTrans.comp_app, δ_one_sectionTensor_assoc, Functor.whiskerLeft_app, h₀]
  · intro x
    rw [NatTrans.comp_app, δ_zero_sectionTensor_assoc, Functor.whiskerLeft_app, h₁]

end SSet
