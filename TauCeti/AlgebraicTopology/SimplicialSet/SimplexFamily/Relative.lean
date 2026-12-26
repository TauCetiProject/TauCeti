/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.SimplexFamily.Extension
import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder.Diagram
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Coproduct

/-!
# Descent over a prescribed family

An objectwise weak homotopy equivalence induces descent of compatible families
up to a path over any fixed base, provided the target map admits matching lifts.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {K : SSet.{u}} {N M : K.Elements ⥤ SSet.{u}}
    {A B : SimplicialObject SSet.{u}} {q : A ⟶ B}

/-- The correspondence is natural in the target simplicial space. -/
public lemma simplexFamilyHomEquiv_postcomp (q : A ⟶ B) (g : simplexFamily N ⟶ A) :
    simplexFamilyHomEquiv N B (g ≫ q) =
      simplexFamilyHomEquiv N A g ≫ Functor.whiskerLeft (Functor.Elements.π K) q := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  exact (Category.assoc _ _ _).symm

/-- Extend over a fixed base when the map of families is monic. -/
public theorem exists_extension_simplexFamily_over
    (hq : SimplicialObject.HasRelativeMatchingLifts q) (i : N ⟶ M)
    [Mono i] (hi : ∀ x, IsWeakHomotopyEquivalence (i.app x))
    (g : N ⟶ Functor.Elements.π K ⋙ A) (w : M ⟶ Functor.Elements.π K ⋙ B)
    (e : g ≫ Functor.whiskerLeft (Functor.Elements.π K) q = i ≫ w) :
    ∃ t : M ⟶ Functor.Elements.π K ⋙ A, i ≫ t = g ∧
      t ≫ Functor.whiskerLeft (Functor.Elements.π K) q = w := by
  have h (n : SimplexCategoryᵒᵖ) : IsWeakHomotopyEquivalence ((simplexFamilyMap i).app n) :=
    isWeakHomotopyEquivalence_sigma_map (fun x : K.obj n ↦ i.app (K.elementsMk n x))
      (fun _ ↦ hi _)
  obtain ⟨t, ht, ht'⟩ := hq.exists_extension (simplexFamilyMap i) h
    ((simplexFamilyHomEquiv N A).symm g) ((simplexFamilyHomEquiv M B).symm w) (by
      apply (simplexFamilyHomEquiv N B).injective
      rw [simplexFamilyHomEquiv_naturality, simplexFamilyHomEquiv_postcomp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, e])
  refine ⟨simplexFamilyHomEquiv M A t, ?_, ?_⟩
  · rw [← simplexFamilyHomEquiv_naturality, ht, Equiv.apply_symm_apply]
  · rw [← simplexFamilyHomEquiv_postcomp, ht', Equiv.apply_symm_apply]

open mappingCylinder

/-- Descend over a fixed base. The path between the original family and the restriction
of its descent is constant upon projection to the base. -/
public theorem exists_descent_path_simplexFamily_over
    (hq : SimplicialObject.HasRelativeMatchingLifts q) (p : N ⟶ M)
    (hp : ∀ x, IsWeakHomotopyEquivalence (p.app x))
    (g : N ⟶ Functor.Elements.π K ⋙ A) (w : M ⟶ Functor.Elements.π K ⋙ B)
    (e : g ≫ Functor.whiskerLeft (Functor.Elements.π K) q = p ≫ w) :
    ∃ (t : M ⟶ Functor.Elements.π K ⋙ A) (H : N ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ A),
      t ≫ Functor.whiskerLeft (Functor.Elements.π K) q = w ∧
      (∀ x, ι₀ ≫ H.app x = g.app x) ∧ (∀ x, ι₁ ≫ H.app x = p.app x ≫ t.app x) ∧
      ∀ x, H.app x ≫ q.app x.obj = fst _ Δ[1] ≫ p.app x ≫ w.app x := by
  have h (x : K.Elements) : IsWeakHomotopyEquivalence ((diagramSource p).app x) := by
    have := hp x
    infer_instance
  obtain ⟨r, hr, hr'⟩ := exists_extension_simplexFamily_over hq (diagramSource p) h g
    (diagramRetraction p ≫ w) (by rw [e, diagramSource_retraction_assoc])
  refine ⟨diagramTarget p ≫ r, diagramPath p ≫ r, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [Category.assoc, hr', diagramTarget_retraction_assoc]
  · rw [NatTrans.comp_app, ι₀_diagramPath_assoc, ← hr]
    rfl
  · rw [NatTrans.comp_app, ι₁_diagramPath_assoc]
    rfl
  · have eq : r.app x ≫ q.app x.obj = (diagramRetraction p).app x ≫ w.app x :=
      NatTrans.congr_app hr' x
    rw [NatTrans.comp_app, Category.assoc, eq, diagramPath_retraction_assoc]

end SSet
