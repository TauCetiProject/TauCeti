/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.RelativeMatching
public import TauCeti.AlgebraicTopology.SimplicialSet.SimplexFamily.Relative
import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder.Diagram

/-!
# Gluing diagrams with a fixed restriction

Suppose that over each simplex of `K` one is given a weakly contractible
space of choices and a diagram in `Fun(B, Q)` varying over those choices.
If restriction to `A` agrees with a fixed diagram `a`, the gluing on `K` can
be chosen to restrict exactly to `a`. After any base change with a section,
the comparison with that section is a path in the core constant over `a`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

universe u

namespace SSet.diagramCore

variable {K Q U : SSet.{u}} [Q.Quasicategory] [U.Quasicategory] {N : K.Elements ⥤ SSet.{u}}

/-- Glue over a map having relative matching lifts. A single choice of the glued
diagram works for every change of base and every section over that base. -/
public theorem exists_gluing_over (q : Q ⟶ U)
    (hq : SimplicialObject.HasRelativeMatchingLifts (mapTarget q))
    (hN : ∀ x, IsWeaklyContractible (N.obj x))
    (Φ : N ⟶ Functor.Elements.π K ⋙ diagramCore Q) (a : K ⟶ U)
    (ha : ∀ x, Φ.app x ≫ (mapTarget q).app x.obj =
      stdSimplex.isTerminalObj₀.from _ ≫ ((sectionsEquiv K U).symm a).app x) :
    ∃ b : K ⟶ Q, b ≫ q = a ∧ ∀ ⦃L : SSet.{u}⦄ (f : L ⟶ K)
      (s : (Functor.const L.Elements).obj Δ[0] ⟶ f.mapElements ⋙ N),
      ∃ H : Δ[1] ⟶ ((ihom L).obj Q).core,
        stdSimplex.δ 1 ≫ H =
          vertex (sectionsEquiv L Q (s ≫ Functor.whiskerLeft f.mapElements Φ)) ∧
        stdSimplex.δ 0 ≫ H = vertex (f ≫ b) ∧
        H ≫ core.map ((ihom L).map q) = stdSimplex.isTerminalObj₀.from _ ≫ vertex (f ≫ a) := by
  let p : N ⟶ (Functor.const K.Elements).obj Δ[0] :=
    { app _ := stdSimplex.isTerminalObj₀.from _
      naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hp (x : K.Elements) : IsWeakHomotopyEquivalence (p.app x) :=
    (isWeaklyContractible_iff_isWeakHomotopyEquivalence _).mp (hN x)
  let w := (sectionsEquiv K U).symm a
  obtain ⟨t, H, ht, h₀, h₁, he⟩ := exists_descent_path_simplexFamily_over hq p hp Φ w
    (NatTrans.ext (funext ha))
  refine ⟨sectionsEquiv K Q t, ?_, fun L f s ↦ ?_⟩
  · rw [← sectionsEquiv_mapTarget, ht, Equiv.apply_symm_apply]
  let G : (Functor.const L.Elements).obj Δ[1] ⟶ Functor.Elements.π L ⋙ diagramCore Q :=
    sectionTensor f.mapElements s ≫ Functor.whiskerLeft f.mapElements H
  refine ⟨sectionsCoreEquiv L Q Δ[1] G, ?_, ?_, ?_⟩
  · rw [← sectionsCoreEquiv_vertex]
    apply sectionsCoreEquiv_comp
    intro x
    dsimp only [G, NatTrans.comp_app, Functor.whiskerLeft_app]
    rw [δ_one_sectionTensor_assoc, h₀]
  · rw [← sectionsEquiv_naturality, ← sectionsCoreEquiv_vertex]
    apply sectionsCoreEquiv_comp
    intro x
    have e : s.app x ≫ p.app (f.mapElements.obj x) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    dsimp only [G, NatTrans.comp_app, Functor.whiskerLeft_app]
    rw [δ_zero_sectionTensor_assoc, h₁, ← Category.assoc, e, Category.id_comp]
  · have ew : sectionsEquiv K U w = a := Equiv.apply_symm_apply _ _
    rw [← sectionsCoreEquiv_mapTarget, ← ew, ← sectionsEquiv_naturality,
      ← sectionsCoreEquiv_vertex]
    symm
    apply sectionsCoreEquiv_comp
    intro x
    change _ = ((sectionTensor f.mapElements s).app x ≫ H.app (f.mapElements.obj x)) ≫
      (mapTarget q).app (f.mapElements.obj x).obj
    rw [Category.assoc, he, ← Category.assoc, ← Category.assoc]
    exact (stdSimplex.isTerminalObj₀.hom_ext _ _) =≫ w.app (f.mapElements.obj x)

/-- Liu–Zheng Proposition 2.14. Gluing diagrams of shape `B` relative to a subcomplex
`A` preserves the prescribed restriction strictly. The path for any section after
base change lies in the fiber over the same prescribed diagram. -/
public theorem exists_gluing_pre {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    (hN : ∀ x, IsWeaklyContractible (N.obj x))
    (Φ : N ⟶ Functor.Elements.π K ⋙ diagramCore ((ihom B).obj Q)) (a : K ⟶ (ihom A).obj Q)
    (ha : ∀ x, Φ.app x ≫ (mapTarget ((pre j).app Q)).app x.obj =
      stdSimplex.isTerminalObj₀.from _ ≫ ((sectionsEquiv K ((ihom A).obj Q)).symm a).app x) :
    ∃ b : K ⟶ (ihom B).obj Q, b ≫ (pre j).app Q = a ∧ ∀ ⦃L : SSet.{u}⦄ (f : L ⟶ K)
      (s : (Functor.const L.Elements).obj Δ[0] ⟶ f.mapElements ⋙ N),
      ∃ H : Δ[1] ⟶ ((ihom L).obj ((ihom B).obj Q)).core,
        stdSimplex.δ 1 ≫ H = vertex (sectionsEquiv L ((ihom B).obj Q)
          (s ≫ Functor.whiskerLeft f.mapElements Φ)) ∧
        stdSimplex.δ 0 ≫ H = vertex (f ≫ b) ∧
        H ≫ core.map ((ihom L).map ((pre j).app Q)) =
          stdSimplex.isTerminalObj₀.from _ ≫ vertex (f ≫ a) :=
  exists_gluing_over _ (hasRelativeMatchingLifts_pre j) hN Φ a ha

end SSet.diagramCore
