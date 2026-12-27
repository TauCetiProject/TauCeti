/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Postcomp
public import TauCeti.AlgebraicTopology.SimplicialSet.SimplexFamily.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder.Diagram

/-!
# Detecting equivalences of diagrams over a weakly contractible family

A path between two diagrams can be detected after restriction to a family of
weakly contractible spaces, even if the family has no global section. This
allows gluing to be used after refinement and postcomposition.
-/

open CategoryTheory MonoidalCategory Simplicial MonoidalClosed

universe u

namespace SSet.diagramCore

variable {K Q : SSet.{u}} [Q.Quasicategory] {N : K.Elements ⥤ SSet.{u}}

/-- A path between the restrictions of two sections to an objectwise weakly
contractible family gives an isomorphism between the corresponding diagrams. -/
public theorem nonempty_iso_sectionsEquiv_of_restriction
    (hN : ∀ x, IsWeaklyContractible (N.obj x))
    {s t : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q}
    (H : N ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (h₀ : ∀ x, ι₀ ≫ H.app x = stdSimplex.isTerminalObj₀.from _ ≫ s.app x)
    (h₁ : ∀ x, ι₁ ≫ H.app x = stdSimplex.isTerminalObj₀.from _ ≫ t.app x) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv K Q).symm (sectionsEquiv K Q s)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv K Q).symm (sectionsEquiv K Q t))) := by
  let p : N ⟶ (Functor.const K.Elements).obj Δ[0] :=
    { app _ := stdSimplex.isTerminalObj₀.from _
      naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hp (x : K.Elements) : IsWeakHomotopyEquivalence (p.app x) :=
    (isWeaklyContractible_iff_isWeakHomotopyEquivalence _).mp (hN x)
  obtain ⟨G, e₀, e₁⟩ :=
    exists_path_of_restriction_simplexFamily (hasMatchingLifts Q) p hp s t H h₀ h₁
  let F := 𝟭 K.Elements
  let a : (Functor.const K.Elements).obj Δ[0] ⟶ F ⋙ (Functor.const K.Elements).obj Δ[0] := 𝟙 _
  refine nonempty_iso_sectionsEquiv (sectionTensor F a ≫ G) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [NatTrans.comp_app, δ_one_sectionTensor_assoc]
    exact (Category.id_comp _).trans (e₀ x)
  · rw [NatTrans.comp_app, δ_zero_sectionTensor_assoc]
    exact (Category.id_comp _).trans (e₁ x)

/-- Glue a family of diagrams over weakly contractible choices, together with the path
from the family to its glued diagram on the whole space of choices. -/
public theorem exists_gluing_path (hN : ∀ x, IsWeaklyContractible (N.obj x))
    (Φ : N ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    ∃ (t : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q)
      (H : N ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ diagramCore Q),
      (∀ x, ι₀ ≫ H.app x = Φ.app x) ∧
        ∀ x, ι₁ ≫ H.app x = stdSimplex.isTerminalObj₀.from _ ≫ t.app x := by
  let p : N ⟶ (Functor.const K.Elements).obj Δ[0] :=
    { app _ := stdSimplex.isTerminalObj₀.from _
      naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hp (x : K.Elements) : IsWeakHomotopyEquivalence (p.app x) :=
    (isWeaklyContractible_iff_isWeakHomotopyEquivalence _).mp (hN x)
  exact exists_descent_path_simplexFamily (hasMatchingLifts Q) p hp Φ

omit [Q.Quasicategory] in
/-- A path from a family of choices on `N` to a section `t` identifies the restrictions
and postcompositions of the diagram of `t` with every diagram that realizes the choices on
a weakly contractible refinement. -/
public theorem nonempty_iso_comp_sectionsEquiv_of_refinement
    {t : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q}
    (H : N ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (h₁ : ∀ x, ι₁ ≫ H.app x = stdSimplex.isTerminalObj₀.from _ ≫ t.app x)
    {L U : SSet.{u}} [U.Quasicategory] (f : L ⟶ K) (q : Q ⟶ U)
    {M : L.Elements ⥤ SSet.{u}} (hM : ∀ x, IsWeaklyContractible (M.obj x))
    (r : M ⟶ f.mapElements ⋙ N)
    (s : (Functor.const L.Elements).obj Δ[0] ⟶ Functor.Elements.π L ⋙ diagramCore U)
    (hs : ∀ x, r.app x ≫ ι₀ ≫ H.app (f.mapElements.obj x) ≫ (mapTarget q).app x.obj =
      stdSimplex.isTerminalObj₀.from _ ≫ s.app x) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv L U).symm (f ≫ sectionsEquiv K Q t ≫ q)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv L U).symm (sectionsEquiv L U s))) := by
  let G : M ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π L ⋙ diagramCore U :=
    Functor.whiskerRight r (tensorRight Δ[1]) ≫ Functor.whiskerLeft f.mapElements H ≫
      Functor.whiskerLeft (Functor.Elements.π L) (mapTarget q)
  rw [← Category.assoc, ← sectionsEquiv_naturality, ← sectionsEquiv_mapTarget]
  refine ⟨(nonempty_iso_sectionsEquiv_of_restriction hM (s := s)
    (t := Functor.whiskerLeft f.mapElements t ≫
      Functor.whiskerLeft (Functor.Elements.π L) (mapTarget q)) G ?_ ?_).some.symm⟩
  · intro x
    change ι₀ ≫ r.app x ▷ Δ[1] ≫ H.app (f.mapElements.obj x) ≫ (mapTarget q).app x.obj = _
    rw [ι₀_comp_assoc]
    exact hs x
  · intro x
    change ι₁ ≫ r.app x ▷ Δ[1] ≫ H.app (f.mapElements.obj x) ≫ (mapTarget q).app x.obj = _
    have e : r.app x ≫ stdSimplex.isTerminalObj₀.from (N.obj (f.mapElements.obj x)) =
        stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ι₁_comp_assoc, reassoc_of% h₁, reassoc_of% e]
    rfl

/-- A single glued diagram works after any restriction of the source and
postcomposition of the target. To identify it with a given diagram, it suffices
that the latter realizes the choices on a weakly contractible refinement. -/
public theorem exists_gluing_of_refinement (hN : ∀ x, IsWeaklyContractible (N.obj x))
    (Φ : N ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    ∃ u : K ⟶ Q, ∀ ⦃L U : SSet.{u}⦄ [U.Quasicategory] (f : L ⟶ K) (q : Q ⟶ U)
      ⦃M : L.Elements ⥤ SSet.{u}⦄ (_hM : ∀ x, IsWeaklyContractible (M.obj x))
      (r : M ⟶ f.mapElements ⋙ N)
      (s : (Functor.const L.Elements).obj Δ[0] ⟶ Functor.Elements.π L ⋙ diagramCore U),
      (∀ x, r.app x ≫ Φ.app (f.mapElements.obj x) ≫ (mapTarget q).app x.obj =
        stdSimplex.isTerminalObj₀.from _ ≫ s.app x) →
      Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv L U).symm (f ≫ u ≫ q)) ≅
        HomotopyCategory.mk ((ihomObj₀Equiv L U).symm (sectionsEquiv L U s))) := by
  obtain ⟨t, H, h₀, h₁⟩ := exists_gluing_path hN Φ
  exact ⟨sectionsEquiv K Q t, fun L U _ f q M hM r s hs ↦
    nonempty_iso_comp_sectionsEquiv_of_refinement H h₁ f q hM r s
      fun x ↦ (by rw [reassoc_of% h₀, hs])⟩

/-- Two diagrams joined by paths to the same family over weakly contractible choices
are equivalent. The paths form a map on `N ⊗ Δ[1]` agreeing on the initial end, which is
a weak homotopy equivalence, so they are themselves joined by a path. -/
public theorem nonempty_iso_sectionsEquiv_of_paths
    (hN : ∀ x, IsWeaklyContractible (N.obj x))
    {s t : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q}
    (H H' : N ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ diagramCore Q)
    (h : ∀ x, ι₀ ≫ H.app x = ι₀ ≫ H'.app x)
    (h₀ : ∀ x, ι₁ ≫ H.app x = stdSimplex.isTerminalObj₀.from _ ≫ s.app x)
    (h₁ : ∀ x, ι₁ ≫ H'.app x = stdSimplex.isTerminalObj₀.from _ ≫ t.app x) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv K Q).symm (sectionsEquiv K Q s)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv K Q).symm (sectionsEquiv K Q t))) := by
  let i : N ⟶ N ⋙ tensorRight Δ[1] :=
    { app _ := ι₀
      naturality _ _ f := (ι₀_comp (N.map f)).symm }
  let e : N ⟶ N ⋙ tensorRight Δ[1] :=
    { app _ := ι₁
      naturality _ _ f := (ι₁_comp (N.map f)).symm }
  let c : N ⋙ tensorRight Δ[1] ⟶ N :=
    { app x := CartesianMonoidalCategory.fst (N.obj x) Δ[1]
      naturality _ _ f := CartesianMonoidalCategory.whiskerRight_fst (N.map f) Δ[1] }
  have hi (x : K.Elements) : IsWeakHomotopyEquivalence (i.app x) :=
    (leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyneExtensions_ι₀ (N.obj x))).isWeakHomotopyEquivalence
  obtain ⟨G, e₀, e₁⟩ := exists_path_of_restriction_simplexFamily (hasMatchingLifts Q) i hi H H'
    (c ≫ i ≫ H) (fun x ↦ ι₀_fst_assoc _ _) (fun x ↦ (ι₁_fst_assoc _ _).trans (h x))
  refine nonempty_iso_sectionsEquiv_of_restriction hN
    (Functor.whiskerRight e (tensorRight Δ[1]) ≫ G) (fun x ↦ ?_) (fun x ↦ ?_)
  · exact (ι₀_comp_assoc (e.app x) (G.app x)).trans ((congrArg (ι₁ ≫ ·) (e₀ x)).trans (h₀ x))
  · exact (ι₁_comp_assoc (e.app x) (G.app x)).trans ((congrArg (ι₁ ≫ ·) (e₁ x)).trans (h₁ x))

end SSet.diagramCore
