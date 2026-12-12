/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.StraighteningSimplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# The comparison with the standard simplex is a weak homotopy equivalence

Sending a vertex to the initial segment ending there gives a section of the
largest-element comparison in each cosimplicial degree. Enlarging a face to
the initial segment ending at its maximum gives a homotopy after passage to
the quotient. These sections are not asserted to be cosimplicial.
-/

public section

open CategoryTheory Simplicial PartialOrder Opposite SimplexCategory SSet MonoidalCategory

universe u

namespace SimplexCategory.straighteningSimplex

noncomputable section

variable (n : SimplexCategory)

/-- The order map sending each vertex to the nonempty initial segment ending there. -/
def initialSegment : ULift.{u} (Fin (n.len + 1)) →o
    NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) where
  toFun i :=
    { finset := Finset.univ.filter (· ≤ i)
      nonempty := ⟨i, by simp⟩
      comparable a b := le_total _ _ }
  monotone' i j hij := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hij⟩

lemma lastVertexOrderHom_initialSegment (i : ULift.{u} (Fin (n.len + 1))) :
    lastVertexOrderHom n (initialSegment n i) = i := by
  rw [lastVertexOrderHom_apply]
  refine le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ (Finset.mem_filter.mp hj).2)
    (Finset.le_max' _ _ ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩

/-- The initial segment construction is a degreewise section of the comparison. -/
def sectionMap : stdSimplex.{u}.obj n ⟶ straighteningSimplex.obj n :=
  (stdSimplex.isoNerve n.len).hom ≫ nerveMap (initialSegment n).monotone.functor ≫ proj n

@[reassoc]
lemma sectionMap_lastVertex :
    sectionMap.{u} n ≫ lastVertex.app n = 𝟙 _ := by
  induction n using SimplexCategory.rec with | _ n
  ext d s
  induction d using Opposite.rec with | _ d
  induction d using SimplexCategory.rec with | _ d
  apply SSet.stdSimplex.ext
  intro i
  let c := (stdSimplex.isoNerve n).hom.app _ s
  let x := (nerveMap (initialSegment.{u} ⦋n⦌).monotone.functor).app _ c
  change (TauCeti.SimplexCategory.sdLastVertex.app ⦋n⦌).app _ x i = s i
  erw [TauCeti.SimplexCategory.sdLastVertex_app_apply]
  change (lastVertexOrderHom ⦋n⦌ (initialSegment ⦋n⦌ (c.obj i))).down = _
  rw [lastVertexOrderHom_initialSegment]
  exact congrArg ULift.down (stdSimplex.isoNerve_hom_app_apply s i)

/-- Every nonempty face is contained in the initial segment ending at its maximum. -/
def enlargement : 𝟭 _ ⟶ (lastVertexOrderHom.{u} n).monotone.functor ⋙
    (initialSegment n).monotone.functor where
  app s := homOfLE (show s ≤ initialSegment n (lastVertexOrderHom n s) from by
    intro i hi
    rw [lastVertexOrderHom_apply]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' _ _ hi⟩)

private lemma rel_enlargement {d : SimplexCategoryᵒᵖ} (x y : (sd.{u}.obj n).obj d)
    (h : Rel x y) (t : (Δ[1] : SSet.{u}).obj d) :
    Rel (n := n) (d := d) ((enlargement n).nerveHomotopy.h.app d (x, t))
      ((enlargement n).nerveHomotopy.h.app d (y, t)) := by
  induction n using SimplexCategory.rec with | _ n
  induction d using Opposite.rec with | _ d
  induction d using SimplexCategory.rec with | _ d
  have he := h.lastVertex_eq
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun k ↦ ?_⟩
  have hm : lastVertexOrderHom ⦋n⦌ (x.obj k) = lastVertexOrderHom ⦋n⦌ (y.obj k) := by
    apply ULift.down_injective
    erw [← TauCeti.SimplexCategory.sdLastVertex_app_apply x,
      ← TauCeti.SimplexCategory.sdLastVertex_app_apply y, he]
  erw [NatTrans.nerveHomotopy_h_app_obj, NatTrans.nerveHomotopy_h_app_obj]
  by_cases hk : t k = 0
  · simp only [hk, ↓reduceIte]
    exact hi k
  · simp only [hk, ↓reduceIte]
    change i ∈ (initialSegment ⦋n⦌ (lastVertexOrderHom ⦋n⦌ (x.obj k))).finset ∧
      i ∈ (initialSegment ⦋n⦌ (lastVertexOrderHom ⦋n⦌ (y.obj k))).finset ∧ _
    erw [hm]
    have hmem : i ∈ (initialSegment ⦋n⦌ (lastVertexOrderHom ⦋n⦌ (y.obj k))).finset :=
      (leOfHom ((enlargement ⦋n⦌).app (y.obj k))) (hi k).2.1
    refine ⟨hmem, hmem, fun j _ ↦ ?_⟩
    change j ∈ (initialSegment ⦋n⦌ (lastVertexOrderHom ⦋n⦌ (x.obj k))).finset ↔
      j ∈ (initialSegment ⦋n⦌ (lastVertexOrderHom ⦋n⦌ (y.obj k))).finset
    erw [hm]

/-- The homotopy enlarging each face to an initial segment descends to the quotient. -/
def enlarge : straighteningSimplex.{u}.obj n ⊗ Δ[1] ⟶ straighteningSimplex.obj n where
  app d := TypeCat.ofHom fun z ↦
    Quotient.lift (fun x ↦ Quotient.mk (setoid n d)
      ((enlargement n).nerveHomotopy.h.app d (x, z.2)))
      (fun x y h ↦ Quotient.sound (rel_enlargement n x y h z.2)) z.1
  naturality d e f := by
    ext z
    obtain ⟨x, t⟩ := z
    induction x using Quotient.inductionOn with
    | _ s =>
      let a : (sd.{u}.obj n ⊗ Δ[1]).obj d := (s, t)
      have he := ConcreteCategory.congr_hom ((enlargement.{u} n).nerveHomotopy.h.naturality f) a
      exact congrArg (Quotient.mk (setoid n e)) he

@[reassoc]
lemma proj_enlarge :
    proj.{u} n ▷ Δ[1] ≫ enlarge n = (enlargement n).nerveHomotopy.h ≫ proj n := by
  ext d z
  rfl

/-- The largest-element comparison followed by the section is homotopic to the identity
via the inclusions of faces into their initial segments. -/
def sectionHomotopy :
    Homotopy (𝟙 (straighteningSimplex.{u}.obj n)) (lastVertex.app n ≫ sectionMap n) := by
  refine Homotopy.mk' (enlarge n) ?_ ?_
  · erw [← cancel_epi (proj n), ← ι₀_comp_assoc, proj_enlarge,
      ← Category.assoc, Homotopy.h₀, Category.comp_id]
    rfl
  · erw [← cancel_epi (proj n), ← ι₁_comp_assoc, proj_enlarge,
      ← Category.assoc, Homotopy.h₁, ← Category.assoc (proj n)]
    induction n using SimplexCategory.rec with | _ n
    ext d s
    induction d using Opposite.rec with | _ d
    induction d using SimplexCategory.rec with | _ d
    have h : (nerveMap (lastVertexOrderHom ⦋n⦌).monotone.functor).app _ s =
        (stdSimplex.isoNerve n).hom.app _
          ((TauCeti.SimplexCategory.sdLastVertex.app ⦋n⦌).app _ s) := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      erw [stdSimplex.isoNerve_hom_app_apply, TauCeti.SimplexCategory.sdLastVertex_app_apply]
      rfl
    exact congrArg ((nerveMap (initialSegment ⦋n⦌).monotone.functor ≫ proj ⦋n⦌).app _) h

/-- The largest-element comparison from the cosimplicial quotient is a weak homotopy
equivalence in each degree. No fibrancy is required of either simplex. -/
instance isWeakHomotopyEquivalence_lastVertex :
    IsWeakHomotopyEquivalence (lastVertex.{u}.app n) := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  intro Z hZ
  constructor
  · intro f
    refine ⟨sectionMap n ≫ f, ?_⟩
    have H := (sectionHomotopy n).postcomp f
    erw [Category.id_comp, Category.assoc] at H
    exact H.nonempty_symm
  · rintro f g ⟨H⟩
    have H' := H.precomp (sectionMap n)
    erw [sectionMap_lastVertex_assoc, sectionMap_lastVertex_assoc] at H'
    exact ⟨H'⟩

end

end SimplexCategory.straighteningSimplex
