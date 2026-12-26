/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LeftMappingSpace
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.LeftComparison
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
import TauCeti.CategoryTheory.Enriched.Basic

/-!
# Strict terminal objects of simplicial categories

An enriched terminal object yields a terminal vertex in the simplicial nerve. Its
left mapping spaces are already terminal simplicial sets. The argument for this
stronger statement does not require the local Kan condition.
-/

public section

open CategoryTheory SimplicialCategory EnrichedCategory Simplicial Limits SSet

universe v u

namespace SSet

/-- Terminality can also be tested with the left mapping spaces. -/
theorem isTerminalVertex_iff_forall_isWeaklyContractible_leftMappingSpace
    {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    X.IsTerminalVertex x ↔
      ∀ y : X _⦋0⦌, IsWeaklyContractible (X.leftMappingSpace y x : SSet.{u}) := by
  rw [isTerminalVertex_iff_forall_isWeaklyContractible_rightMappingSpace]
  exact forall_congr' fun y ↦
    (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
      (rightMappingSpace.toMappingSpace y x)).trans
    (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
      (leftMappingSpace.toMappingSpace y x)).symm

end SSet

namespace CategoryTheory.SimplicialThickening

variable {J : Type v} [LinearOrder J] {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Two simplices agreeing on objects agree whenever the mapping simplicial sets
between strictly ordered vertices are terminal. -/
theorem ext_of_isTerminal {F G : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}
    (h : ∀ i, F.obj i = G.obj i)
    (ht : ∀ i j, i.as < j.as → IsTerminal (sHom (G.obj i) (G.obj j))) : F = G := by
  refine EnrichedFunctor.ext SSet h fun i j ↦ ?_
  rcases lt_trichotomy i.as j.as with hij | hij | hij
  · exact (ht i j hij).hom_ext _ _
  · obtain rfl : i = j := by cases i; cases j; exact congrArg _ hij
    rw [← cancel_epi (eId SSet i), ← Category.assoc, F.map_id, G.map_id,
      eId_comp_eqToHom (h i)]
  · ext n x
    obtain ⟨⟨n⟩⟩ := n
    exact False.elim (hij.not_ge (Path.le (x.obj 0)))

end CategoryTheory.SimplicialThickening

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T : C}
  (ht : ∀ X, IsTerminal (sHom X T))

private lemma obj_eq {x : (SimplicialNerve C) _⦋0⦌} {n : ℕ} (s : (SimplicialNerve C) _⦋n⦌)
    (i : Fin (n + 1))
    (hs : (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s = x) :
    s.obj ⟨⟨i⟩⟩ = vertexEquiv C x := by
  rw [← hs, vertexEquiv_apply, map_apply_obj]
  rfl

include ht

theorem subsingleton_leftMappingSpace (x : (SimplicialNerve C) _⦋0⦌) (n : ℕ) :
    Subsingleton (((SimplicialNerve C).leftMappingSpace x ((vertexEquiv C).symm T) :
      SSet) _⦋n⦌) := by
  constructor
  intro s t
  apply Subtype.ext
  let G : (SimplicialNerve C) _⦋n + 1⦌ := t.val
  have hG (j : Fin (n + 1)) : G.obj ⟨⟨j.succ⟩⟩ = T :=
    (obj_eq G j.succ (leftMappingSpace.map_const_succ t j)).trans (Equiv.apply_symm_apply _ _)
  refine SimplicialThickening.ext_of_isTerminal
    (F := (s.val : (SimplicialNerve C) _⦋n + 1⦌)) (G := G) ?_ ?_
  · rintro ⟨⟨i⟩⟩
    cases i using Fin.cases with
    | zero =>
      exact (obj_eq _ 0 (leftMappingSpace.map_const_zero s)).trans
        (obj_eq _ 0 (leftMappingSpace.map_const_zero t)).symm
    | succ j =>
      exact (obj_eq _ _ (leftMappingSpace.map_const_succ s j)).trans
        (obj_eq _ _ (leftMappingSpace.map_const_succ t j)).symm
  · rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ (hij : i < j)
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      exact (hG j).symm ▸ (ht (G.obj ⟨⟨i⟩⟩))

/-- The left mapping spaces into a strict terminal object of a simplicial category
are terminal simplicial sets. -/
noncomputable def isTerminalLeftMappingSpace (ht : ∀ X, IsTerminal (sHom X T))
    (x : (SimplicialNerve C) _⦋0⦌) :
    IsTerminal ((SimplicialNerve C).leftMappingSpace x ((vertexEquiv C).symm T) : SSet) := by
  rw [← (vertexEquiv C).symm_apply_apply x]
  let X := vertexEquiv C x
  let f : X ⟶ T := (eHomEquiv SSet).symm ((ht X).from _)
  let y := leftMappingSpace.obj₀Equiv.symm (edgeMk f)
  letI : ∀ K : SSet.{max u v}, Unique (K ⟶
      ((SimplicialNerve C).leftMappingSpace ((vertexEquiv C).symm X)
        ((vertexEquiv C).symm T) : SSet)) := fun K ↦
    ⟨⟨SSet.const y⟩, fun g ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      obtain ⟨⟨n⟩⟩ := n
      exact (subsingleton_leftMappingSpace ht ((vertexEquiv C).symm X) n).elim _ _⟩
  exact IsTerminal.ofUnique _

/-- A strict terminal object of a locally Kan simplicial category is terminal in
its simplicial nerve. -/
theorem isTerminalVertex_of_isTerminal_sHom [∀ a b : C, KanComplex (sHom a b)] :
    (SimplicialNerve C).IsTerminalVertex ((vertexEquiv C).symm T) := by
  rw [isTerminalVertex_iff_forall_isWeaklyContractible_leftMappingSpace]
  intro x
  exact IsWeaklyContractible.of_iso
    (stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminalLeftMappingSpace ht x))

end CategoryTheory.SimplicialNerve
