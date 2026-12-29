/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.EnrichedRestriction
public import TauCeti.Algebra.Category.GradedModuleCat.Monoidal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A graded local full subcategory

The arrow from the first to the second vertex is concentrated in degree one.
Restricting the enriched category by removing the isolated vertex keeps the entire
degree-one Hom object and its identity map.
-/

public section

namespace TauCeti.EnrichedRestriction

open CategoryTheory MonoidalCategory

/-- Vertices of a graded category with one directed arrow and one isolated vertex. -/
inductive GradedVertex
  | source
  | target
  | isolated
  deriving DecidableEq

private abbrev V := GradedModuleCat (trivialGrading ℤ ℤ)

private noncomputable abbrev degreeOne : V :=
  (GradedModuleCat.regular (𝒜 := trivialGrading ℤ ℤ)).shiftObj 1

private noncomputable abbrev zeroModule : V :=
  GradedModuleCat.ofInternalGrading (InternalGrading.ofDecomposition (trivialGrading ℤ PUnit))

@[reducible]
private noncomputable def gradedHom : GradedVertex → GradedVertex → V
  | .source, .source | .target, .target | .isolated, .isolated => 𝟙_ V
  | .source, .target => degreeOne
  | _, _ => zeroModule

private noncomputable def gradedId (x : GradedVertex) : 𝟙_ V ⟶ gradedHom x x := by
  cases x <;> exact 𝟙 _

private noncomputable def gradedComp (x y z : GradedVertex) :
    gradedHom x y ⊗ gradedHom y z ⟶ gradedHom x z := by
  if h : x = y then
    subst y
    cases x <;> exact (λ_ _).hom
  else if h : y = z then
    subst z
    cases y <;> exact (ρ_ _).hom
  else
    exact 0

private noncomputable instance gradedEnrichment : EnrichedCategory V GradedVertex where
  Hom := gradedHom
  id := gradedId
  comp := gradedComp
  id_comp x y := by
    cases x <;> cases y <;>
      simp [gradedId, gradedComp, gradedHom]
  comp_id x y := by
    cases x <;> cases y <;>
      simp [gradedId, gradedComp, gradedHom, unitors_equal]
  assoc x y z w := by
    cases x <;> cases y <;> cases z <;> cases w
    all_goals
      first
      | solve | simp [gradedComp, gradedHom, MonoidalPreadditive.whiskerLeft_zero,
          MonoidalPreadditive.zero_whiskerRight]
      | simp only [gradedComp, gradedHom, dite_true, dite_false, reduceCtorEq, whiskerRight_id,
          Category.assoc, id_whiskerLeft]
        monoidal

private abbrev Ambient := ForgetEnrichment V GradedVertex

private def retained : ObjectProperty Ambient := fun x ↦ ForgetEnrichment.to V x ≠ .isolated

private noncomputable def source : retained.FullSubcategory :=
  ⟨ForgetEnrichment.of V GradedVertex.source, by
    change GradedVertex.source ≠ .isolated
    decide⟩

private noncomputable def target : retained.FullSubcategory :=
  ⟨ForgetEnrichment.of V GradedVertex.target, by
    change GradedVertex.target ≠ .isolated
    decide⟩

private theorem degreeOne_point_eq_zero (f : 𝟙_ V ⟶ degreeOne) : f = 0 := by
  apply GradedModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  apply GradedModuleCat.hom_apply_eq_of_piece_eq_bot (p := 0)
  · ext m
    rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.regular_grading_piece,
      trivialGrading_eq_bot ℤ ℤ (by decide : (0 : ℤ) - 1 ≠ 0)]
  · rw [GradedModuleCat.tensorUnit_grading, InternalGrading.ofDecomposition_piece,
      trivialGrading_zero]
    exact Submodule.mem_top

example : (source ⟶[V] target) = degreeOne := rfl

example (f : 𝟙_ V ⟶ (source ⟶[V] target)) : f = 0 :=
  degreeOne_point_eq_zero f

example : ∃ n : (source ⟶[V] target),
    n ∈ (source ⟶[V] target).grading.piece 1 ∧ n ≠ 0 := by
  change ∃ n : degreeOne, n ∈ degreeOne.grading.piece 1 ∧ n ≠ 0
  refine ⟨(1 : ℤ), ?_, Int.one_ne_zero⟩
  rw [GradedModuleCat.mem_shiftObj_piece_iff, sub_self, GradedModuleCat.regular_grading_piece,
    trivialGrading_zero]
  exact Submodule.mem_top

example : 𝟙 (source ⟶[V] target) ≠ (0 : (source ⟶[V] target) ⟶ _) := by
  intro h
  have h1 := congrArg (fun m : degreeOne ⟶ degreeOne ↦ m.hom (1 : ℤ)) h
  exact Int.one_ne_zero h1

end TauCeti.EnrichedRestriction
