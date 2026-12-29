/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.Modified
import TauCeti.Analysis.Normed.Field.GeneratorPerturbation
import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.Basic

/-!
# Comparing topological transcendence degrees

In an algebraically closed ultrametric field, a topologically algebraically independent set can
be perturbed into any dense intermediate field without losing independence or cardinality. Its size
bounds the transcendence degree of every such field from below. Conversely, in a complete
ambient field a minimal finite set of topological generators is independent.

* `TauCeti.topologicalIndependenceDegree_eq_of_lt_top` identifies the independent and
  generating degrees when the latter is finite.
* `TauCeti.topologicalTrdeg_le_of_isInducing_of_lt_top` proves monotonicity for a
  finite-degree source by transporting independent sets.
* `TauCeti.modifiedTopologicalTrdeg_eq_of_lt_top` shows that allowing further complete
  algebraically closed extensions does not lower a finite generating degree.

These comparisons allow the use of finite generating sets in computing geometric
transcendence dimension.

## References

* M. Temkin, *Topological transcendence degree*, Lemma 2.2.2 and Theorems 3.2.1 and 3.2.3.
* P. Scholze, *Étale cohomology of diamonds*, after Question 21.4 and before Definition 21.5.
-/

public section

open IntermediateField Topology

namespace TauCeti

variable {K L : Type*} [Field K] [NormedField L] [Algebra K L] [IsUltrametricDist L]
  [IsAlgClosed L]

/-- Temkin's inequality between the independent and generating degrees. The ambient field
need not be complete. -/
theorem topologicalIndependenceDegree_le_topologicalTrdeg :
    topologicalIndependenceDegree K L ≤ topologicalTrdeg K L := by
  refine topologicalIndependenceDegree_le_iff.mpr fun s hs ↦ le_topologicalTrdeg fun A hd ↦ ?_
  let x : s → L := Subtype.val
  have hx : Function.Injective x := Subtype.val_injective
  have hr := (isTopAlgIndependent_range_iff_forall_algebraicRadius_pos (K := K) hx).mp
    (by simpa only [x, Subtype.range_coe] using hs)
  -- Choose approximations independently at the radius of each generator.
  have hap (i : s) : ∃ a : A,
      ‖A.val a - x i‖ < algebraicRadius (adjoin K (x '' {i}ᶜ)) (algebraMap L L (x i)) := by
    obtain ⟨a, ha, haA⟩ := Metric.dense_iff.mp hd (x i) _ (hr i)
    refine ⟨⟨a, haA⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ha
    simpa using ha
  choose y hy using hap
  have hinj := injective_of_norm_sub_lt_algebraicRadius (y := A.val ∘ y) hy
  have hi := isTopAlgIndependent_range_of_norm_sub_lt (y := A.val ∘ y) hy
  have hyA : AlgebraicIndependent K y :=
    AlgebraicIndependent.of_comp A.val (hi.algebraicIndependent.of_subtype_range hinj)
  rw [← Set.toENat_cardinalMk]
  exact Cardinal.toENat.monotone' hyA.cardinalMk_le_trdeg

variable [CompleteSpace L]

/-- A finite generating set of least possible size is topologically algebraically
independent. Generation means that the elements algebraic over the generated field are dense. -/
theorem isTopAlgIndependent_of_dense_of_encard_le {s : Set L} (hs : s.Finite)
    (hd : Dense {y : L | IsAlgebraic (adjoin K s) y}) (hle : s.encard ≤ topologicalTrdeg K L) :
    IsTopAlgIndependent K s := by
  rw [isTopAlgIndependent_iff]
  intro x hx hcl
  have hlt := (hs.sdiff.encard_lt_encard (Set.sdiff_singleton_ssubset.mpr hx)).trans_le hle
  apply hlt.not_ge
  refine topologicalTrdeg_le_iff_exists_encard_le_forall_eq_top.mpr
    ⟨s \ {x}, le_rfl, fun F hF hc ha ↦ ?_⟩
  have hxF : x ∈ F := by
    apply closure_minimal _ hc.isClosed hcl
    exact fun _ hy ↦ algebraicClosureAdjoin_le_of_isAlgClosed hF
      (mem_algebraicClosureAdjoin_iff.mpr hy)
  apply dense_setOf_isAlgebraic_adjoin_iff.mp hd F _ hc ha
  simpa only [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] using
    Set.insert_subset hxF hF

/-- **Temkin's finite-degree comparison.** If the generating degree is finite, it equals
the topological independence degree. -/
theorem topologicalIndependenceDegree_eq_of_lt_top (h : topologicalTrdeg K L < ⊤) :
    topologicalIndependenceDegree K L = topologicalTrdeg K L := by
  obtain ⟨s, hs, hd⟩ := (topologicalTrdeg_le_iff_exists_encard_le (K := K) (L := L)).mp le_rfl
  have hi := isTopAlgIndependent_of_dense_of_encard_le
    (Set.encard_lt_top_iff.mp (hs.trans_lt h)) hd hs
  exact le_antisymm topologicalIndependenceDegree_le_topologicalTrdeg
    (topologicalTrdeg_le_iff_exists_encard_le.mpr
      ⟨s, hi.encard_le_topologicalIndependenceDegree, hd⟩)

/-- Embedding a complete algebraically closed extension of finite generating degree into
another algebraically closed ultrametric field cannot decrease its generating degree. -/
theorem topologicalTrdeg_le_of_isInducing_of_lt_top {M : Type*} [NormedField M]
    [IsUltrametricDist M] [IsAlgClosed M] [Algebra K M] (f : L →ₐ[K] M) (hf : IsInducing f)
    (h : topologicalTrdeg K L < ⊤) : topologicalTrdeg K L ≤ topologicalTrdeg K M := by
  rw [← topologicalIndependenceDegree_eq_of_lt_top h]
  exact (topologicalIndependenceDegree_le_of_isInducing f hf).trans
    topologicalIndependenceDegree_le_topologicalTrdeg

/-- The modified and ordinary topological transcendence degrees coincide when the
ordinary degree is finite. -/
theorem modifiedTopologicalTrdeg_eq_of_lt_top (h : topologicalTrdeg K L < ⊤) :
    modifiedTopologicalTrdeg K L = topologicalTrdeg K L := by
  refine le_antisymm modifiedTopologicalTrdeg_le_topologicalTrdeg
    (le_modifiedTopologicalTrdeg fun E _ _ _ _ _ _ _ ↦ ?_)
  exact topologicalTrdeg_le_of_isInducing_of_lt_top (IsScalarTower.toAlgHom K L E)
    (algebraMap_isometry L E).isUniformInducing.isInducing h

end TauCeti
