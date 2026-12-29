/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.IsAlgClosed
public import TauCeti.RingTheory.AlgebraicIndependent.Topological
public import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicClosure
public import TauCeti.Topology.Algebra.IntermediateField
import TauCeti.Analysis.Normed.Field.AlgebraicRadius
import TauCeti.FieldTheory.IntermediateField.Algebraic
import TauCeti.Topology.Algebra.Field

/-!
# Topological generators of complete algebraically closed fields

Let `L` be a complete algebraically closed nonarchimedean normed field and `K → L` a field
extension. A set `s ⊆ L` *topologically generates* `L` over `K` if `L` is the smallest complete
algebraically closed subfield of `L` containing the image of `K` and `s`. This holds exactly when
the elements of `L` algebraic over `K(s)` are dense: their closure is a complete subfield, and it
is algebraically closed because it has a dense algebraically closed subfield
(`Subfield.isAlgClosed_topologicalClosure`, which holds in every characteristic).

Consequently the topological transcendence degree of `L` over `K` is at most `m` if and only if
`L` is topologically generated over `K` by a set of at most `m` elements. This is how Scholze
phrases finiteness of the topological transcendence degree after *Étale cohomology of diamonds*,
Definition 21.2, and it is the form used to bound the degree in towers of complete algebraically
closed fields.

Consider a tower `K → L → M` with `L → M` continuous, a set `s ⊆ L` such that the elements of
`L` algebraic over `K(s)` are dense, and a set `t` topologically generating `M` over `L`. Then the
image of `s` together with `t` topologically generates `M` over `K`, because a complete
algebraically closed subfield of `M` containing the image of `s` contains the image of `L`
(`AlgHom.fieldRange_le_of_dense_setOf_isAlgebraic_adjoin`). This gives the subadditivity of
the topological transcendence degree in towers, and the same argument bounds the degree of a
field generated topologically by a compositum. These are Scholze's Lemma 21.3, used to bound
the geometric transcendence dimension of compositions and base changes of maps of diamonds.

## Main results

* `TauCeti.exists_isClosed_isAlgClosed_topologicalTrdeg_le_encard`: every set `s ⊆ L` lies in a
  closed algebraically closed intermediate field of topological transcendence degree at most `#s`,
  the closure of the elements algebraic over `K(s)`.
* `TauCeti.dense_setOf_isAlgebraic_adjoin_iff`: the elements of `L` algebraic over `K(s)` are
  dense if and only if every complete algebraically closed intermediate field containing `s` is
  all of `L`.
* `TauCeti.topologicalTrdeg_le_iff_exists_encard_le_forall_eq_top`: `topologicalTrdeg K L ≤ m`
  if and only if some set of at most `m` elements lies in no proper complete algebraically closed
  intermediate field.
* `Set.Finite.isTopAlgIndependent_of_dense_of_encard_le` shows that a finite topological
  generating set of least size is independent, even without completeness.
* `TauCeti.topologicalTrdeg_le_add`: in a tower `K → L → M`,
  `topologicalTrdeg K M ≤ topologicalTrdeg K L + topologicalTrdeg L M`.
* `TauCeti.topologicalTrdeg_le_of_continuous_of_dense_setOf_isAlgebraic`: for a commutative square
  `K → K' → L'`, `K → L → L'` in which the elements algebraic over the compositum `L(K')` are
  dense in `L'`, `topologicalTrdeg L L' ≤ topologicalTrdeg K K'`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition 21.2 and Lemma 21.3 with its proof.
* B. Conrad, *Math 248A. Completion of algebraic closure*, Theorem 1.1.
-/

public section

open IntermediateField

namespace TauCeti

variable {K L : Type*} [Field K] [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
  [IsAlgClosed L] [Algebra K L]

/-- The completion inside `L` of the relative algebraic closure of `K(s)` contains the generators
and is complete and algebraically closed. -/
theorem _root_.IntermediateField.algebraicClosureAdjoin_topologicalClosure (K : Type*)
    [Field K] [Algebra K L] (s : Set L) :
    let F := (algebraicClosureAdjoin K s).topologicalClosure
    s ⊆ F ∧ IsComplete (F : Set L) ∧ IsAlgClosed F := by
  let A := algebraicClosureAdjoin K s
  refine ⟨(subset_algebraicClosureAdjoin K s).trans A.le_topologicalClosure,
    A.isClosed_topologicalClosure.isComplete, ?_⟩
  -- An intermediate field and its underlying subfield have the same carrier and field structure.
  have : IsAlgClosed A.toSubfield := inferInstanceAs (IsAlgClosed (algebraicClosureAdjoin K s))
  have h : IsAlgClosed A.topologicalClosure.toSubfield := by
    rw [toSubfield_topologicalClosure]
    exact Subfield.isAlgClosed_topologicalClosure _
  exact h

/-- In a complete algebraically closed nonarchimedean field `L`, every set `s` lies in a closed
algebraically closed intermediate field whose topological transcendence degree over `K` is at most
the cardinality of `s`: the closure of the elements of `L` algebraic over `K(s)`. -/
theorem exists_isClosed_isAlgClosed_topologicalTrdeg_le_encard (s : Set L) :
    ∃ F : IntermediateField K L, s ⊆ F ∧ IsClosed (F : Set L) ∧ IsAlgClosed F ∧
      topologicalTrdeg K F ≤ s.encard ∧
      (F : Set L) = closure {y : L | IsAlgebraic (adjoin K s) y} := by
  let A := algebraicClosureAdjoin K s
  obtain ⟨hs, hc, ha⟩ := algebraicClosureAdjoin_topologicalClosure K s
  refine ⟨A.topologicalClosure, hs, hc.isClosed, ha, ?_,
    A.coe_topologicalClosure.trans
      (congrArg closure (Set.ext fun _ ↦ mem_algebraicClosureAdjoin_iff))⟩
  -- `A` is dense in its closure and algebraic over `K(s)`.
  exact (topologicalTrdeg_le_of_denseRange (inclusion A.le_topologicalClosure)
    A.denseRange_inclusion_topologicalClosure).trans
      (Cardinal.toENat.monotone' (trdeg_algebraicClosureAdjoin_le s))

/-- In a complete algebraically closed nonarchimedean field `L`, the elements algebraic over the
field `K(s)` generated by a set `s` are dense if and only if `L` is the only complete
algebraically closed intermediate field containing `s`. -/
theorem dense_setOf_isAlgebraic_adjoin_iff {s : Set L} :
    Dense {y : L | IsAlgebraic (adjoin K s) y} ↔
      ∀ F : IntermediateField K L, s ⊆ F → IsComplete (F : Set L) → IsAlgClosed F → F = ⊤ := by
  refine ⟨fun hd F hsF hFc hFa ↦ ?_, fun h ↦ ?_⟩
  · have hsub : {y : L | IsAlgebraic (adjoin K s) y} ⊆ F :=
      fun _ hy ↦ algebraicClosureAdjoin_le_of_isAlgClosed hsF
        (mem_algebraicClosureAdjoin_iff.mpr hy)
    exact eq_top_iff.mpr fun y _ ↦ closure_minimal hsub hFc.isClosed (hd y)
  · -- The closure of the elements algebraic over `K(s)` is a complete algebraically closed
    -- intermediate field containing `s`, hence all of `L`.
    obtain ⟨F, hsF, hFc, hFa, -, hF⟩ :=
      exists_isClosed_isAlgClosed_topologicalTrdeg_le_encard (K := K) s
    rw [dense_iff_closure_eq, ← hF, h F hsF hFc.isComplete hFa, coe_top]

/-- **Finite topological generators.** In a complete algebraically closed nonarchimedean field `L`,
the topological transcendence degree over `K` is at most `m` if and only if some set `s` of at
most `m` elements of `L` is contained in no proper complete algebraically closed intermediate
field, that is, `L` is the smallest complete algebraically closed subfield containing `K` and
`s`. -/
theorem topologicalTrdeg_le_iff_exists_encard_le_forall_eq_top {m : ℕ∞} :
    topologicalTrdeg K L ≤ m ↔ ∃ s : Set L, s.encard ≤ m ∧
      ∀ F : IntermediateField K L, s ⊆ F → IsComplete (F : Set L) → IsAlgClosed F → F = ⊤ := by
  simp_rw [topologicalTrdeg_le_iff_exists_encard_le, dense_setOf_isAlgebraic_adjoin_iff]

omit [CompleteSpace L] [IsUltrametricDist L] in
/-- A finite generating set of least possible size is topologically algebraically
independent. Generation means that the elements algebraic over the generated field are dense. -/
theorem _root_.Set.Finite.isTopAlgIndependent_of_dense_of_encard_le
    {s : Set L} (hs : s.Finite)
    (hd : Dense {y : L | IsAlgebraic (adjoin K s) y}) (hle : s.encard ≤ topologicalTrdeg K L) :
    IsTopAlgIndependent K s := by
  rw [isTopAlgIndependent_iff]
  intro x hx hcl
  have hlt := (hs.sdiff.encard_lt_encard (Set.sdiff_singleton_ssubset.mpr hx)).trans_le hle
  apply hlt.not_ge
  refine topologicalTrdeg_le_iff_exists_encard_le.mpr ⟨s \ {x}, le_rfl, ?_⟩
  let A := algebraicClosureAdjoin K (s \ {x})
  have hA : (A : Set L) = {y : L | IsAlgebraic (adjoin K (s \ {x})) y} :=
    Set.ext fun _ ↦ mem_algebraicClosureAdjoin_iff
  have hxA : x ∈ (A.topologicalClosure : Set L) := by
    rwa [coe_topologicalClosure, hA]
  have hle : adjoin K s ≤ A.topologicalClosure := by
    apply adjoin_le_iff.mpr
    simpa only [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] using
      Set.insert_subset hxA ((subset_algebraicClosureAdjoin K (s \ {x})).trans
        A.le_topologicalClosure)
  refine Dense.of_closure (hd.mono fun y hy ↦ algebraicRadius_eq_zero_iff.mp ?_)
  have hy' : IsAlgebraic A.topologicalClosure y := hy.tower_top_of_subset hle
  have hrestrict : A = (algebraicClosure (adjoin K (s \ {x})) L).restrictScalars K :=
    SetLike.ext fun _ ↦ mem_algebraicClosureAdjoin_iff.trans mem_algebraicClosure_iff.symm
  calc
    algebraicRadius (adjoin K (s \ {x})) y = algebraicRadius A y := by
      rw [hrestrict]
      exact (algebraicRadius_eq_of_isAlgebraic (K := adjoin K (s \ {x})) (t := y)
        (F := algebraicClosure (adjoin K (s \ {x})) L)).symm
    _ = algebraicRadius A.topologicalClosure y := (A.algebraicRadius_topologicalClosure y).symm
    _ = 0 := algebraicRadius_eq_zero_of_isAlgebraic hy'

section Tower

variable {K L M : Type*} [Field K] [Field L] [TopologicalSpace L] [NormedField M] [CompleteSpace M]
  [IsUltrametricDist M] [IsAlgClosed M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- **Topological transcendence degree in a tower.** For a tower `K → L → M` with `M` complete
algebraically closed nonarchimedean and `L → M` continuous,
`topologicalTrdeg K M ≤ topologicalTrdeg K L + topologicalTrdeg L M`. The field `L` may carry
any topology, and need not be complete or algebraically closed. -/
theorem topologicalTrdeg_le_add (hc : Continuous (algebraMap L M)) :
    topologicalTrdeg K M ≤ topologicalTrdeg K L + topologicalTrdeg L M := by
  obtain ⟨s, hs, hsd⟩ := (topologicalTrdeg_le_iff_exists_encard_le (K := K) (L := L)).mp le_rfl
  obtain ⟨t, ht, htd⟩ := (topologicalTrdeg_le_iff_exists_encard_le (K := L) (L := M)).mp le_rfl
  rw [dense_setOf_isAlgebraic_adjoin_iff] at htd
  refine topologicalTrdeg_le_iff_exists_encard_le_forall_eq_top.mpr
    ⟨algebraMap L M '' s ∪ t, (Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans hs) ht), fun F hF hFc hFa ↦ ?_⟩
  -- `F` contains the image of `L`, which `s` topologically generates over `K` ...
  have hL : ∀ x : L, algebraMap L M x ∈ F := fun x ↦
    (IsScalarTower.toAlgHom K L M).fieldRange_le_of_dense_setOf_isAlgebraic_adjoin hc hsd
      hFc.isClosed (Set.subset_union_left.trans hF) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  -- ... so it is an intermediate field of `M / L` containing `t`, hence all of `M`. That
  -- intermediate field has the carrier and field structure of `F`, so `hFa` applies to it.
  have := htd (F.toSubfield.toIntermediateField hL) (Set.subset_union_right.trans hF) hFc hFa
  exact SetLike.coe_injective <| by
    simpa using congrArg (fun E : IntermediateField L M ↦ (E : Set M)) this

end Tower

section Compositum

variable {K K' L L' : Type*} [Field K] [Field K'] [TopologicalSpace K'] [Field L]
  [NormedField L'] [CompleteSpace L'] [IsUltrametricDist L'] [IsAlgClosed L']
  [Algebra K K'] [Algebra K L] [Algebra K L'] [Algebra K' L'] [Algebra L L']
  [IsScalarTower K K' L'] [IsScalarTower K L L']

/-- **Topological transcendence degree after a dense compositum.** Consider a commutative square
of field extensions `K → K' → L'` and `K → L → L'`, with `L'` complete algebraically closed
nonarchimedean and `K' → L'` continuous. If the elements of `L'` algebraic over the compositum
`L(K')` are dense in `L'`, then `topologicalTrdeg L L' ≤ topologicalTrdeg K K'`. The fields `K'`
and `L` need not be complete or algebraically closed, and `L` carries no topology. -/
theorem topologicalTrdeg_le_of_continuous_of_dense_setOf_isAlgebraic
    (hc : Continuous (algebraMap K' L'))
    (hd : Dense {y : L' | IsAlgebraic (adjoin L (Set.range (algebraMap K' L'))) y}) :
    topologicalTrdeg L L' ≤ topologicalTrdeg K K' := by
  obtain ⟨s, hs, hsd⟩ := (topologicalTrdeg_le_iff_exists_encard_le (K := K) (L := K')).mp le_rfl
  rw [dense_setOf_isAlgebraic_adjoin_iff] at hd
  refine topologicalTrdeg_le_iff_exists_encard_le_forall_eq_top.mpr
    ⟨algebraMap K' L' '' s, (Set.encard_image_le _ _).trans hs,
      fun F hF hFc hFa ↦ hd F ?_ hFc hFa⟩
  -- Over `K`, the field `F` contains the image of `s`, hence the image of `K'`. Restricting
  -- scalars changes neither the carrier nor the field structure of `F`.
  have : IsAlgClosed (F.restrictScalars K) := hFa
  rintro _ ⟨x, rfl⟩
  exact (IsScalarTower.toAlgHom K K' L').fieldRange_le_of_dense_setOf_isAlgebraic_adjoin hc hsd
    (F := F.restrictScalars K) hFc.isClosed hF (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

end Compositum

end TauCeti
