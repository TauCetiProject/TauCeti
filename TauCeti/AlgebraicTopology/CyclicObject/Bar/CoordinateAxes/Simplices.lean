/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.CoordinateAxes.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Simplices
import TauCeti.Data.List.Rotate.Basic

/-!
# The simplices of the word parts of the cyclic bar construction of the coordinate axes

Let `ω` be a cyclic word. The part `B(ω)` of the reduced cyclic bar construction of the pointed
monoid of the coordinate axes (`TauCeti.CoordinateAxesMonoid.wordPart`) consists of the basepoint
and the tuples of nonzero elements with cyclic word `ω`. This file gives `B(ω)` in the operator
presentation and describes its simplices by the words of tuples. The operators on tuples are
described in `TauCeti/AlgebraicTopology/CyclicObject/Bar/Simplices.lean`, by the relation
`TauCeti.reducedCyclicBar.IsTuple z x` that the simplex `z` is given by the tuple `x`. As explained
there, the simplices of `wordPartCyclic ω` are those of `wordPart ω` up to unfolding, and the lemmas
below pass from the second to the first.

## Main definitions

* `TauCeti.CoordinateAxesMonoid.wordPartCyclic ω`: the cyclic pointed set `B(ω)`, as a simplicial
  pointed set with cyclic operators.

## Main results

* `TauCeti.CoordinateAxesMonoid.exists_isTuple_of_coe_tupleWord_eq`,
  `TauCeti.CoordinateAxesMonoid.exists_isTuple_tupleWord_eq_of_ne_point`: the simplices other than
  the basepoint are the tuples of nonzero elements with cyclic word `ω`.
* `TauCeti.CoordinateAxesMonoid.iterate_t_eq_iff_rotate_eq`: the cyclic operator on the tuples of
  coordinates is the rotation of words.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
-/

public section

noncomputable section

open CategoryTheory Opposite Simplicial

universe u

namespace TauCeti

namespace CoordinateAxesMonoid

open reducedCyclicBar

variable {ι : Type u} [DecidableEq ι]

variable (ω : Cycle ι) in
/-- The cyclic pointed set `B(ω)` in the operator presentation. -/
abbrev wordPartCyclic : CyclicObject Pointed.{u} :=
  traceWeightPartCyclic word (fun w : FreeAddMonoid ι ↦ (w.toList : Cycle ι))
    FreeAddMonoid.coe_toList_add_comm ω

variable {ω : Cycle ι} {n : ℕ}

/-- Every tuple with cyclic word `ω` gives a simplex of `B(ω)`. -/
lemma exists_isTuple_of_coe_tupleWord_eq {x : Fin (n + 1) → CoordinateAxesMonoid ι}
    (hx : (tupleWord x : Cycle ι) = ω) :
    ∃ z : (wordPartCyclic ω).toSimplicial _⦋n⦌, IsTuple z x :=
  ((mk_mem_range_wordPartι_iff (a := .mk n)).2 (.inr hx)).imp fun _ ↦ isTuple_iff.2

/-- Every simplex of `B(ω)` other than the basepoint is given by a tuple of nonzero elements with
cyclic word `ω`. -/
lemma exists_isTuple_tupleWord_eq_of_ne_point {z : (wordPartCyclic ω).toSimplicial _⦋n⦌}
    (hz : z ≠ ((wordPartCyclic ω).toSimplicial _⦋n⦌).point) :
    ∃ x : Fin (n + 1) → CoordinateAxesMonoid ι,
      (∀ i, x i ≠ 0) ∧ (tupleWord x : Cycle ι) = ω ∧ IsTuple z x :=
  (exists_wordPartι_app_eq_mk_of_ne_point (a := .mk n) hz).imp fun _ ↦
    And.imp_right (And.imp_right isTuple_iff.2)

/-- If `ω` has length `n + 1` and no cyclic repetitions, then every simplex of `B(ω)` of degree `n`
other than the basepoint is given by a tuple of coordinates. -/
lemma exists_isTuple_X_of_ne_point {z : (wordPartCyclic ω).toSimplicial _⦋n⦌}
    (hω : ω.Chain (· ≠ ·)) (hn : ω.length = n + 1)
    (hz : z ≠ ((wordPartCyclic ω).toSimplicial _⦋n⦌).point) :
    ∃ v : Fin (n + 1) → ι, (List.ofFn v : Cycle ι) = ω ∧ IsTuple z fun i ↦ X (v i) :=
  ((wordPart_ne_point_iff_exists_eq_mk_X hω (a := .mk n) hn.symm).1 hz).imp fun _ ↦
    And.imp_right isTuple_iff.2

/-- Rotating the simplex `(x_{v 0}, …, x_{v n})` by `j` steps gives the simplex of `v'` exactly when
`v` is the rotation of the word `v'` by `j` steps. -/
lemma iterate_t_eq_iff_rotate_eq {z z' : (wordPartCyclic ω).toSimplicial _⦋n⦌}
    {v v' : Fin (n + 1) → ι} (hz : IsTuple z fun i ↦ X (v i)) (hz' : IsTuple z' fun i ↦ X (v' i))
    (j : ℕ) :
    ((wordPartCyclic ω).t n).asHom.toFun^[j] z = z' ↔ (List.ofFn v').rotate j = List.ofFn v := by
  have hσ : (finRotate (n + 1)).symm ^ j = (finRotate (n + 1) ^ j).symm := by
    rw [← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, inv_pow]
  rw [(hz.iterate_t j).eq_iff hz' fun i ↦ X_ne_zero _, ← List.ofFn_comp_finRotate_pow,
    List.ofFn_injective.eq_iff, eq_comm (b := v), hσ, ← Equiv.comp_symm_eq]
  exact ⟨fun h ↦ funext fun i ↦ X_injective (congrFun h i), fun h ↦ congrArg (X ∘ ·) h⟩

end CoordinateAxesMonoid

end TauCeti
