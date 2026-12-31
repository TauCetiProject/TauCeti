/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Weight
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
import TauCeti.AlgebraicTopology.SimplicialObject.Pointed

/-!
# The simplices of the parts of the reduced cyclic bar construction

Let `P` be a monoid with zero. The part of trace weight `l` of the reduced cyclic bar construction
`B^cy(P)` (`TauCeti.reducedCyclicBar.traceWeightPart`) consists of the basepoint and the tuples of
nonzero elements of trace weight `l`. This file gives it in the operator presentation and describes
the faces, the degeneracies, the cyclic operator and the nondegenerate simplices on tuples.

The simplices and the basepoints of the operator presentation are those of the functor
`traceWeightPart` on the cyclic category, up to unfolding. The relation `IsTuple` is stated with
this, and the existence lemmas for `IsTuple` are proved from the results on `traceWeightPart` in the
same way. For the operators, the lemmas pass from the functor to its operator presentation by the
formulas `ConnesCyclicObject.toCyclicObject_obj_t_asHom`,
`ConnesCyclicObject.toCyclicObject_obj_toSimplicial_δ` and
`ConnesCyclicObject.toCyclicObject_obj_toSimplicial_σ` for the operators.

## Main definitions

* `TauCeti.reducedCyclicBar.traceWeightPartCyclic w t ht l`: the part of trace weight `l`, as a
  simplicial pointed set with cyclic operators.
* `TauCeti.reducedCyclicBar.IsTuple z x`: the simplex `z` is given by the tuple `x`.

## Main results

* `TauCeti.reducedCyclicBar.exists_isTuple_of_ne_point`,
  `TauCeti.reducedCyclicBar.IsTuple.eq_iff`: the simplices other than the basepoint are the tuples
  of nonzero elements of trace weight `l`.
* `TauCeti.reducedCyclicBar.IsTuple.t`, `TauCeti.reducedCyclicBar.IsTuple.δ`,
  `TauCeti.reducedCyclicBar.IsTuple.σ`: the operators on tuples.
* `TauCeti.reducedCyclicBar.IsTuple.mem_nonDegenerate_iff`: a simplex other than the basepoint is
  nondegenerate exactly when the entries after the first one are different from `1`.
-/

public section

noncomputable section

open CategoryTheory Opposite Simplicial

universe u v w

namespace TauCeti

namespace reducedCyclicBar

variable {P : Type u} {W : Type v} {T : Type w} [MonoidWithZero P] [AddMonoid W]

/-- The part of trace weight `l` of the reduced cyclic bar construction, in the operator
presentation. -/
abbrev traceWeightPartCyclic (w : PointedMonoidWeight P W) (t : W → T)
    (ht : ∀ a b, t (a + b) = t (b + a)) (l : T) : CyclicObject Pointed.{u} :=
  (ConnesCyclicObject.toCyclicObject _).obj (traceWeightPart w t ht l)

variable {w : PointedMonoidWeight P W} {tr : W → T} {htr : ∀ a b, tr (a + b) = tr (b + a)} {l : T}
  {n : ℕ}

/-- The simplex `z` of the part of trace weight `l` is given by the tuple `x`: its image in the
reduced cyclic bar construction is the class of `x`. The simplex is the basepoint exactly when an
entry of `x` is zero (`TauCeti.reducedCyclicBar.IsTuple.eq_point_iff`), and otherwise it determines
`x` (`TauCeti.reducedCyclicBar.IsTuple.eq_iff`). -/
def IsTuple (z : (traceWeightPartCyclic w tr htr l).toSimplicial _⦋n⦌) (x : Fin (n + 1) → P) :
    Prop :=
  ((traceWeightPartι w tr htr l).app (op (.mk n))).toFun z = mk (a := .mk n) x

/-- The defining formula of `IsTuple`. -/
lemma isTuple_iff {z : (traceWeightPartCyclic w tr htr l).toSimplicial _⦋n⦌}
    {x : Fin (n + 1) → P} :
    IsTuple z x ↔ ((traceWeightPartι w tr htr l).app (op (.mk n))).toFun z = mk (a := .mk n) x :=
  .rfl

/-! ### Existence -/

/-- Every simplex is given by a tuple. -/
lemma exists_isTuple (z : (traceWeightPartCyclic w tr htr l).toSimplicial _⦋n⦌) :
    ∃ x, IsTuple z x :=
  let ⟨x, hx⟩ := mk_surjective (((traceWeightPartι w tr htr l).app (op (.mk n))).toFun z)
  ⟨x, hx.symm⟩

variable (htr) in
/-- Every tuple of trace weight `l` gives a simplex of the part of trace weight `l`. -/
lemma exists_isTuple_of_sum_eq {x : Fin (n + 1) → P}
    (hx : tr (List.ofFn fun i ↦ w (x i)).sum = l) :
    ∃ z : (traceWeightPartCyclic w tr htr l).toSimplicial _⦋n⦌, IsTuple z x :=
  (mk_mem_range_traceWeightPartι_iff w tr htr l).2 (.inr hx)

/-- Every simplex other than the basepoint is given by a tuple of nonzero elements of trace weight
`l`. -/
lemma exists_isTuple_of_ne_point {z : (traceWeightPartCyclic w tr htr l).toSimplicial _⦋n⦌}
    (hz : z ≠ ((traceWeightPartCyclic w tr htr l).toSimplicial _⦋n⦌).point) :
    ∃ x : Fin (n + 1) → P,
      (∀ i, x i ≠ 0) ∧ tr (List.ofFn fun i ↦ w (x i)).sum = l ∧ IsTuple z x :=
  exists_traceWeightPartι_app_eq_mk_of_ne_point hz

namespace IsTuple

variable {z z' : (traceWeightPartCyclic w tr htr l).toSimplicial _⦋n⦌} {x x' : Fin (n + 1) → P}

/-! ### Uniqueness -/

/-- A simplex given by a tuple is the basepoint exactly when an entry of the tuple is zero. -/
lemma eq_point_iff (hz : IsTuple z x) :
    z = ((traceWeightPartCyclic w tr htr l).toSimplicial _⦋n⦌).point ↔ ∃ i, x i = 0 := by
  have hι : Function.Injective ((traceWeightPartι w tr htr l).app (op (.mk n))).toFun :=
    Pointed.wedgeSummandι_app_injective _ _ _ _
  exact hι.eq_iff.symm.trans
    ((Eq.congr hz ((traceWeightPartι w tr htr l).app (op (.mk n))).map_point).trans mk_eq_point_iff)

/-- Simplices given by tuples, one of which has nonzero entries, are equal exactly when the tuples
are. -/
lemma eq_iff (hz : IsTuple z x) (hz' : IsTuple z' x') (hx : ∀ i, x i ≠ 0) :
    z = z' ↔ x = x' := by
  have hι : Function.Injective ((traceWeightPartι w tr htr l).app (op (.mk n))).toFun :=
    Pointed.wedgeSummandι_app_injective _ _ _ _
  refine hι.eq_iff.symm.trans ?_
  refine (Eq.congr hz hz').trans (mk_eq_mk_iff.trans (or_iff_left ?_))
  exact fun h ↦ not_exists.2 hx h.1

/-! ### The operators -/

/-- A morphism of the cyclic category acts on the simplices of the part as on their images in the
reduced cyclic bar construction. -/
private lemma map {m : ℕ} (hz : IsTuple z x) (f : CyclicCategory.mk m ⟶ CyclicCategory.mk n)
    {y : Fin (m + 1) → P}
    (hy : ((reducedCyclicBar P).map f.op).toFun (mk (a := .mk n) x) = mk (a := .mk m) y) :
    ((traceWeightPartι w tr htr l).app (op (.mk m))).toFun
      (((traceWeightPart w tr htr l).map f.op).toFun z) = mk (a := .mk m) y :=
  (congrFun (congrArg Pointed.Hom.toFun ((traceWeightPartι w tr htr l).naturality f.op)) z).trans
    ((congrArg _ hz).trans hy)

/-- The cyclic operator rotates the tuple. -/
lemma t (hz : IsTuple z x) :
    IsTuple (((traceWeightPartCyclic w tr htr l).t n).asHom.toFun z)
      (x ∘ (finRotate (n + 1)).symm) := by
  rw [ConnesCyclicObject.toCyclicObject_obj_t_asHom]
  exact hz.map _ (map_τ_mk x)

/-- The iterates of the cyclic operator rotate the tuple. -/
lemma iterate_t (hz : IsTuple z x) (j : ℕ) :
    IsTuple (((traceWeightPartCyclic w tr htr l).t n).asHom.toFun^[j] z)
      (x ∘ ⇑((finRotate (n + 1)).symm ^ j)) := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    exact ih.t

/-- The faces multiply two cyclically consecutive entries of the tuple. -/
lemma δ {z : (traceWeightPartCyclic w tr htr l).toSimplicial _⦋n + 1⦌} {x : Fin (n + 2) → P}
    (hz : IsTuple z x) (i : Fin (n + 2)) :
    IsTuple (((traceWeightPartCyclic w tr htr l).toSimplicial.δ i).toFun z)
      (hochschildFace i x) := by
  rw [ConnesCyclicObject.toCyclicObject_obj_toSimplicial_δ]
  exact hz.map _ (map_δ_mk i x)

/-- The degeneracies insert the entry `1` in the tuple. -/
lemma σ (hz : IsTuple z x) (i : Fin (n + 1)) :
    IsTuple (((traceWeightPartCyclic w tr htr l).toSimplicial.σ i).toFun z)
      (i.succ.insertNth 1 x) := by
  rw [ConnesCyclicObject.toCyclicObject_obj_toSimplicial_σ]
  exact hz.map _ (map_σ_mk i x)

/-- A simplex given by a tuple whose entry `i + 1` is `1` is a value of the degeneracy `σᵢ`. -/
lemma exists_σ_eq {z : (traceWeightPartCyclic w tr htr l).toSimplicial _⦋n + 1⦌}
    {x : Fin (n + 2) → P} (hz : IsTuple z x) {i : Fin (n + 1)} (hi : x i.succ = 1) :
    ∃ y, ((traceWeightPartCyclic w tr htr l).toSimplicial.σ i).toFun y = z := by
  rw [ConnesCyclicObject.toCyclicObject_obj_toSimplicial_σ]
  exact exists_traceWeightPart_map_σ_eq hz hi

/-- A simplex given by a tuple of nonzero elements is nondegenerate exactly when the entries after
the first one are different from `1`. -/
lemma mem_nonDegenerate_iff (hz : IsTuple z x) (hx : ∀ i, x i ≠ 0) :
    z ∈ SSet.nonDegenerate ((traceWeightPartCyclic w tr htr l).toSimplicial ⋙ forget Pointed) n ↔
      ∀ i : Fin n, x i.succ ≠ 1 := by
  cases n with
  | zero => simp [SSet.nonDegenerate_zero]
  | succ n =>
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ,
      Set.mem_iUnion, not_exists]
    refine forall_congr' fun i ↦ not_congr ⟨?_, fun hi ↦ ?_⟩
    · rintro ⟨y, hy⟩
      rw [SimplicialObject.comp_forget_σ_apply] at hy
      obtain ⟨x', hx'⟩ := exists_isTuple y
      rw [(hz.eq_iff (hx'.σ i) hx).1 hy.symm, Fin.insertNth_apply_same]
    · obtain ⟨y, hy⟩ := hz.exists_σ_eq hi
      exact ⟨y, (SimplicialObject.comp_forget_σ_apply _ i y).trans hy⟩

end IsTuple

end reducedCyclicBar

end TauCeti
