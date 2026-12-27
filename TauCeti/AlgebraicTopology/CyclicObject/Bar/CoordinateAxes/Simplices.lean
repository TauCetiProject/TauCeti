/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.CoordinateAxes.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
import TauCeti.Data.List.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The simplices of the word parts of the cyclic bar construction of the coordinate axes

Let `ω` be a cyclic word. The part `B(ω)` of the reduced cyclic bar construction of the pointed
monoid of the coordinate axes (`TauCeti.CoordinateAxesMonoid.wordPart`) consists of the basepoint
and the tuples of nonzero elements with cyclic word `ω`. This file gives `B(ω)` in the operator
presentation and describes the faces, the degeneracies and the cyclic operator on tuples.

The simplices of `B(ω)` are written with `wordPart ω` in the results on tuples and with
`wordPartCyclic ω` in the results on cyclic objects. The two agree up to unfolding, and the lemmas
on the relation `IsTuple` pass from the first to the second, by the formulas
`ConnesCyclicObject.toCyclicObject_obj_t_asHom`, `wordPartCyclic_δ` and `wordPartCyclic_σ` for the
operators.

## Main definitions

* `TauCeti.CoordinateAxesMonoid.wordPartCyclic ω`: the cyclic pointed set `B(ω)`, as a simplicial
  pointed set with cyclic operators.
* `TauCeti.CoordinateAxesMonoid.IsTuple z x`: the simplex `z` of `B(ω)` is given by the tuple `x`.

## Main results

* `TauCeti.CoordinateAxesMonoid.exists_isTuple_of_ne_point`,
  `TauCeti.CoordinateAxesMonoid.IsTuple.eq_iff`: the simplices other than the basepoint are the
  tuples of nonzero elements with cyclic word `ω`.
* `TauCeti.CoordinateAxesMonoid.IsTuple.t`, `TauCeti.CoordinateAxesMonoid.IsTuple.δ`,
  `TauCeti.CoordinateAxesMonoid.IsTuple.σ`: the operators on tuples.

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
  (ConnesCyclicObject.toCyclicObject _).obj (wordPart ω)

variable {ω : Cycle ι} {n : ℕ}

/-- The faces of `wordPartCyclic ω` are the action of those of the simplex category on
`wordPart ω`. -/
lemma wordPartCyclic_δ (i : Fin (n + 2)) :
    (wordPartCyclic ω).toSimplicial.δ i =
      (wordPart ω).map (CyclicCategory.fromSimplex.map (SimplexCategory.δ i)).op :=
  SimplicialObject.δ_def _ i

/-- The degeneracies of `wordPartCyclic ω` are the action of those of the simplex category on
`wordPart ω`. -/
lemma wordPartCyclic_σ (i : Fin (n + 1)) :
    (wordPartCyclic ω).toSimplicial.σ i =
      (wordPart ω).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op :=
  SimplicialObject.σ_def _ i

/-- The simplex `z` of `B(ω)` is given by the tuple `x`: its image in the reduced cyclic bar
construction is the class of `x`. The simplex is the basepoint exactly when an entry of `x` is zero
(`TauCeti.CoordinateAxesMonoid.IsTuple.eq_point_iff`), and otherwise it determines `x`
(`TauCeti.CoordinateAxesMonoid.IsTuple.eq_iff`). -/
def IsTuple (z : (wordPartCyclic ω).toSimplicial _⦋n⦌)
    (x : Fin (n + 1) → CoordinateAxesMonoid ι) : Prop :=
  ((wordPartι ω).app (op (.mk n))).toFun z = mk (a := .mk n) x

/-- The defining formula of `IsTuple`. -/
lemma isTuple_iff {z : (wordPartCyclic ω).toSimplicial _⦋n⦌}
    {x : Fin (n + 1) → CoordinateAxesMonoid ι} :
    IsTuple z x ↔ ((wordPartι ω).app (op (.mk n))).toFun z = mk (a := .mk n) x :=
  .rfl

/-! ### Existence -/

/-- Every simplex of `B(ω)` is given by a tuple. -/
lemma exists_isTuple (z : (wordPartCyclic ω).toSimplicial _⦋n⦌) : ∃ x, IsTuple z x :=
  let ⟨x, hx⟩ := mk_surjective (((wordPartι ω).app (op (.mk n))).toFun z)
  ⟨x, hx.symm⟩

/-- Every tuple with cyclic word `ω` gives a simplex of `B(ω)`. -/
lemma exists_isTuple_of_coe_tupleWord_eq {x : Fin (n + 1) → CoordinateAxesMonoid ι}
    (hx : (tupleWord x : Cycle ι) = ω) :
    ∃ z : (wordPartCyclic ω).toSimplicial _⦋n⦌, IsTuple z x :=
  mk_mem_range_wordPartι_iff.2 (.inr hx)

/-- Every simplex of `B(ω)` other than the basepoint is given by a tuple of nonzero elements with
cyclic word `ω`. -/
lemma exists_isTuple_of_ne_point {z : (wordPartCyclic ω).toSimplicial _⦋n⦌}
    (hz : z ≠ ((wordPartCyclic ω).toSimplicial _⦋n⦌).point) :
    ∃ x : Fin (n + 1) → CoordinateAxesMonoid ι,
      (∀ i, x i ≠ 0) ∧ (tupleWord x : Cycle ι) = ω ∧ IsTuple z x :=
  exists_wordPartι_app_eq_mk_of_ne_point hz

/-- If `ω` has length `n + 1` and no cyclic repetitions, then every simplex of `B(ω)` of degree `n`
other than the basepoint is given by a tuple of coordinates. -/
lemma exists_isTuple_X_of_ne_point {z : (wordPartCyclic ω).toSimplicial _⦋n⦌}
    (hω : ω.Chain (· ≠ ·)) (hn : ω.length = n + 1)
    (hz : z ≠ ((wordPartCyclic ω).toSimplicial _⦋n⦌).point) :
    ∃ v : Fin (n + 1) → ι, (List.ofFn v : Cycle ι) = ω ∧ IsTuple z fun i ↦ X (v i) :=
  (wordPart_ne_point_iff_exists_eq_mk_X hω (a := .mk n) hn.symm).1 hz

namespace IsTuple

variable {z z' : (wordPartCyclic ω).toSimplicial _⦋n⦌} {x x' : Fin (n + 1) → CoordinateAxesMonoid ι}

/-! ### Uniqueness -/

/-- A simplex given by a tuple is the basepoint exactly when an entry of the tuple is zero. -/
lemma eq_point_iff (hz : IsTuple z x) :
    z = ((wordPartCyclic ω).toSimplicial _⦋n⦌).point ↔ ∃ i, x i = 0 := by
  have hι : Function.Injective ((wordPartι ω).app (op (.mk n))).toFun :=
    Pointed.wedgeSummandι_app_injective _ _ _ _
  exact hι.eq_iff.symm.trans
    ((Eq.congr hz ((wordPartι ω).app (op (.mk n))).map_point).trans mk_eq_point_iff)

/-- Simplices given by tuples, one of which has nonzero entries, are equal exactly when the tuples
are. -/
lemma eq_iff (hz : IsTuple z x) (hz' : IsTuple z' x') (hx : ∀ i, x i ≠ 0) :
    z = z' ↔ x = x' := by
  have hι : Function.Injective ((wordPartι ω).app (op (.mk n))).toFun :=
    Pointed.wedgeSummandι_app_injective _ _ _ _
  refine hι.eq_iff.symm.trans ?_
  refine (Eq.congr hz hz').trans (mk_eq_mk_iff.trans (or_iff_left ?_))
  exact fun h ↦ not_exists.2 hx h.1

/-! ### The operators -/

/-- The cyclic operator rotates the tuple. -/
lemma t (hz : IsTuple z x) :
    IsTuple (((wordPartCyclic ω).t n).asHom.toFun z) (x ∘ (finRotate (n + 1)).symm) := by
  rw [ConnesCyclicObject.toCyclicObject_obj_t_asHom]
  exact (congrFun (congrArg Pointed.Hom.toFun
    ((wordPartι ω).naturality (CyclicCategory.τ n).op)) z).trans
      ((congrArg _ hz).trans (map_τ_mk x))

/-- The iterates of the cyclic operator rotate the tuple. -/
lemma iterate_t (hz : IsTuple z x) (j : ℕ) :
    IsTuple (((wordPartCyclic ω).t n).asHom.toFun^[j] z)
      (x ∘ ⇑((finRotate (n + 1)).symm ^ j)) := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    exact ih.t

/-- Rotating the simplex `(x_{v 0}, …, x_{v n})` by `j` steps gives the simplex of `v'` exactly when
`v` is the rotation of the word `v'` by `j` steps. -/
lemma iterate_t_eq_iff {v v' : Fin (n + 1) → ι} (hz : IsTuple z fun i ↦ X (v i))
    (hz' : IsTuple z' fun i ↦ X (v' i)) (j : ℕ) :
    ((wordPartCyclic ω).t n).asHom.toFun^[j] z = z' ↔ (List.ofFn v').rotate j = List.ofFn v := by
  have hσ : (finRotate (n + 1)).symm ^ j = (finRotate (n + 1) ^ j).symm := by
    rw [← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, inv_pow]
  rw [(hz.iterate_t j).eq_iff hz' fun i ↦ X_ne_zero _, ← List.ofFn_comp_finRotate_pow,
    List.ofFn_injective.eq_iff, eq_comm (b := v), hσ, ← Equiv.comp_symm_eq]
  exact ⟨fun h ↦ funext fun i ↦ X_injective (congrFun h i), fun h ↦ congrArg (X ∘ ·) h⟩

/-- The faces multiply two cyclically consecutive entries of the tuple. -/
lemma δ {z : (wordPartCyclic ω).toSimplicial _⦋n + 1⦌} {x : Fin (n + 2) → CoordinateAxesMonoid ι}
    (hz : IsTuple z x) (i : Fin (n + 2)) :
    IsTuple (((wordPartCyclic ω).toSimplicial.δ i).toFun z) (hochschildFace i x) := by
  rw [wordPartCyclic_δ]
  exact (congrFun (congrArg Pointed.Hom.toFun ((wordPartι ω).naturality
    (CyclicCategory.fromSimplex.map (SimplexCategory.δ i)).op)) z).trans
      ((congrArg _ hz).trans (map_δ_mk i x))

/-- The degeneracies insert the entry `1` in the tuple. -/
lemma σ (hz : IsTuple z x) (i : Fin (n + 1)) :
    IsTuple (((wordPartCyclic ω).toSimplicial.σ i).toFun z) (i.succ.insertNth 1 x) := by
  rw [wordPartCyclic_σ]
  exact (congrFun (congrArg Pointed.Hom.toFun ((wordPartι ω).naturality
    (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op)) z).trans
      ((congrArg _ hz).trans (map_σ_mk i x))

/-- A simplex given by a tuple whose entry `i + 1` is `1` is a value of the degeneracy `σᵢ`. -/
lemma exists_σ_eq {z : (wordPartCyclic ω).toSimplicial _⦋n + 1⦌}
    {x : Fin (n + 2) → CoordinateAxesMonoid ι} (hz : IsTuple z x) {i : Fin (n + 1)}
    (hi : x i.succ = 1) : ∃ y, ((wordPartCyclic ω).toSimplicial.σ i).toFun y = z := by
  rw [wordPartCyclic_σ]
  exact exists_traceWeightPart_map_σ_eq hz hi

end IsTuple

end CoordinateAxesMonoid

end TauCeti
