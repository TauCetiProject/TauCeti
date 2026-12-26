/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.Weight
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Pointed
public import TauCeti.CategoryTheory.Category.Pointed.Wedge

/-!
# The weight decomposition of the reduced cyclic bar construction

Let `w` be a weight on a monoid with zero `P` (`TauCeti.PointedMonoidWeight`), with values in an
additive monoid `W`: weights add in nonzero products. The faces, degeneracies and rotations of the
reduced cyclic bar construction `B^cy(P)` send a tuple `(x₀, …, xₙ)` of nonzero elements either to
the basepoint or to a tuple with the same total weight `w x₀ + ⋯ + w xₙ`, up to a cyclic rotation of
the summands.

If `W` is commutative the rotation does not matter, and `B^cy(P)` is the wedge of the cyclic pointed
sets `B^cy(P; m)` formed by the basepoint and the tuples of total weight `m`. For truncated
polynomial algebras and cusps this splits topological Hochschild homology into the pieces on which
it is computed.

In general, let `t` be a function on `W` with `t (a + b) = t (b + a)`. The value
`t (w x₀ + ⋯ + w xₙ)` is preserved, and `B^cy(P)` is the wedge of the parts on which it is constant.
If `W` is a free monoid and `t` sends a word to its cyclic word, this is the splitting by cyclic
words which is used for coordinate axes.

## Main definitions

* `TauCeti.reducedCyclicBar.traceWeight w t`: the value `t (w x₀ + ⋯ + w xₙ)` on a simplex.
* `TauCeti.reducedCyclicBar.traceWeightPart w ht l`: the cyclic pointed set of simplices on which it
  is `l`, with its inclusion `TauCeti.reducedCyclicBar.traceWeightPartι w ht l` into `B^cy(P)`.
* `TauCeti.reducedCyclicBar.weight w`: the total weight of a simplex, for commutative `W`.
* `TauCeti.reducedCyclicBar.weightPart w m`: the cyclic pointed set `B^cy(P; m)`, with its inclusion
  `TauCeti.reducedCyclicBar.weightPartι w m` into `B^cy(P)`.

## Main results

* `TauCeti.reducedCyclicBar.traceWeight_map`, `TauCeti.reducedCyclicBar.weight_map`: the structure
  maps preserve the total weight.
* `TauCeti.reducedCyclicBar.isColimitTraceWeightPart`,
  `TauCeti.reducedCyclicBar.isColimitWeightPart`: `B^cy(P)` is the wedge of its parts.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*,
  [arXiv:1903.08295](https://arxiv.org/abs/1903.08295), §1.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u v w

namespace TauCeti

open ParacyclicCategory (toCyclic barMap)

section Trace

variable {P : Type u} {W : Type v} {T : Type w} [MonoidWithZero P] [AddMonoid W]

/-- The action of `Λ_∞` on tuples preserves the total weight up to a cyclic rotation of the
summands, provided that no entry of the result is zero. -/
lemma PointedMonoidWeight.apply_sum_ofFn_barMap (w : PointedMonoidWeight P W) {t : W → T}
    (ht : ∀ a b, t (a + b) = t (b + a)) {a b : ParacyclicCategory} (f : a ⟶ b)
    (x : Fin (b.len + 1) → P) (h : ∀ j, barMap f x j ≠ 0) :
    t (List.ofFn fun j ↦ w (barMap f x j)).sum = t (List.ofFn fun i ↦ w (x i)).sum := by
  have key : (fun j ↦ Multiplicative.ofAdd (w (barMap f x j))) =
      barMap f fun i ↦ Multiplicative.ofAdd (w (x i)) := funext fun j ↦ by
    have hj := h j
    rw [ParacyclicCategory.barMap_apply] at hj
    simp only [ParacyclicCategory.barMap_apply, w.map_list_prod hj, ofAdd_list_prod, List.map_map,
      ← Function.comp_def, comp_periodicExtension]
  have := ParacyclicCategory.apply_prod_ofFn_barMap (t := t ∘ Multiplicative.toAdd)
    (fun a b ↦ ht a.toAdd b.toAdd) f fun i ↦ Multiplicative.ofAdd (w (x i))
  rw [← key] at this
  simpa [toAdd_list_sum, List.map_ofFn, Function.comp_def] using this

namespace reducedCyclicBar

/-- The value `t (w x₀ + ⋯ + w xₙ)` at a simplex `(x₀, …, xₙ)`, and `t 0` at the basepoint. It is
preserved by the structure maps if `t (a + b) = t (b + a)`. -/
def traceWeight (w : PointedMonoidWeight P W) (t : W → T) (a : CyclicCategoryᵒᵖ) :
    (reducedCyclicBar P).obj a → T :=
  elim (a := a.unop) (t 0) fun x ↦ t (List.ofFn fun i ↦ w (x i)).sum

/-- The basepoint has total weight `t 0`. -/
@[simp]
lemma traceWeight_point (w : PointedMonoidWeight P W) (t : W → T) (a : CyclicCategoryᵒᵖ) :
    traceWeight w t a ((reducedCyclicBar P).obj a).point = t 0 :=
  elim_point _ _

/-- The total weight of a tuple of nonzero elements. -/
lemma traceWeight_mk (w : PointedMonoidWeight P W) (t : W → T) {a : CyclicCategory}
    {x : Fin (a.len + 1) → P} (hx : ∀ i, x i ≠ 0) :
    traceWeight w t (op a) (mk x) = t (List.ofFn fun i ↦ w (x i)).sum :=
  elim_mk _ _ hx

/-- The structure maps of `B^cy(P)` preserve the total weight of the simplices which they do not
send to the basepoint. -/
lemma traceWeight_map (w : PointedMonoidWeight P W) {t : W → T}
    (ht : ∀ a b, t (a + b) = t (b + a)) ⦃a b : CyclicCategoryᵒᵖ⦄ (f : a ⟶ b)
    (y : (reducedCyclicBar P).obj a)
    (hy : ((reducedCyclicBar P).map f).toFun y ≠ ((reducedCyclicBar P).obj b).point) :
    traceWeight w t b (((reducedCyclicBar P).map f).toFun y) = traceWeight w t a y := by
  obtain ⟨f, rfl⟩ : ∃ g, f = Quiver.Hom.op g := ⟨f.unop, rfl⟩
  induction f using CategoryTheory.Quotient.induction with
  | h f =>
    obtain ⟨x, rfl⟩ := mk_surjective y
    have h := map_toCyclic_map_mk f x
    have hf : ∀ j, barMap f x j ≠ 0 := by
      simpa using fun hj ↦ hy (h.trans (mk_eq_point_iff.2 hj))
    have hx : ∀ i, x i ≠ 0 := fun i hi ↦
      (ParacyclicCategory.exists_barMap_eq_zero f ⟨i, hi⟩).elim hf
    -- `h` and `traceWeight_mk` cannot be used to rewrite, as `mk x` for `x` indexed by
    -- `Fin (b.len + 1)` is a simplex over `toCyclic.obj b` only up to unfolding.
    exact (congrArg _ h).trans ((traceWeight_mk w t hf).trans
      ((w.apply_sum_ofFn_barMap ht f x hf).trans (traceWeight_mk w t hx).symm))

/-- The part of the reduced cyclic bar construction of total weight `l`: the basepoint and the
tuples of nonzero elements with `t (w x₀ + ⋯ + w xₙ) = l`. It is an abbreviation, so that the lemmas
on `Pointed.wedgeSummand` and `Pointed.wedgeSummandι` apply, for example that the inclusion into
`B^cy(P)` is injective. -/
abbrev traceWeightPart (w : PointedMonoidWeight P W) {t : W → T}
    (ht : ∀ a b, t (a + b) = t (b + a)) (l : T) : ConnesCyclicObject Pointed.{u} :=
  Pointed.wedgeSummand (traceWeight w t) (traceWeight_map w ht) l

/-- The inclusion of the part of total weight `l` into the reduced cyclic bar construction. -/
abbrev traceWeightPartι (w : PointedMonoidWeight P W) {t : W → T}
    (ht : ∀ a b, t (a + b) = t (b + a)) (l : T) : traceWeightPart w ht l ⟶ reducedCyclicBar P :=
  Pointed.wedgeSummandι (traceWeight w t) (traceWeight_map w ht) l

/-- **The weight decomposition.** The reduced cyclic bar construction is the coproduct of its parts
of fixed total weight in cyclic pointed sets, that is, their wedge. -/
def isColimitTraceWeightPart (w : PointedMonoidWeight P W) {t : W → T}
    (ht : ∀ a b, t (a + b) = t (b + a)) :
    IsColimit (Cofan.mk (reducedCyclicBar P) (traceWeightPartι w ht)) :=
  Pointed.isColimitWedgeSummand (traceWeight w t) (traceWeight_map w ht)

/-- A tuple lies in the part of total weight `l` exactly when it gives the basepoint or has total
weight `l`. -/
lemma mk_mem_range_traceWeightPartι_iff (w : PointedMonoidWeight P W) {t : W → T}
    (ht : ∀ a b, t (a + b) = t (b + a)) (l : T) {a : CyclicCategory} {x : Fin (a.len + 1) → P} :
    mk x ∈ Set.range ((traceWeightPartι w ht l).app (op a)).toFun ↔
      (∃ i, x i = 0) ∨ t (List.ofFn fun i ↦ w (x i)).sum = l := by
  refine (Pointed.mem_range_wedgeSummandι_app _ _).trans ?_
  rw [mk_eq_point_iff]
  by_cases hx : ∃ i, x i = 0
  · simp [hx]
  · rw [traceWeight_mk w t (not_exists.1 hx)]

end reducedCyclicBar

end Trace

variable {P : Type u} {W : Type v} [MonoidWithZero P] [AddCommMonoid W]

namespace reducedCyclicBar

/-- The total weight `w x₀ + ⋯ + w xₙ` of a simplex `(x₀, …, xₙ)`, and `0` at the basepoint, for a
weight with values in a commutative monoid. It is the case of `traceWeight` where `t` is the
identity. -/
abbrev weight (w : PointedMonoidWeight P W) (a : CyclicCategoryᵒᵖ) :
    (reducedCyclicBar P).obj a → W :=
  traceWeight w id a

/-- The basepoint has total weight `0`. -/
lemma weight_point (w : PointedMonoidWeight P W) (a : CyclicCategoryᵒᵖ) :
    weight w a ((reducedCyclicBar P).obj a).point = 0 :=
  traceWeight_point w id a

/-- The total weight of a tuple of nonzero elements is the sum of the weights of its entries. -/
lemma weight_mk (w : PointedMonoidWeight P W) {a : CyclicCategory} {x : Fin (a.len + 1) → P}
    (hx : ∀ i, x i ≠ 0) : weight w (op a) (mk x) = ∑ i, w (x i) :=
  (traceWeight_mk w id hx).trans List.sum_ofFn

/-- The structure maps of `B^cy(P)` preserve the total weight of the simplices which they do not
send to the basepoint. -/
lemma weight_map (w : PointedMonoidWeight P W) ⦃a b : CyclicCategoryᵒᵖ⦄ (f : a ⟶ b)
    (y : (reducedCyclicBar P).obj a)
    (hy : ((reducedCyclicBar P).map f).toFun y ≠ ((reducedCyclicBar P).obj b).point) :
    weight w b (((reducedCyclicBar P).map f).toFun y) = weight w a y :=
  traceWeight_map w add_comm f y hy

/-- The weight `m` part `B^cy(P; m)` of the reduced cyclic bar construction: the basepoint and the
tuples of nonzero elements of total weight `m`. It is an abbreviation, so that the lemmas on
`Pointed.wedgeSummand` and `Pointed.wedgeSummandι` apply, for example that the inclusion into
`B^cy(P)` is injective. -/
abbrev weightPart (w : PointedMonoidWeight P W) (m : W) : ConnesCyclicObject Pointed.{u} :=
  traceWeightPart w (t := id) add_comm m

/-- The inclusion of the weight `m` part into the reduced cyclic bar construction. -/
abbrev weightPartι (w : PointedMonoidWeight P W) (m : W) : weightPart w m ⟶ reducedCyclicBar P :=
  traceWeightPartι w (t := id) add_comm m

/-- **The weight decomposition.** The reduced cyclic bar construction is the coproduct of its weight
parts in cyclic pointed sets, that is, their wedge. -/
def isColimitWeightPart (w : PointedMonoidWeight P W) :
    IsColimit (Cofan.mk (reducedCyclicBar P) (weightPartι w)) :=
  isColimitTraceWeightPart w (t := id) add_comm

/-- A tuple lies in the weight `m` part exactly when it gives the basepoint or has total weight `m`.
-/
lemma mk_mem_range_weightPartι_iff (w : PointedMonoidWeight P W) (m : W) {a : CyclicCategory}
    {x : Fin (a.len + 1) → P} :
    mk x ∈ Set.range ((weightPartι w m).app (op a)).toFun ↔
      (∃ i, x i = 0) ∨ ∑ i, w (x i) = m := by
  rw [mk_mem_range_traceWeightPartι_iff, id_eq, List.sum_ofFn]

end reducedCyclicBar

end TauCeti
