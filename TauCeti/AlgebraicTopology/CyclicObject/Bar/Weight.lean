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

Let `w` be a weight on a monoid with zero `P` (`TauCeti.PointedMonoidWeight`): weights add in
nonzero products. The faces, degeneracies and rotations of the reduced cyclic bar construction
`B^cy(P)` preserve the total weight `w x₀ + ⋯ + w xₙ` of a tuple of nonzero elements, unless they
send it to the basepoint. So `B^cy(P)` is the wedge of the cyclic pointed sets `B^cy(P; m)` formed
by the basepoint and the tuples of total weight `m`.

For truncated polynomial algebras and cusps this splits topological Hochschild homology into the
pieces on which it is computed. For coordinate axes the computation uses the finer splitting by
cyclic words.

## Main definitions

* `TauCeti.reducedCyclicBar.weight w`: the total weight of a simplex.
* `TauCeti.reducedCyclicBar.weightPart w m`: the cyclic pointed set `B^cy(P; m)`, with its inclusion
  `TauCeti.reducedCyclicBar.weightPartι w m` into `B^cy(P)`.

## Main results

* `TauCeti.reducedCyclicBar.weight_map`: the structure maps preserve the total weight.
* `TauCeti.reducedCyclicBar.isColimitWeightPart`: `B^cy(P)` is the wedge of the `B^cy(P; m)`.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*,
  [arXiv:1903.08295](https://arxiv.org/abs/1903.08295), §1.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti

open ParacyclicCategory (toCyclic barMap)

variable {P : Type u} {W : Type v} [MonoidWithZero P] [AddCommMonoid W]

/-- The action of `Λ_∞` on tuples preserves the total weight, provided that no entry of the result
is zero. -/
lemma PointedMonoidWeight.sum_barMap (w : PointedMonoidWeight P W) {a b : ParacyclicCategory}
    (f : a ⟶ b) (x : Fin (b.len + 1) → P) (h : ∀ j, barMap f x j ≠ 0) :
    ∑ j, w (barMap f x j) = ∑ i, w (x i) := by
  have key (j : Fin (a.len + 1)) :
      Multiplicative.ofAdd (w (barMap f x j)) = barMap f (Multiplicative.ofAdd ∘ w ∘ x) j := by
    have hj := h j
    rw [ParacyclicCategory.barMap_apply] at hj ⊢
    rw [w.map_list_prod hj, ofAdd_list_prod, ParacyclicCategory.barMap_apply,
      List.map_map, List.map_map, ← comp_periodicExtension,
      ← comp_periodicExtension, Function.comp_assoc]
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_sum, ofAdd_sum]
  simp only [key, ParacyclicCategory.prod_barMap, Function.comp_apply]

namespace reducedCyclicBar

/-- The total weight `w x₀ + ⋯ + w xₙ` of a simplex `(x₀, …, xₙ)`, and `0` at the basepoint. -/
def weight (w : PointedMonoidWeight P W) (a : CyclicCategoryᵒᵖ) :
    (reducedCyclicBar P).obj a → W :=
  elim (a := a.unop) 0 fun x ↦ ∑ i, w (x i)

/-- The basepoint has total weight `0`. -/
@[simp]
lemma weight_point (w : PointedMonoidWeight P W) (a : CyclicCategoryᵒᵖ) :
    weight w a ((reducedCyclicBar P).obj a).point = 0 :=
  elim_point _ _

/-- The total weight of a tuple of nonzero elements is the sum of the weights of its entries. -/
lemma weight_mk (w : PointedMonoidWeight P W) {a : CyclicCategory} {x : Fin (a.len + 1) → P}
    (hx : ∀ i, x i ≠ 0) : weight w (op a) (mk x) = ∑ i, w (x i) :=
  elim_mk _ _ hx

/-- The structure maps of `B^cy(P)` preserve the total weight of the simplices which they do not
send to the basepoint. -/
lemma weight_map (w : PointedMonoidWeight P W) ⦃a b : CyclicCategoryᵒᵖ⦄ (f : a ⟶ b)
    (y : (reducedCyclicBar P).obj a)
    (hy : ((reducedCyclicBar P).map f).toFun y ≠ ((reducedCyclicBar P).obj b).point) :
    weight w b (((reducedCyclicBar P).map f).toFun y) = weight w a y := by
  obtain ⟨f, rfl⟩ : ∃ g, f = Quiver.Hom.op g := ⟨f.unop, rfl⟩
  induction f using CategoryTheory.Quotient.induction with
  | h f =>
    obtain ⟨x, rfl⟩ := mk_surjective y
    have h := map_toCyclic_map_mk f x
    have hf : ∀ j, barMap f x j ≠ 0 := by
      simpa using fun hj ↦ hy (h.trans (mk_eq_point_iff.2 hj))
    have hx : ∀ i, x i ≠ 0 := fun i hi ↦
      (ParacyclicCategory.exists_barMap_eq_zero f ⟨i, hi⟩).elim hf
    exact (congrArg _ h).trans ((weight_mk w hf).trans
      ((w.sum_barMap f x hf).trans (weight_mk w hx).symm))

/-- The weight `m` part `B^cy(P; m)` of the reduced cyclic bar construction: the basepoint and the
tuples of nonzero elements of total weight `m`. -/
def weightPart (w : PointedMonoidWeight P W) (m : W) : ConnesCyclicObject Pointed.{u} :=
  Pointed.wedgeSummand (weight w) (weight_map w) m

/-- The inclusion of the weight `m` part into the reduced cyclic bar construction. -/
def weightPartι (w : PointedMonoidWeight P W) (m : W) : weightPart w m ⟶ reducedCyclicBar P :=
  Pointed.wedgeSummandι (weight w) (weight_map w) m

/-- In every degree, the inclusion of the weight `m` part is injective. -/
lemma weightPartι_app_injective (w : PointedMonoidWeight P W) (m : W) (a : CyclicCategoryᵒᵖ) :
    Function.Injective ((weightPartι w m).app a).toFun :=
  Pointed.wedgeSummandι_app_injective _ _ m a

instance (w : PointedMonoidWeight P W) (m : W) : Mono (weightPartι w m) :=
  inferInstanceAs (Mono (Pointed.wedgeSummandι (weight w) (weight_map w) m))

/-- **The weight decomposition.** The reduced cyclic bar construction is the coproduct of its weight
parts in cyclic pointed sets, that is, their wedge. -/
def isColimitWeightPart (w : PointedMonoidWeight P W) :
    IsColimit (Cofan.mk (reducedCyclicBar P) (weightPartι w)) :=
  Pointed.isColimitWedgeSummand (weight w) (weight_map w)

/-- A tuple lies in the weight `m` part exactly when it gives the basepoint or has total weight `m`.
-/
lemma mk_mem_range_weightPartι_iff (w : PointedMonoidWeight P W) (m : W) {a : CyclicCategory}
    {x : Fin (a.len + 1) → P} :
    mk x ∈ Set.range ((weightPartι w m).app (op a)).toFun ↔
      (∃ i, x i = 0) ∨ ∑ i, w (x i) = m := by
  refine (Pointed.mem_range_wedgeSummandι_app _ _).trans ?_
  rw [mk_eq_point_iff]
  by_cases hx : ∃ i, x i = 0
  · simp [hx]
  · rw [weight_mk w (not_exists.1 hx)]

end reducedCyclicBar

end TauCeti
