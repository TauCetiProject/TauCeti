/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.TruncatedPowers
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Weight

/-!
# The weight parts of the cyclic bar construction of truncated powers

Let `Π_e = {0, 1, x, …, x ^ (e - 1)}` be the pointed monoid of truncated powers
(`TauCeti.TruncatedPowerMonoid`). The grading of `Π_e` by exponents splits its reduced cyclic bar
construction `B^cy(Π_e)` into the parts `B^cy(Π_e; s)` formed by the tuples whose exponents have sum
`s`. This file names these parts and, for `e > 0`, identifies the one of weight zero with `S⁰`.

## Main definitions

* `TauCeti.TruncatedPowerMonoid.degreePart e s`: the weight part `B^cy(Π_e; s)`.
* `TauCeti.TruncatedPowerMonoid.constIsoDegreePartZero`: the isomorphism `S⁰ ≅ B^cy(Π_e; 0)`,
  for `e > 0`.

## References

* L. Hesselholt, I. Madsen, *Cyclic polytopes and the K-theory of truncated polynomial algebras*,
  Invent. Math. 130 (1997), 73–97.
* M. Speirs, *On the K-theory of truncated polynomial algebras, revisited*,
  [arXiv:1901.10602](https://arxiv.org/abs/1901.10602).
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TauCeti.TruncatedPowerMonoid

open reducedCyclicBar

variable {e n : ℕ}

variable (e) in
/-- The part `B^cy(Π_e; s)` of the reduced cyclic bar construction of `Π_e` formed by the tuples
whose exponents have sum `s`. -/
abbrev degreePart (s : ℕ) : ConnesCyclicObject Pointed.{u} :=
  weightPart (degree : PointedMonoidWeight (TruncatedPowerMonoid.{u} e) ℕ) s

/-- The only tuple of nonzero elements of weight zero is `(1, …, 1)`. -/
private lemma eq_one_of_sum_degree_eq_zero {x : Fin (n + 1) → TruncatedPowerMonoid.{u} e}
    (hx : ∀ i, x i ≠ 0) (h : id (List.ofFn fun i ↦ degree (x i)).sum = 0) : x = 1 :=
  funext fun i ↦ by
    rw [id_eq, List.sum_ofFn, Finset.sum_eq_zero_iff] at h
    rw [← X_pow_degree (hx i), h i (Finset.mem_univ i), pow_zero, Pi.one_apply]

variable (e) in
/-- **The part of weight zero.** For `e > 0`, the only simplex of `B^cy(Π_e; 0)` in each degree
other than the basepoint is `(1, …, 1)`, so `B^cy(Π_e; 0)` is the constant cyclic pointed set `S⁰`.
-/
def constIsoDegreePartZero [NeZero e] :
    (Functor.const _).obj (typeToPointed.obj PUnit.{u + 1}) ≅ degreePart.{u} e 0 :=
  constIsoTraceWeightPart degree id add_comm rfl eq_one_of_sum_degree_eq_zero

/-- The isomorphism `S⁰ ≅ B^cy(Π_e; 0)` sends the element other than the basepoint to `(1, …, 1)`.
-/
@[simp]
lemma val_constIsoDegreePartZero_hom_app_some [NeZero e] (a : CyclicCategory) :
    (((constIsoDegreePartZero.{u} e).hom.app (op a)).toFun (some PUnit.unit)).val =
      reducedCyclicBar.mk 1 := by
  rw [constIsoDegreePartZero,
    val_constIsoTraceWeightPart_hom_app_some _ _ _ _ eq_one_of_sum_degree_eq_zero]

/-- The isomorphism `B^cy(Π_e; 0) ≅ S⁰` sends every simplex other than the basepoint to the element
of `S⁰` other than the basepoint. -/
lemma constIsoDegreePartZero_inv_app_of_ne_point [NeZero e] {a : CyclicCategory}
    {z : (degreePart.{u} e 0).obj (op a)} (hz : z ≠ ((degreePart.{u} e 0).obj (op a)).point) :
    ((constIsoDegreePartZero.{u} e).inv.app (op a)).toFun z = some PUnit.unit := by
  rw [constIsoDegreePartZero,
    constIsoTraceWeightPart_inv_app_of_ne_point _ _ _ _ eq_one_of_sum_degree_eq_zero hz]

end TauCeti.TruncatedPowerMonoid
