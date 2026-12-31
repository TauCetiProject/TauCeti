/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Uniqueness
import TauCeti.Algebra.Group.ForwardDiff.Basic
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Exponentials of commuting tangent vectors

Let `H` be a commutative bialgebra over `R`, the coordinate ring of an affine monoid `G`, which is
also a `ℚ`-algebra, and let `d` and `e` be tangent vectors at the identity whose left-invariant
vector fields `D` and `E` are locally nilpotent, so that the exponential points
`exp d = ε ∘ exp D` and `exp e = ε ∘ exp E` of `TauCeti.Bialgebra.expPoint` are defined. In
general their product in `G(R)` is `ε ∘ exp D ∘ exp E`
(`TauCeti.Bialgebra.toConv_expPoint_mul_toConv_expPoint`).

Suppose that `d` and `e` commute: `D` and `E` commute, equivalently `⁅d, e⁆ = 0`
(`TauCeti.Bialgebra.commute_leftInvariantDerivation_iff`). Then `D + E` is locally nilpotent and
`exp (D + E) = exp D ∘ exp E`, so

```text
exp (d + e) = exp d * exp e.
```

The same holds for the polynomial one-parameter subgroups `t ↦ exp (t d)` of
`TauCeti.Bialgebra.expPointAt` over every commutative `R`-algebra `B`, reduced or not:
`exp (s d)` and `exp (t e)` commute in `G(B)` for all `s, t : B`, and
`exp (t (d + e)) = exp (t d) * exp (t e)`. These are identities between polynomials in `s` and
`t` with coefficients in `R`; they hold at natural number parameters by the statement on
`R`-points, and a polynomial over a `ℚ`-algebra vanishing at all natural numbers is zero.

When all tangent vectors commute, as for a commutative affine monoid, and all their invariant
vector fields are locally nilpotent, as for a finite-type group with unipotent points over an
algebraically closed field of characteristic zero, the exponential is an injective homomorphism
from the additive group of the tangent space to `G(R)`.

## Main declarations

* `TauCeti.Bialgebra.toConv_expPoint_add_of_commute`: `exp (d + e) = exp d * exp e` for commuting
  tangent vectors.
* `TauCeti.Bialgebra.commute_toConv_expPoint`: the exponentials of commuting tangent vectors
  commute.
* `TauCeti.Bialgebra.commute_expPointAt`: the one-parameter subgroups of commuting tangent
  vectors commute, over every commutative value algebra.
* `TauCeti.Bialgebra.expPointAt_add_of_commute`: `exp (t (d + e)) = exp (t d) * exp (t e)` over
  every commutative value algebra.
* `TauCeti.Bialgebra.expPointMonoidHom`: the exponential as a homomorphism from the tangent
  space, when the tangent space is abelian and every invariant vector field is locally nilpotent;
  `TauCeti.Bialgebra.expPointMonoidHom_injective`: it is injective.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.c.
* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Encyclopaedia of
  Mathematical Sciences 136, Springer (2006), Chapter 1.
-/

public section

open Polynomial WithConv

namespace TauCeti.Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H]

variable [Algebra ℚ H] {d e : Derivation R H (CounitAlgebra R H R)}
  (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0)
  (he : ∀ h, ∃ n, (leftInvariantDerivation e)^[n] h = 0)

/-- **The exponential of a sum of commuting tangent vectors** is the product of their
exponentials: `exp (d + e) = exp d * exp e` when the left-invariant vector fields of `d` and
`e` commute, equivalently when `⁅d, e⁆ = 0` (`commute_leftInvariantDerivation_iff`). -/
theorem toConv_expPoint_add_of_commute
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e)) :
    toConv (expPoint (d + e) (exists_iterate_leftInvariantDerivation_add_eq_zero hde hd he)) =
      toConv (expPoint d hd) * toConv (expPoint e he) := by
  rw [toConv_expPoint_mul_toConv_expPoint, expPoint_def d hd, AlgHom.comp_assoc,
    ← Derivation.taylorExp_add_of_commute _ hd hde he, expPoint_def]
  simp only [map_add]

/-- The exponentials of two commuting tangent vectors commute. -/
theorem commute_toConv_expPoint
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e)) :
    Commute (toConv (expPoint d hd)) (toConv (expPoint e he)) := by
  rw [commute_iff_eq, ← toConv_expPoint_add_of_commute hd he hde,
    ← toConv_expPoint_add_of_commute he hd hde.symm]
  simp only [add_comm d e]

/-- At parameters in the base ring, the one-parameter subgroups of two commuting tangent vectors
commute. The general case `commute_expPointAt` is deduced from this one. -/
private theorem commute_expPointAt_base
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    (s t : R) : Commute (expPointAt d hd s) (expPointAt e he t) := by
  rw [expPointAt_eq_toConv_expPoint, expPointAt_eq_toConv_expPoint]
  exact commute_toConv_expPoint _ _ (commute_leftInvariantDerivation_smul hde s t)

/-- The polynomial curve `t ↦ exp (t d)`, as a point with values in polynomials, evaluates to
the curve at each parameter. -/
private theorem mapValue_aeval_toConv_expPointPolynomial {B : Type*} [CommRing B] [Algebra R B]
    (t : B) :
    AlgHom.mapValue (aeval t) (toConv (expPointPolynomial d hd)) = expPointAt d hd t := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, expPointAt_def]

/-- The curve `s ↦ exp (s d)` as a point with values in polynomials in two parameters, placed in
the inner variable, evaluates to the curve at the first parameter. -/
private theorem mapValue_aevalAeval_mapValue_CAlgHom {B : Type*} [CommRing B] [Algebra R B]
    (s t : B) :
    AlgHom.mapValue (aevalAeval s t)
        (AlgHom.mapValue CAlgHom (toConv (expPointPolynomial d hd))) = expPointAt d hd s := by
  have hs : (aevalAeval s t).comp (CAlgHom (R := R) (A := R[X])) = aeval s := by
    ext
    simp
  rw [AlgHom.mapValue_mapValue, hs, mapValue_aeval_toConv_expPointPolynomial]

/-- The curve `t ↦ exp (t d)` as a point with values in polynomials in two parameters, placed in
the outer variable, evaluates to the curve at the second parameter. -/
private theorem mapValue_aevalAeval_mapValue_mapAlgHom {B : Type*} [CommRing B] [Algebra R B]
    (s t : B) :
    AlgHom.mapValue (aevalAeval s t)
        (AlgHom.mapValue (mapAlgHom (Algebra.ofId R R[X])) (toConv (expPointPolynomial d hd))) =
      expPointAt d hd t := by
  have ht : (aevalAeval s t).comp (mapAlgHom (Algebra.ofId R R[X])) = aeval t := by
    ext
    simp
  rw [AlgHom.mapValue_mapValue, ht, mapValue_aeval_toConv_expPointPolynomial]

/-- Two points with values in polynomials over the base ring are equal when they agree at every
natural number parameter: their coordinates are polynomials over a `ℚ`-algebra. -/
private theorem eq_of_forall_mapValue_aeval_natCast_eq {f g : WithConv (H →ₐ[R] R[X])}
    (hfg : ∀ n : ℕ, AlgHom.mapValue (aeval (n : R)) f = AlgHom.mapValue (aeval (n : R)) g) :
    f = g := by
  have := hasUniqueDiv_of_algebra_rat R H R
  refine WithConv.ext (AlgHom.ext fun h => sub_eq_zero.mp ?_)
  refine eq_zero_of_eval_natCast_eq_zero (R := R) _ fun n _ => ?_
  -- The coordinate `h` of the two points evaluated at `n`.
  have key := congrArg (fun k : WithConv (H →ₐ[R] R) => k.ofConv h) (hfg n)
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, coe_aeval_eq_eval] at key
  rw [eval_sub, key, sub_self]

/-- Two points with values in polynomials in two parameters over the base ring are equal when
they agree at every pair of natural number parameters: polynomial extensionality in the outer
variable and then in the inner one. -/
private theorem eq_of_forall_mapValue_aevalAeval_natCast_eq {f g : WithConv (H →ₐ[R] R[X][X])}
    (hfg : ∀ m n : ℕ, AlgHom.mapValue (aevalAeval (m : R) (n : R)) f =
      AlgHom.mapValue (aevalAeval (m : R) (n : R)) g) :
    f = g := by
  have := hasUniqueDiv_of_algebra_rat R H R
  have := hasUniqueDiv_of_algebra_rat R H R[X]
  refine WithConv.ext (AlgHom.ext fun h => sub_eq_zero.mp ?_)
  refine eq_zero_of_eval_natCast_eq_zero (R := R[X]) _ fun n _ =>
    eq_zero_of_eval_natCast_eq_zero (R := R) _ fun m _ => ?_
  -- The coordinate `h` of the two points evaluated at `(m, n)`: the outer variable at `n` and
  -- then the inner one at `m`.
  have key := congrArg (fun k : WithConv (H →ₐ[R] R) => k.ofConv h) (hfg m n)
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, coe_aevalAeval_eq_evalEval,
    evalEval, C_eq_natCast] at key
  rw [eval_sub, eval_sub, key, sub_self]

/-- The polynomial curves of two commuting tangent vectors, in independent parameters, commute as
points with values in polynomials in two parameters: they commute at all pairs of natural number
parameters, by the statement on points over the base ring. -/
private theorem commute_mapValue_expPointPolynomial
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e)) :
    Commute (AlgHom.mapValue CAlgHom (toConv (expPointPolynomial d hd)))
      (AlgHom.mapValue (mapAlgHom (Algebra.ofId R R[X]))
        (toConv (expPointPolynomial e he))) := by
  rw [commute_iff_eq]
  refine eq_of_forall_mapValue_aevalAeval_natCast_eq fun m n => ?_
  simp only [map_mul, mapValue_aevalAeval_mapValue_CAlgHom,
    mapValue_aevalAeval_mapValue_mapAlgHom]
  exact (commute_expPointAt_base hd he hde m n).eq

/-- **The one-parameter subgroups of two commuting tangent vectors commute**: `exp (s d)` and
`exp (t e)` commute for all parameters `s` and `t` in every commutative value algebra. -/
theorem commute_expPointAt
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    {B : Type*} [CommRing B] [Algebra R B] (s t : B) :
    Commute (expPointAt d hd s) (expPointAt e he t) := by
  have h := (commute_mapValue_expPointPolynomial hd he hde).map
    (AlgHom.mapValue (aevalAeval s t))
  rwa [mapValue_aevalAeval_mapValue_CAlgHom, mapValue_aevalAeval_mapValue_mapAlgHom] at h

/-- At parameters in the base ring, the one-parameter subgroup of a sum of commuting tangent
vectors is the product of their one-parameter subgroups. The general case
`expPointAt_add_of_commute` is deduced from this one. -/
private theorem expPointAt_add_of_commute_base
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    (t : R) :
    expPointAt (d + e) (exists_iterate_leftInvariantDerivation_add_eq_zero hde hd he) t =
      expPointAt d hd t * expPointAt e he t := by
  simp only [expPointAt_eq_toConv_expPoint, smul_add]
  exact toConv_expPoint_add_of_commute _ _ (commute_leftInvariantDerivation_smul hde t t)

/-- The polynomial curve of a sum of commuting tangent vectors is the product of their polynomial
curves: the two sides agree at all natural number parameters, by the statement on points over
the base ring. -/
private theorem toConv_expPointPolynomial_add_of_commute
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e)) :
    toConv (expPointPolynomial (d + e)
        (exists_iterate_leftInvariantDerivation_add_eq_zero hde hd he)) =
      toConv (expPointPolynomial d hd) * toConv (expPointPolynomial e he) := by
  refine eq_of_forall_mapValue_aeval_natCast_eq fun n => ?_
  simp only [map_mul, mapValue_aeval_toConv_expPointPolynomial]
  exact expPointAt_add_of_commute_base hd he hde n

/-- **The one-parameter subgroup of a sum of commuting tangent vectors** is the product of their
one-parameter subgroups: `exp (t (d + e)) = exp (t d) * exp (t e)`, for every parameter `t` in
every commutative value algebra. -/
theorem expPointAt_add_of_commute
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    {B : Type*} [CommRing B] [Algebra R B] (t : B) :
    expPointAt (d + e) (exists_iterate_leftInvariantDerivation_add_eq_zero hde hd he) t =
      expPointAt d hd t * expPointAt e he t := by
  rw [← mapValue_aeval_toConv_expPointPolynomial hd, ← mapValue_aeval_toConv_expPointPolynomial he,
    ← map_mul, ← toConv_expPointPolynomial_add_of_commute hd he hde,
    mapValue_aeval_toConv_expPointPolynomial]

section Abelian

variable [IsLieAbelian (Derivation R H (CounitAlgebra R H R))]
  (hH : ∀ (d : Derivation R H (CounitAlgebra R H R)) (h : H),
    ∃ n, (leftInvariantDerivation d)^[n] h = 0)

/-- **The exponential homomorphism of an abelian tangent space.** When all tangent vectors at
the identity commute, as for a commutative affine monoid, and all their left-invariant vector
fields are locally nilpotent, the exponential `d ↦ exp d` is a homomorphism from the additive
group of the tangent space to the monoid of points. -/
noncomputable def expPointMonoidHom :
    Multiplicative (Derivation R H (CounitAlgebra R H R)) →* WithConv (H →ₐ[R] R) where
  toFun d := toConv (expPoint d.toAdd (hH d.toAdd))
  map_one' := by rw [toAdd_one, expPoint_zero, toConv_counitAlgHom]
  map_mul' d e := toConv_expPoint_add_of_commute (hH d.toAdd) (hH e.toAdd)
    (commute_leftInvariantDerivation_iff.mpr (trivial_lie_zero _ _ d.toAdd e.toAdd))

/-- The exponential homomorphism sends a tangent vector to its exponential point. -/
@[simp]
theorem expPointMonoidHom_apply (d : Multiplicative (Derivation R H (CounitAlgebra R H R))) :
    expPointMonoidHom hH d = toConv (expPoint d.toAdd (hH d.toAdd)) :=
  (rfl)

/-- The exponential homomorphism of an abelian tangent space is injective: an exponential point
determines its tangent vector. -/
theorem expPointMonoidHom_injective : Function.Injective (expPointMonoidHom hH) := fun d e h =>
  Multiplicative.toAdd.injective
    (Derivation.eq_of_expPoint_eq _ _ (hH d.toAdd) (hH e.toAdd) (toConv_injective h))

end Abelian

end TauCeti.Bialgebra
