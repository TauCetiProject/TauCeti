/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Uniqueness
import TauCeti.Algebra.Group.ForwardDiff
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

section Commute

variable {d e : Derivation R H (CounitAlgebra R H R)}

/-- Rescaling two tangent vectors with commuting left-invariant vector fields keeps the
left-invariant vector fields commuting. -/
private theorem commute_leftInvariantDerivation_smul
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    (s t : R) :
    Commute (leftInvariantDerivation (s • d) : Module.End R H)
      (leftInvariantDerivation (t • e)) := by
  rw [leftInvariantDerivation_smul, leftInvariantDerivation_smul, Derivation.coe_smul_linearMap,
    Derivation.coe_smul_linearMap]
  exact (hde.smul_left s).smul_right t

end Commute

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
  rw [toConv_expPoint_mul_toConv_expPoint]
  congr 1
  ext h
  rw [AlgHom.comp_apply, expPoint_apply, expPoint_apply, ← AlgHom.comp_apply,
    ← Derivation.taylorExp_add_of_commute _ hd hde he]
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

/-- The curve `s ↦ exp (s d)` as a point with values in polynomials in two parameters, placed in
the inner variable, evaluates to the curve at the first parameter. -/
private theorem mapValue_aevalAeval_mapValue_CAlgHom {B : Type*} [CommRing B] [Algebra R B]
    (s t : B) :
    AlgHom.mapValue (aevalAeval s t)
        (AlgHom.mapValue CAlgHom (toConv (expPointPolynomial d hd))) = expPointAt d hd s := by
  rw [AlgHom.mapValue_mapValue, expPointAt_def, AlgHom.mapValue_apply, ofConv_toConv]
  congr 2
  ext
  simp

/-- The curve `t ↦ exp (t d)` as a point with values in polynomials in two parameters, placed in
the outer variable, evaluates to the curve at the second parameter. -/
private theorem mapValue_aevalAeval_mapValue_mapAlgHom {B : Type*} [CommRing B] [Algebra R B]
    (s t : B) :
    AlgHom.mapValue (aevalAeval s t)
        (AlgHom.mapValue (mapAlgHom (Algebra.ofId R R[X])) (toConv (expPointPolynomial d hd))) =
      expPointAt d hd t := by
  rw [AlgHom.mapValue_mapValue, expPointAt_def, AlgHom.mapValue_apply, ofConv_toConv]
  congr 2
  ext
  simp

/-- The polynomial curves of two commuting tangent vectors, in independent parameters, commute as
points with values in polynomials in two parameters: their coordinates are polynomials over a
`ℚ`-algebra which agree at all pairs of natural numbers. -/
private theorem commute_mapValue_expPointPolynomial
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e)) :
    Commute (AlgHom.mapValue CAlgHom (toConv (expPointPolynomial d hd)))
      (AlgHom.mapValue (mapAlgHom (Algebra.ofId R R[X]))
        (toConv (expPointPolynomial e he))) := by
  -- The counit supplies the rational scalars needed for polynomial identities over `R`.
  let : Algebra ℚ R :=
    ((_root_.Bialgebra.counitAlgHom R H).toRingHom.comp (algebraMap ℚ H)).toAlgebra
  have := HasUniqueDiv.of_module_rat R
  have := HasUniqueDiv.of_module_rat R[X]
  rw [commute_iff_eq]
  apply WithConv.ext
  ext h : 1
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_natCast_eq_zero (R := R[X]) _ fun n _ =>
    eq_zero_of_eval_natCast_eq_zero (R := R) _ fun m _ => ?_
  -- Evaluating both parameters at natural numbers gives commuting points over the base ring.
  have key := (commute_expPointAt_base hd he hde m n).eq
  rw [← mapValue_aevalAeval_mapValue_CAlgHom hd (m : R) (n : R),
    ← mapValue_aevalAeval_mapValue_mapAlgHom he (m : R) (n : R), ← map_mul, ← map_mul] at key
  -- The goal evaluates the outer variable at `n` and then the inner one at `m`, which is
  -- `aevalAeval m n` applied to the difference of the two coordinates.
  simpa [coe_aevalAeval_eq_evalEval, evalEval, sub_eq_zero] using
    congrArg (fun g : WithConv (H →ₐ[R] R) => g h) key

/-- **The one-parameter subgroups of two commuting tangent vectors commute**: `exp (s d)` and
`exp (t e)` commute for all parameters `s` and `t` in every commutative value algebra. -/
theorem commute_expPointAt
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    {B : Type*} [CommRing B] [Algebra R B] (s t : B) :
    Commute (expPointAt d hd s) (expPointAt e he t) := by
  have h := (commute_mapValue_expPointPolynomial hd he hde).map
    (AlgHom.mapValue (aevalAeval s t))
  rwa [mapValue_aevalAeval_mapValue_CAlgHom, mapValue_aevalAeval_mapValue_mapAlgHom] at h

/-- The polynomial curve of a sum of commuting tangent vectors is the product of their polynomial
curves: the coordinates of both sides are polynomials over a `ℚ`-algebra which agree at all
natural numbers. -/
private theorem toConv_expPointPolynomial_add_of_commute
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e)) :
    toConv (expPointPolynomial (d + e)
        (exists_iterate_leftInvariantDerivation_add_eq_zero hde hd he)) =
      toConv (expPointPolynomial d hd) * toConv (expPointPolynomial e he) := by
  -- The counit supplies the rational scalars needed for polynomial identities over `R`.
  let : Algebra ℚ R :=
    ((_root_.Bialgebra.counitAlgHom R H).toRingHom.comp (algebraMap ℚ H)).toAlgebra
  have := HasUniqueDiv.of_module_rat R
  apply WithConv.ext
  ext h : 1
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_natCast_eq_zero (R := R) _ fun m _ => ?_
  -- At a natural number parameter both sides are exponential points of rescaled vectors.
  have key : expPointAt (d + e) (exists_iterate_leftInvariantDerivation_add_eq_zero hde hd he)
      (m : R) = AlgHom.mapValue (aeval (m : R))
        (toConv (expPointPolynomial d hd) * toConv (expPointPolynomial e he)) := by
    rw [map_mul, AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv,
      ← expPointAt_def, ← expPointAt_def, expPointAt_eq_toConv_expPoint,
      expPointAt_eq_toConv_expPoint, expPointAt_eq_toConv_expPoint,
      ← toConv_expPoint_add_of_commute _ _ (commute_leftInvariantDerivation_smul hde _ _)]
    simp only [smul_add]
  -- The goal evaluates the difference of the two coordinates at `m`.
  simpa [sub_eq_zero, coe_aeval_eq_eval] using
    congrArg (fun g : WithConv (H →ₐ[R] R) => g h) key

/-- **The one-parameter subgroup of a sum of commuting tangent vectors** is the product of their
one-parameter subgroups: `exp (t (d + e)) = exp (t d) * exp (t e)`, for every parameter `t` in
every commutative value algebra. -/
theorem expPointAt_add_of_commute
    (hde : Commute (leftInvariantDerivation d : Module.End R H) (leftInvariantDerivation e))
    {B : Type*} [CommRing B] [Algebra R B] (t : B) :
    expPointAt (d + e) (exists_iterate_leftInvariantDerivation_add_eq_zero hde hd he) t =
      expPointAt d hd t * expPointAt e he t := by
  rw [expPointAt_def, expPointAt_def, expPointAt_def, ← AlgHom.mapValue_apply,
    ← AlgHom.mapValue_apply, ← AlgHom.mapValue_apply, ← map_mul,
    toConv_expPointPolynomial_add_of_commute hd he hde]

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
