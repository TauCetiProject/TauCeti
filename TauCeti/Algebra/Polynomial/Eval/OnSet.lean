/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Evaluation of polynomials on a set

Evaluating a polynomial at every point of a set `s` gives a linear map from polynomials to
functions on `s`. Over a domain it is injective when `s` is infinite, since a nonzero polynomial
has only finitely many roots. This identifies a space of polynomials with the space of functions
it defines on `s`.

## Main definitions

* `Polynomial.evalOn s`: evaluation at the points of `s`, as a linear map `R[X] →ₗ[R] (s → R)`.

## Main results

* `Polynomial.evalOn_injective`: over a domain, evaluation on an infinite set is injective.
* `Polynomial.exists_linearMap_comp_evalOn`: over a field, every linear map out of `k[X]` extends
  to functions on any infinite subset `s : Set k`.
* `Polynomial.exists_linearMap_eval_eq`: over an infinite field `k`, every linear map out of `k[X]`
  extends to a linear map on `k → k` acting on polynomial functions `t ↦ Q.eval t`.
-/

public section

namespace Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- Evaluation of polynomials at the points of a set `s`, as a linear map to functions on `s`. -/
noncomputable def evalOn (s : Set R) : R[X] →ₗ[R] (s → R) :=
  LinearMap.pi fun z : s => leval (z : R)

@[simp]
theorem evalOn_apply (s : Set R) (p : R[X]) (z : s) : evalOn s p z = p.eval (z : R) := by
  simp [evalOn]

end Semiring

/-- Over a domain, evaluation of polynomials on an infinite set is injective. -/
theorem evalOn_injective [CommRing R] [IsDomain R] {s : Set R} (hs : s.Infinite) :
    Function.Injective (evalOn s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  exact eq_zero_of_infinite_isRoot p (hs.mono fun z hz => by simpa using congrFun hp ⟨z, hz⟩)

section Field

variable {k V : Type*} [Field k] [AddCommMonoid V] [Module k V]

/-- Over a field `k`, every linear map `φ : k[X] →ₗ[k] V` extends along `evalOn s` to a linear map
`L : (s → k) →ₗ[k] V` whenever `s : Set k` is infinite. -/
theorem exists_linearMap_comp_evalOn {s : Set k} (hs : s.Infinite) (φ : k[X] →ₗ[k] V) :
    ∃ L : (s → k) →ₗ[k] V, L ∘ₗ evalOn s = φ := by
  obtain ⟨g, hg⟩ := (evalOn s).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (evalOn_injective hs))
  exact ⟨φ ∘ₗ g, by rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]⟩

/-- Over an infinite field `k`, every linear map `φ : k[X] →ₗ[k] V` extends to a linear map
`L : (k → k) →ₗ[k] V` that agrees with `φ` on polynomial functions `t ↦ Q.eval t`.

Adapted from `Polynomial.exists_dual_eval_mul_eq_coeff_mul` in
`grh/src/Lib/Cohomology/WoodsHole.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_linearMap_eval_eq [Infinite k] (φ : k[X] →ₗ[k] V) :
    ∃ L : (k → k) →ₗ[k] V, ∀ Q : k[X], L (fun t : k ↦ Q.eval t) = φ Q := by
  obtain ⟨L, hL⟩ := exists_linearMap_comp_evalOn (Set.infinite_univ (α := k)) φ
  let res : (k → k) →ₗ[k] (↥(Set.univ : Set k) → k) :=
    LinearMap.funLeft k k (Subtype.val : ↥(Set.univ : Set k) → k)
  refine ⟨L ∘ₗ res, fun Q ↦ ?_⟩
  have hfun : res (fun t : k ↦ Q.eval t) = evalOn Set.univ Q := by
    ext z
    simp [res, evalOn_apply]
  rw [LinearMap.comp_apply, hfun]
  exact LinearMap.congr_fun hL Q

end Field

end Polynomial
