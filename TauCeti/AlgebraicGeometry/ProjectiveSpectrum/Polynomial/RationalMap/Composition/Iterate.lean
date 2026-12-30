/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Iterate
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.ReducedForms
public import TauCeti.CategoryTheory.Comma.Over.OverClass.End
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Composition.Degree

/-!
# Degrees of iterates of rational self-maps of projective space

Let `R` be a unique factorization domain, for instance a field. The iterates of a dominant rational
map `f : ℙ^I ⤏ ℙ^I` over `R` satisfy `deg f^n ≤ (deg f)^n`, with equality if `f` is defined
everywhere and `I` has at least two elements. The inequality can be strict: the Cremona map of the
plane has degree `2` and its square is the identity.

Suppose that `I` has at least two elements. A self-morphism `φ` of degree `0` is not dominant, and
its iterates are taken in the monoid of endomorphisms. In that sense `deg φ^n = (deg φ)^n` for every
self-morphism `φ` and every `n`, with `0 ^ 0 = 1`. If `I` has one element, both equalities fail for
`n = 0`: the identity of `ℙ^0` has degree `0`, and `(deg f)^0 = 1`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.formsDegree_iterate_le`: `deg f^n ≤ (deg f)^n`.
* `AlgebraicGeometry.Scheme.RationalMap.formsDegree_iterate_of_domain_eq_top`: equality if `f` is
  defined everywhere and `I` has at least two elements.
* `AlgebraicGeometry.Scheme.Hom.formsDegree_toRationalMap_pow`: `deg φ^n = (deg φ)^n` for every
  self-morphism `φ`, if `I` has at least two elements.

## References

* J. H. Silverman, *Dynamical degree, arithmetic entropy, and canonical heights for dominant
  rational self-maps of projective space*, Ergodic Theory Dynam. Systems 34 (2014), §1.
-/

public section

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme

open Proj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R I : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Finite I]

local notation "ℬ" => MvPolynomial.homogeneousSubmodule I R

namespace RationalMap

/-- **The degree of an iterate is at most the power of the degree.** -/
theorem formsDegree_iterate_le [Nonempty I] (f : Proj ℬ ⤏ Proj ℬ)
    [f.IsOver (Proj ℬ ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))] [f.IsDominant] (n : ℕ) :
    (f.iterate n).formsDegree ≤ f.formsDegree ^ n := by
  induction n with
  | zero =>
    rw [iterate_zero, pow_zero, ← rationalMapOfForms_X dense_formsDomain_X]
    exact formsDegree_rationalMapOfForms_le _
  | succ n ih =>
    rw [iterate_succ, pow_succ']
    exact (formsDegree_comp_le f _).trans (Nat.mul_le_mul_left _ ih)

/-- **Iterates of a morphism multiply degrees.** If a dominant rational self-map `f` of a projective
space with at least two coordinates is defined everywhere, then `deg f^n = (deg f)^n`. -/
theorem formsDegree_iterate_of_domain_eq_top [Nontrivial I] (f : Proj ℬ ⤏ Proj ℬ)
    [f.IsOver (Proj ℬ ↘ Spec (.of R)) (Proj ℬ ↘ Spec (.of R))] [f.IsDominant]
    (hf : f.domain = ⊤) (n : ℕ) : (f.iterate n).formsDegree = f.formsDegree ^ n := by
  induction n with
  | zero => rw [iterate_zero, pow_zero, formsDegree_id]
  | succ n ih => rw [iterate_succ', formsDegree_comp_of_domain_right_eq_top _ _ hf, ih, pow_succ]

end RationalMap

/-- **Degrees of the powers of an endomorphism.** For every morphism `φ : ℙ^I ⟶ ℙ^I` over `R`, where
`I` has at least two elements, and every `n`, `deg φ^n = (deg φ)^n`. The morphism need not be
dominant. For `φ` of degree `0` and `n = 0` this is `deg id = 1 = 0 ^ 0`. -/
@[simp]
theorem Hom.formsDegree_toRationalMap_pow [Nontrivial I] (φ : Proj ℬ ⟶ Proj ℬ)
    [φ.IsOver (Spec (.of R))] (n : ℕ) :
    (Hom.toRationalMap (End.of φ ^ n).asHom).formsDegree = φ.toRationalMap.formsDegree ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, End.one_asHom]; exact RationalMap.formsDegree_id
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, Hom.formsDegree_toRationalMap_comp, ih, pow_succ']

end AlgebraicGeometry.Scheme
