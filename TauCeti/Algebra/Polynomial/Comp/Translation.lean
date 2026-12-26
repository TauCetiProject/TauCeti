/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Degree.NextCoeff
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Descent of translations along a homomorphism of fields

Let `φ : F → L` be a homomorphism of fields, and suppose that the image over `L` of a polynomial `p`
over `F` is `q ∘ (X + β)`, where the coefficient of `q` below the leading one vanishes. If `deg p`
is nonzero in `F`, then the translation `β` lies in `F`: up to the factor `deg p`, it is the
quotient of the two highest coefficients of `p`. The same holds for `w ∘ q ∘ (X + β)` with any outer
polynomial `w`, if `q` has degree at least two. This is used to show that a normal form of `p`
over `L`, such as a power or a Dickson polynomial up to linear changes of variable, is already
defined over `F` if its degree is nonzero in `F`.

## Main results

* `Polynomial.exists_map_eq_of_map_eq_comp_X_add_C`: inner translations descend, for
  `deg p` nonzero in `F`.
* `Polynomial.exists_map_eq_of_map_eq_comp_comp_X_add_C`: they descend through an outer polynomial,
  if moreover `q` has degree at least two.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, Lemma 2, pp. 25–27.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/Descent.lean`, is a prior formalization of the descent of inner translations,
  for the power `X ^ n` below an outer polynomial of degree one. It finds the translation from the
  two highest coefficients in the same way.
-/

public section

namespace Polynomial

variable {F L : Type*} [Field F] [Field L] {φ : F →+* L}

/-- **Inner translations descend**: if the image of `p` over `L` is `q ∘ (X + β)`, where the
coefficient of `q` below the leading one vanishes, and `deg p` is nonzero in `F`, then `β` comes
from `F`. The degree hypothesis is needed: in characteristic `ℓ` the polynomial
`(X + β) ^ ℓ = X ^ ℓ + β ^ ℓ` can have coefficients in `F` without `β` lying in `F`. -/
theorem exists_map_eq_of_map_eq_comp_X_add_C {p : F[X]} {q : L[X]} {β : L}
    (hp : (p.natDegree : F) ≠ 0) (hnext : q.nextCoeff = 0) (h : p.map φ = q.comp (X + C β)) :
    ∃ b, φ b = β := by
  rw [← taylor_apply] at h
  have hdeg : p.natDegree = q.natDegree := by rw [← natDegree_map φ, h, natDegree_taylor]
  have hlc : φ p.leadingCoeff = q.leadingCoeff := by
    rw [← leadingCoeff_map, h, leadingCoeff_taylor]
  have hnc : φ p.nextCoeff = φ (p.natDegree * p.leadingCoeff) * β := by
    rw [← nextCoeff_map φ.injective, h, nextCoeff_taylor, hnext, zero_add, map_mul, map_natCast,
      hlc, hdeg]
  have hp0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp)
  refine ⟨p.nextCoeff / (p.natDegree * p.leadingCoeff), ?_⟩
  rw [map_div₀, hnc, mul_div_cancel_left₀ _ ((_root_.map_ne_zero φ).mpr (mul_ne_zero hp hp0))]

/-- **Inner translations descend through an outer polynomial**: if the image of `p` over `L` is
`w ∘ q ∘ (X + β)`, where `q` has degree at least two and its coefficient below the leading one
vanishes, and `deg p` is nonzero in `F`, then `β` comes from `F`. For `q = X` this fails: with
`w = X - β` the composite is `X`, for every `β`. -/
theorem exists_map_eq_of_map_eq_comp_comp_X_add_C {p : F[X]} {w q : L[X]} {β : L}
    (hp : (p.natDegree : F) ≠ 0) (hq : 2 ≤ q.natDegree) (hnext : q.nextCoeff = 0)
    (h : p.map φ = w.comp (q.comp (X + C β))) : ∃ b, φ b = β := by
  rw [← comp_assoc] at h
  exact exists_map_eq_of_map_eq_comp_X_add_C hp (by rw [nextCoeff_comp _ hq, hnext, mul_zero]) h

end Polynomial
