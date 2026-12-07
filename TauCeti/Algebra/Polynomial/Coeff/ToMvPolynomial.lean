/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Coefficient vectors under variable embeddings

The embedding `Polynomial.toMvPolynomial i` reindexes the native coefficient vector
by sending an exponent `n` to the multivariate exponent `Finsupp.single i n`.
This description lets coefficient constructions commute with placement in one coordinate.
In particular, the partial degree of the placed polynomial in `Xᵢ` is its natural degree, and
for every monomial order its leading exponent is `Finsupp.single i p.natDegree` with leading
coefficient `p.leadingCoeff` (`MonomialOrder.degree_toMvPolynomial`,
`MonomialOrder.leadingCoeff_toMvPolynomial`).
-/

public section

namespace Polynomial

variable {R σ : Type*} [CommSemiring R]

/-- Placement in one coordinate reindexes the native coefficient vector by the
corresponding single-coordinate exponent embedding. -/
theorem coeff_toMvPolynomial_eq_embDomain (p : Polynomial R) (i : σ) :
    AddMonoidAlgebra.coeff (p.toMvPolynomial i) =
      p.coeff.embDomain ⟨Finsupp.single i, Finsupp.single_injective i⟩ := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [_root_.map_add, AddMonoidAlgebra.coeff_add, Finsupp.embDomain_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.coeff_monomial, Finsupp.embDomain_single]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.C_mul_X_pow_eq_monomial,
      ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single]

/-- Placement in the coordinate `Xᵢ` turns the natural degree into the partial degree in `Xᵢ`. -/
@[simp]
theorem degreeOf_toMvPolynomial (p : Polynomial R) (i : σ) :
    (p.toMvPolynomial i).degreeOf i = p.natDegree := by
  -- The exponents of the placed polynomial are the `Finsupp.single i n` with `n ∈ p.support`.
  rw [MvPolynomial.degreeOf_eq_sup, ← MvPolynomial.finsupp_support_eq_support,
    coeff_toMvPolynomial_eq_embDomain, Finsupp.support_embDomain, Finset.sup_map]
  -- Their `i`-th entries are the exponents `n`, whose supremum is the natural degree.
  rw [← supDegree_eq_natDegree, AddMonoidAlgebra.supDegree]
  exact Finset.sup_congr rfl fun _ _ ↦ Finsupp.single_eq_same

/-- The coefficient of `Xᵢ ^ n` in the placed polynomial is the `n`-th coefficient. -/
@[simp]
theorem coeff_single_toMvPolynomial (p : Polynomial R) (i : σ) (n : ℕ) :
    (p.toMvPolynomial i).coeff (Finsupp.single i n) = p.coeff n := by
  rw [coeff_toMvPolynomial_eq_embDomain]
  exact Finsupp.embDomain_apply_self _ _ _

/-- The exponents of the placed polynomial are the `Finsupp.single i n` with `n` an exponent of
`p`. -/
theorem support_toMvPolynomial (p : Polynomial R) (i : σ) :
    (p.toMvPolynomial i).support =
      p.support.map ⟨Finsupp.single i, Finsupp.single_injective i⟩ := by
  rw [← MvPolynomial.finsupp_support_eq_support, coeff_toMvPolynomial_eq_embDomain,
    Finsupp.support_embDomain]
  rfl

end Polynomial

namespace MonomialOrder

variable {R σ : Type*} [CommSemiring R] (m : MonomialOrder σ)

/-- For every monomial order, the leading exponent of a polynomial placed in the coordinate `Xᵢ`
is `Xᵢ ^ p.natDegree`. -/
@[simp]
theorem degree_toMvPolynomial (p : Polynomial R) (i : σ) :
    m.degree (p.toMvPolynomial i) = Finsupp.single i p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  apply m.toSyn.injective
  refine le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree ?_)
  · rw [Polynomial.support_toMvPolynomial, Finset.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    -- `Xᵢ ^ natDegree p = Xᵢ ^ e * Xᵢ ^ (natDegree p - e)` lies above `Xᵢ ^ e`.
    have hsplit : Finsupp.single i p.natDegree =
        Finsupp.single i e + Finsupp.single i (p.natDegree - e) := by
      rw [← Finsupp.single_add, Nat.add_sub_cancel' (Polynomial.le_natDegree_of_mem_supp e he)]
    rw [hsplit, map_add]
    exact m.le_add_right _ _
  · rw [MvPolynomial.mem_support_iff, Polynomial.coeff_single_toMvPolynomial]
    exact Polynomial.leadingCoeff_ne_zero.2 hp

/-- For every monomial order, the leading coefficient of a polynomial placed in the coordinate
`Xᵢ` is its leading coefficient. -/
@[simp]
theorem leadingCoeff_toMvPolynomial (p : Polynomial R) (i : σ) :
    m.leadingCoeff (p.toMvPolynomial i) = p.leadingCoeff := by
  rw [leadingCoeff, degree_toMvPolynomial, Polynomial.coeff_single_toMvPolynomial,
    Polynomial.leadingCoeff]

/-- A monic polynomial placed in the coordinate `Xᵢ` is monic for every monomial order. -/
theorem monic_toMvPolynomial {p : Polynomial R} (hp : p.Monic) (i : σ) :
    m.Monic (p.toMvPolynomial i) :=
  (m.leadingCoeff_toMvPolynomial p i).trans hp

end MonomialOrder
