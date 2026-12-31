/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.Variables

/-!
# Coefficient vectors under variable embeddings

The embedding `Polynomial.toMvPolynomial i` reindexes the native coefficient vector
by sending an exponent `n` to the multivariate exponent `Finsupp.single i n`.
This description lets coefficient constructions commute with placement in one coordinate.
In particular, the partial degree in `Xᵢ` and the total degree of the placed polynomial are its
natural degree, and its exponents are the `Finsupp.single i n` with `n` an exponent of `p`
(`Polynomial.mem_support_toMvPolynomial`). The rewrite `Polynomial.aeval_X_eq_toMvPolynomial`
turns evaluation at a variable `Xᵢ` into this placement, and an algebra homomorphism sends the
placed polynomial to the value of `p` at the image of `Xᵢ` (`Polynomial.algHom_toMvPolynomial`).
-/

public section

namespace Polynomial

variable {R σ : Type*} [CommSemiring R]

/-- Evaluating a polynomial at the variable `Xᵢ` places it in the coordinate `Xᵢ`. -/
theorem aeval_X_eq_toMvPolynomial (p : Polynomial R) (i : σ) :
    aeval (MvPolynomial.X i) p = p.toMvPolynomial i :=
  rfl

/-- Evaluation with the coefficient inclusion at `Xᵢ` places a polynomial in coordinate `i`. -/
theorem eval₂_C_X_eq_toMvPolynomial (p : Polynomial R) (i : σ) :
    p.eval₂ MvPolynomial.C (MvPolynomial.X i) = p.toMvPolynomial i := by
  rw [← MvPolynomial.algebraMap_eq, ← aeval_def, aeval_X_eq_toMvPolynomial]

/-- An algebra homomorphism out of a multivariate polynomial ring sends a polynomial placed in the
coordinate `Xᵢ` to its value at the image of `Xᵢ`. -/
theorem algHom_toMvPolynomial {A F : Type*} [Semiring A] [Algebra R A]
    [FunLike F (MvPolynomial σ R) A] [AlgHomClass F R (MvPolynomial σ R) A] (φ : F)
    (p : Polynomial R) (i : σ) : φ (p.toMvPolynomial i) = aeval (φ (MvPolynomial.X i)) p := by
  rw [← aeval_X_eq_toMvPolynomial]
  exact (aeval_algHom_apply φ _ p).symm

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
theorem coeff_toMvPolynomial_single (p : Polynomial R) (i : σ) (n : ℕ) :
    (p.toMvPolynomial i).coeff (Finsupp.single i n) = p.coeff n := by
  rw [coeff_toMvPolynomial_eq_embDomain]
  exact Finsupp.embDomain_apply_self _ _ _

/-- The exponents of the placed polynomial are the `Finsupp.single i n` with `n` an exponent of
`p`. -/
theorem support_toMvPolynomial (p : Polynomial R) (i : σ) :
    (p.toMvPolynomial i).support =
      p.support.map ⟨Finsupp.single i, Finsupp.single_injective i⟩ := by
  rw [← MvPolynomial.finsupp_support_eq_support, coeff_toMvPolynomial_eq_embDomain,
    Finsupp.support_embDomain, Polynomial.support]

/-- An exponent of the placed polynomial is `Finsupp.single i e` for an exponent `e` of `p`. -/
theorem mem_support_toMvPolynomial {p : Polynomial R} {i : σ} {c : σ →₀ ℕ} :
    c ∈ (p.toMvPolynomial i).support ↔ ∃ e ∈ p.support, Finsupp.single i e = c := by
  simp only [support_toMvPolynomial, Finset.mem_map, Function.Embedding.coeFn_mk]

/-- Placement in the coordinate `Xᵢ` turns the natural degree into the total degree. -/
@[simp]
theorem totalDegree_toMvPolynomial (p : Polynomial R) (i : σ) :
    (p.toMvPolynomial i).totalDegree = p.natDegree := by
  refine le_antisymm (Finset.sup_le fun s hs ↦ ?_)
    ((degreeOf_toMvPolynomial p i).symm.trans_le (MvPolynomial.degreeOf_le_totalDegree _ _))
  obtain ⟨e, he, rfl⟩ := mem_support_toMvPolynomial.1 hs
  simpa using le_natDegree_of_mem_supp e he

/-- For `i ≠ j` and `c ≠ 0`, the total degree of `c Xᵢ + p(Xⱼ)` is the larger of `1` and the degree
of `p`. -/
theorem totalDegree_C_mul_X_add_toMvPolynomial {i j : σ} (hij : i ≠ j) {c : R} (hc : c ≠ 0)
    (p : Polynomial R) :
    (MvPolynomial.C c * MvPolynomial.X i + p.toMvPolynomial j).totalDegree =
      max 1 p.natDegree := by
  classical
  have : Nontrivial R := ⟨⟨c, 0, hc⟩⟩
  have hvars : (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial σ R).vars ⊆ {i} := by
    refine (MvPolynomial.vars_mul _ _).trans ?_
    rw [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X]
  have hdisj : Disjoint (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial σ R).vars
      (p.toMvPolynomial j).vars :=
    Finset.disjoint_left.2 fun k hk hk' ↦
      hij ((Finset.mem_singleton.1 (hvars hk)).symm.trans
        (Finset.mem_singleton.1 (p.vars_toMvPolynomial_subset j hk')))
  have hdeg : (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial σ R).totalDegree = 1 := by
    refine (MvPolynomial.isHomogeneous_C_mul_X c i).totalDegree ?_
    rw [Ne, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.monomial_eq_zero]
    exact hc
  rw [MvPolynomial.totalDegree_add_of_disjoint_vars hdisj, hdeg, totalDegree_toMvPolynomial]

end Polynomial
