/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Grading
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Grading

/-!
# Homogeneous polynomial exchanges

If a degree map vanishes on the divided exchange columns, every summand of a polynomial
exchange has the degree assigned to the new coordinate by matrix mutation. Therefore the
new coordinate is homogeneous in the old chart, with respect to the grading of the based
torus by the exponent degree map. Scalars have degree zero.

This calculation applies to classical and quantum charts and uses the same degree transport
as the principal g-vector recurrence. In the binomial case it is the one-step homogeneity
calculation of Fomin and Zelevinsky, *Cluster algebras IV: Coefficients*, §6.
-/

public section

namespace TauCeti.Seed

open Finset

variable {𝕂 R I K B H : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Semiring B]
  [Algebra R B] [Fintype I] [DecidableEq I] [AddCommGroup H]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- All exchange exponents have the degree of the new mutable coordinate when the
degree map annihilates the divided exchange column. -/
theorem apply_exchangeExponent_eq_degreeMutation (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (k : K)
    (hg : g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)) = 0)
    {l : ℕ} (hl : l ≤ (s.state.polynomial k).degree) :
    g (s.state.exchangeExponent k l) =
      s.state.exchange.degreeMutation k g (Finsupp.single (row k) 1) := by
  rw [s.state.exchangeExponent_eq_matrixMutationLeft_col_add k hl, map_add, map_smul,
    hg, smul_zero, add_zero, s.state.exchange.degreeMutation_single]

/-- The exchange element lies in the image of the homogeneous component of the old
torus having the new coordinate's degree. -/
theorem exchangeElement_mem_map_gradeByAddHom (s : Seed c row u B)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (k : K)
    (hg : g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)) = 0) :
    s.exchangeElement k ∈
      (TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutation k g (Finsupp.single (row k) 1))).map
          s.chart.eval.toLinearMap := by
  rw [s.exchangeElement_eq_eval]
  refine Submodule.mem_map_of_mem ?_
  apply Submodule.sum_mem
  intro l hl
  have hd := s.apply_exchangeExponent_eq_degreeMutation g k hg
    (Nat.lt_succ_iff.mp (mem_range.mp hl))
  rw [← hd, QuantumTorus.monomial_def, TwistedMonoidAlgebra.gradeByAddHom_eq]
  exact TwistedMonoidAlgebra.smul_of_mem_gradeBy _ _ _

variable [DecidableEq K] {s t : Seed c row u B} {k : K}

/-- The transported degree map kills all divided columns in the mutated seed. -/
theorem IsMutation.degreeMutation_dividedColumn_eq_zero (h : s.IsMutation k t)
    (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : ∀ j, g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn j)) = 0)
    (j : K) :
    s.state.exchange.degreeMutation k g (Finsupp.equivFunOnFinite.symm (t.state.dividedColumn j)) =
      0 := by
  have hd (j : K) : s.state.dividedColumn j =
      fun i ↦ s.state.exchange.matrix i j / (s.state.polynomial j).degree :=
    funext (s.state.dividedColumn_def j)
  simp_rw [hd] at hg
  have ht : (s.state.mutation c k).dividedColumn j = fun i ↦
      (s.state.exchange.mutation k).matrix i j / (s.state.polynomial j).degree := by
    funext i
    rw [ExchangeData.dividedColumn_def, ExchangeData.mutation_exchange,
      ExchangeData.mutation_polynomial, ExchangeData.degree_mutatedPolynomial]
  rw [h.state_eq, ht]
  exact s.state.exchange.degreeMutation_dividedColumn_eq_zero k g
    (fun j ↦ (s.state.polynomial j).degree) s.state.degree_pos_int s.state.degree_dvd hg j

/-- Every coordinate of an adjacent seed is homogeneous in the old chart, with
its degree given by transport through the mutation. -/
theorem IsMutation.coordinate_mem_map_gradeByAddHom (h : s.IsMutation k t)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (i : I)
    (hg : g (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k)) = 0) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈
      (TwistedMonoidAlgebra.gradeByAddHom R (I →₀ ℤ) (QuantumTorus.factorSet u s.form)
        g.toAddMonoidHom (s.state.exchange.degreeMutation k g (Finsupp.single i 1))).map
          s.chart.eval.toLinearMap := by
  by_cases hi : i = row k
  · subst i
    rw [h.coordinate_eq]
    exact s.exchangeElement_mem_map_gradeByAddHom g k hg
  rw [h.coordinate_eq_of_ne i hi, ExchangeMatrix.degreeMutation_single_of_ne _ _ _ hi,
    ← s.chart.eval_monomial]
  refine Submodule.mem_map_of_mem ?_
  rw [QuantumTorus.monomial_def, TwistedMonoidAlgebra.gradeByAddHom_eq]
  exact TwistedMonoidAlgebra.of_mem_gradeBy _ _

end TauCeti.Seed
