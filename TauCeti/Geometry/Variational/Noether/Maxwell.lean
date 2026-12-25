/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Noether.Divergence
public import TauCeti.Geometry.Variational.PolynomialJet.Maxwell

/-!
# Finite normal form for electromagnetic densities

For a polynomial in base coordinates and field strengths, the transpose of its
linearization on the potential components is divergence-free on every input. At
input one this gives the identity on the Euler equations. The whole column through
order `q` therefore admits elimination over the polynomial jet algebra of order
`2 + q`. This applies to nonlinear polynomials as well as the Maxwell Lagrangian.
No regularity of the remaining equations is asserted.
-/

public section

noncomputable section

namespace TauCeti.Noether

open Finset MvPolynomial PolynomialJet

variable {ι β R : Type*} [CommRing R]

/-- Polynomials in the base variables and the components of the field strength. -/
def fieldStrengthAlgebra (R ι β : Type*) [CommRing R] : Subalgebra R (PolynomialJet R ι (ι ⊕ β)) :=
  Algebra.adjoin R (Set.range (fun i ↦ X (.inl i)) ∪
    Set.range (fun j : ι × ι ↦ fieldStrength j.1 j.2))

theorem fieldStrength_mem (μ ν : ι) :
    fieldStrength μ ν ∈ fieldStrengthAlgebra R ι β :=
  Algebra.subset_adjoin (.inr ⟨(μ, ν), rfl⟩)

/-- The electromagnetic algebra uses only first jets. -/
theorem fieldStrengthAlgebra_le :
    fieldStrengthAlgebra R ι β ≤ stage R ι (ι ⊕ β) 1 := by
  rw [fieldStrengthAlgebra, Algebra.adjoin_le_iff]
  rintro _ (⟨i, rfl⟩ | ⟨⟨μ, ν⟩, rfl⟩)
  · exact X_base_mem_stage _ _
  · change fieldStrength μ ν ∈ stage R ι (ι ⊕ β) 1
    rw [fieldStrength_def]
    exact sub_mem (X_field_mem_stage _ _ _ (by simp)) (X_field_mem_stage _ _ _ (by simp))

variable [Fintype ι]

/-- The transposed linearization of a polynomial in field strengths and base variables
is divergence-free for every input. -/
theorem sum_totalDeriv_transpose {L : PolynomialJet R ι (ι ⊕ β)}
    (hL : L ∈ fieldStrengthAlgebra R ι β) (u : PolynomialJet R ι (ι ⊕ β)) :
    ∑ i, totalDeriv i (linearizationTranspose L (.inl i) u) = 0 := by
  classical
  rw [fieldStrengthAlgebra] at hL
  induction hL using Algebra.adjoin_induction generalizing u with
  | mem l hl =>
    obtain ⟨i, rfl⟩ | ⟨⟨μ, ν⟩, rfl⟩ := hl
    · simp
    · simp only [linearizationTranspose_fieldStrength_inl, map_sub, apply_ite (totalDeriv _),
        map_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      exact sub_eq_zero.mpr (totalDeriv_comm μ ν u)
  | algebraMap r => simp [algebraMap_eq]
  | add l m _ _ hl hm =>
    simp only [linearizationTranspose_add, LinearMap.add_apply, map_add, sum_add_distrib,
      hl, hm, zero_add]
  | mul l m _ _ hl hm =>
    simp only [linearizationTranspose_mul, map_add, sum_add_distrib, hl, hm, zero_add]

/-- The constant matrix in this quadratic density need not be symmetric for membership. -/
theorem maxwellLagrangian_mem [Invertible (2 : R)] (g : Matrix ι ι R) :
    maxwellLagrangian g ∈ fieldStrengthAlgebra R ι β := by
  rw [maxwellLagrangian_def]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun μ _ ↦
    Subalgebra.sum_mem _ fun ν _ ↦ mul_mem (fieldStrength_mem μ ν) ?_) _
  rw [raisedFieldStrength_def]
  exact Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.sum_mem _ fun b _ ↦
    Subalgebra.smul_mem _ (fieldStrength_mem a b) _

variable [DecidableEq ι]

/-- Finite normal form for the potential equations of a polynomial electromagnetic density. -/
theorem electromagnetic_prolongation {L : PolynomialJet R ι (ι ⊕ β)}
    (hL : L ∈ fieldStrengthAlgebra R ι β) (t : ι) (q : ℕ) :
    ∃ (C : (ι → ℕ) → Coefficients ι Unit (Other t Unit Empty) (stage R ι (ι ⊕ β) (2 + q)))
      (v : Slot ι Unit (Other t Unit Empty) q → stage R ι (ι ⊕ β) (2 + q)),
      IsProlongation totalDeriv commute_totalDeriv (divergenceCoefficients t 0 0)
        (column t (fun i (_ : Unit) ↦ euler (.inl i) L) 0)
        (stage R ι (ι ⊕ β) (2 + q)).val.toRingHom C v ∧
      ∀ s, ¬Independent t s → normalForm t q C v s = 0 := by
  apply divergence_prolongation t totalDeriv 0 0 _ _ commute_totalDeriv (stage R ι (ι ⊕ β))
    (fun i {_} {_} h ↦ totalDeriv_mem_stage i h) stage_mono 2 q
  · exact fun _ _ _ ↦ zero_mem _
  · exact fun _ _ ↦ zero_mem _
  · exact fun i _ ↦ euler_mem_stage (.inl i) (fieldStrengthAlgebra_le hL)
  · exact fun _ ↦ zero_mem _
  · intro a
    simpa using congrArg Neg.neg (sum_totalDeriv_transpose hL 1)

end TauCeti.Noether
