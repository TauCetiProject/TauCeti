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

open PolynomialJet

variable {ι β R : Type*} [CommRing R]

variable [Fintype ι] [DecidableEq ι]

/-- The potential equations of a polynomial electromagnetic density admit a normal
form at each finite jet stage of order at least two. -/
theorem exists_isProlongation_euler_of_mem_fieldStrengthAlgebra {L : PolynomialJet R ι (ι ⊕ β)}
    (hL : L ∈ fieldStrengthAlgebra R ι β) (t : ι) (q : ℕ) :
    ∃ (C : CoefficientIndex ι q → Coefficients ι Unit (Other t Unit Empty)
        (stage R ι (ι ⊕ β) (2 + q)))
      (v : Slot ι Unit (Other t Unit Empty) q → stage R ι (ι ⊕ β) (2 + q)),
      IsProlongation totalDeriv commute_totalDeriv (divergenceCoefficients t 0 0)
        (column t (fun i (_ : Unit) ↦ euler (.inl i) L) 0)
        (stage R ι (ι ⊕ β) (2 + q)).val.toRingHom C v ∧
      ∀ s, ¬Independent t s → normalForm t q C v s = 0 := by
  have hstage : L ∈ stage R ι (ι ⊕ β) 1 := fieldStrengthAlgebra_le_stage_one hL
  have he (i : ι) : euler (.inl i) L ∈ stage R ι (ι ⊕ β) 2 := by
    simpa only [Nat.mul_one] using euler_mem_stage (.inl i) hstage
  refine exists_isProlongation_of_sum_eq_zero t totalDeriv commute_totalDeriv
    (stage R ι (ι ⊕ β)) (fun i {_} {_} h ↦ totalDeriv_mem_stage i h) stage_mono
    2 q (fun i ↦ euler (.inl i) L) he ?_
  simpa only [linearizationTranspose_one] using sum_totalDeriv_linearizationTranspose hL 1

end TauCeti.Noether
