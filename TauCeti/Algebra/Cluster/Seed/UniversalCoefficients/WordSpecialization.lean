/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.LaurentCoord

import TauCeti.Algebra.Cluster.Seed.Laurent.Word

/-!
# Specialization of universal Laurent coordinates

Coefficientwise specialization gives Laurent polynomials over the target coefficient ring.
Evaluating them in the target seed's initial chart recovers its coordinates along any admitted
mutation word.

## References

* S. Fomin and A. Zelevinsky, [*Cluster algebras IV:
  Coefficients*](https://arxiv.org/abs/math/0602259), §2, for specializing universal
  expressions in the exchange coefficients.
* L. Chekhov and M. Shapiro, [*Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*](https://arxiv.org/abs/1111.3963), §2, and
  T. Nakanishi, [*Structure of seeds in generalized cluster
  algebras*](https://arxiv.org/abs/1409.5967), §2, for the polynomial mutation rules.
* The cleared exchange step and word induction follow
  `specializeOneChart_exchangeElement_step` and `specializeOneChart_isMutationWord_coords`
  in `TauCeti.Algebra.Cluster.Seed.Specialization.Quantum`.
-/

public section

noncomputable section

namespace TauCeti.Seed

open LaurentRing UniversalCoefficientRing

section WordSpecialization

/-- Specializing the coefficients of a universal Laurent coordinate gives a Laurent polynomial
over the target ring. Evaluating it in the target seed's initial chart gives the coordinate
reached along the admitted mutation word. -/
theorem IsMutationWord.laurentChart_mapRingHom_laurentCoordOf
    {I K B C : Type*} [CommRing C] [Semiring B] [Algebra C B] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} {s t : Seed (CoefficientSystem.trivial C) row 1 B}
    (r : K → ℕ) (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    {w : List K} (h : s.IsMutationWord w t) (i : I) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
      (laurentCoordOf s.state r hdeg w i)) =
      (t.chart.monomial (Finsupp.single i 1) : B) := by
  let s₀ := seedOf s.state r hdeg
  have hscalar : (specialize s.state.polynomial hdeg).toMonoidWithZeroHom.comp
      (CoefficientSystem.trivial _).toScalar =
      (CoefficientSystem.trivial C).toScalar.comp
        (specialize s.state.polynomial hdeg).toMonoidWithZeroHom := by
    simp [CoefficientSystem.trivial_toScalar]
  have hw₀ : s₀.IsMutationWord w
      (isTotal_admissible.mutationWord
        ⟨s₀, admissible_seed s.state.exchange _ _⟩ w).val :=
    isTotal_admissible.isMutationWord_mutationWord
      ⟨s₀, admissible_seed s.state.exchange _ _⟩ w
  exact hw₀.laurentChart_mapRingHom_coordinate (specialize s.state.polynomial hdeg)
    (specialize s.state.polynomial hdeg).toMonoidWithZeroHom hscalar
    (fun hw' ht' ↦ by
      rw [hw'.state_eq, ht'.state_eq, seed_state, ExchangeData.map_mutationWord_trivial,
        map_exchangeData_specialize])
    (fun w' _ _ j ↦ laurentCoordOf s.state r hdeg w' j)
    (fun _ _ hw' j ↦ laurentChart_laurentCoord_of_isMutationWord _ _ _ _ hw' j) h i

end WordSpecialization

end TauCeti.Seed
