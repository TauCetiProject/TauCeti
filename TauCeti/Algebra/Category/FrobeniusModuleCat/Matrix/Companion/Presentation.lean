/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Companion.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Presentation

/-!
# Cyclic presentations of companion systems

The first standard basis vector of a companion system of size `n + 1` has the defining monic
skew polynomial of degree `n + 1` with unit constant coefficient as its cyclic operator.
-/

public section

open Module Multiplicative TauCeti.FrobeniusModuleCat

namespace TauCeti.MatrixDifferenceSystem

variable {K : Type*} [CommRing K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "shift" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))

/-- The cyclic operator of the first basis vector of a companion system of size `n + 1` is the
defining monic skew polynomial of degree `n + 1` with unit constant coefficient. -/
theorem cyclicOperator_isCyclicVector_ofCompanion {p : SkewPolynomial K} {n : ℕ}
    (hmonic : p.coeff (n + 1) = 1) (hdeg : ∀ j, n + 1 < j → p.coeff j = 0)
    (h₀ : IsUnit (p.coeff 0)) :
    cyclicOperator (isCyclicVector_ofCompanion (σ := (shift : K →+* K)) (n := n) p h₀) = p := by
  let M := (ofCompanion p n (shift : K →+* K) h₀).toFrobeniusModule
  have hcyc : IsCyclicVector K M.frobenius.toAddMonoidHom (n + 1)
      (Pi.basisFun K (Fin (n + 1)) 0) := isCyclicVector_ofCompanion p h₀
  have hsum : M.frobenius^[n + 1] (Pi.basisFun K (Fin (n + 1)) 0) =
      ∑ i : Fin (n + 1), -p.coeff i • hcyc.basis i := by
    refine (ofCompanion_iterate_succ p h₀).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (-p.coeff i • ·) <| by
      have hb : M.frobenius^[i.val] (Pi.basisFun K (Fin (n + 1)) 0) = hcyc.basis i := by
        rw [← LinearMap.toAddMonoidHom_coe M.frobenius]
        exact (hcyc.basis_apply i).symm
      exact (ofCompanion_iterate_basis p h₀ i).symm.trans hb
  refine SkewPolynomial.ext fun j ↦ ?_
  rw [coeff_cyclicOperator hcyc j]
  by_cases hj : j < n + 1
  · rw [dite_eq_left hj, hsum, Basis.repr_sum_self, neg_neg]
  · rw [dite_eq_right hj]
    by_cases heq : j = n + 1
    · rw [ite_eq_left heq, heq, hmonic]
    · rw [ite_eq_right heq, hdeg j (by omega)]

end TauCeti.MatrixDifferenceSystem
