/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Quaternionic parity

A quaternionic structure is a conjugate-linear endomorphism whose square is minus the identity.
On a finite-dimensional cohomology group, such a structure forces even dimension if no scalar
times its conjugate equals minus one. The proof uses the determinant formula for conjugation by
a basis involution. The argument follows the linear case
`Module.End.even_finrank_of_mul_self_eq_neg_one` in
`TauCeti/LinearAlgebra/Determinant/Basic.lean`.

## Main results

* `LinearMap.even_finrank_of_conjLinear_sq_eq_neg`: the finrank is even under these hypotheses.
  In infinite dimension, the finrank is zero by convention.
-/

public section

namespace LinearMap

/-- A conjugate-linear endomorphism squaring to minus the identity forces even finrank when
no scalar times its conjugate equals minus one. -/
theorem even_finrank_of_conjLinear_sq_eq_neg {K V : Type*} [Field K] [StarRing K]
    [AddCommGroup V] [Module K V] (J : V →ₛₗ[starRingEnd K] V)
    (hJ : ∀ x, J (J x) = -x) (hK : ∀ z : K, z * star z ≠ -1) :
    Even (Module.finrank K V) := by
  classical
  by_cases hfinite : Module.Finite K V
  · let _ : Module.Finite K V := hfinite
    rcases Nat.even_or_odd (Module.finrank K V) with he | ho
    · exact he
    let b := Module.finBasis K V
    let κ := b.coordConj.toLinearMap
    let f : V →ₗ[K] V := J.comp κ
    let g : V →ₗ[K] V := κ ∘ₛₗ f ∘ₛₗ κ
    have hfg : f * g = -1 := by
      apply LinearMap.ext
      intro x
      simp only [mul_apply_eq_comp, f, g, κ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        b.coordConj_coordConj, hJ, LinearMap.neg_apply, one_apply_eq_self]
    have hg : g.det = star f.det := b.det_coordConj_comp_comp_coordConj f
    have hdet : LinearMap.det (-1 : V →ₗ[K] V) = (-1 : K) ^ Module.finrank K V := by
      simpa using LinearMap.det_smul (-1 : K) (1 : V →ₗ[K] V)
    have hd : f.det * star f.det = -1 := by
      rw [← hg, ← map_mul (LinearMap.det : (V →ₗ[K] V) →* K) f g, hfg, hdet,
        ho.neg_one_pow]
    exact (hK f.det hd).elim
  · rw [Module.finrank_of_not_finite hfinite]
    exact Even.zero

end LinearMap
