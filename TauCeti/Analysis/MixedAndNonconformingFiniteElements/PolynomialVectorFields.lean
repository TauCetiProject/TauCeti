/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Polynomial vector fields

`TauCeti.polyFieldsDegLE` uses `MvPolynomial.restrictTotalDegree` to bound the degree of
each component. The divergence `TauCeti.polyDiv` sums the diagonal partial derivatives.
For the field `TauCeti.xMul` obtained by multiplying each coordinate by a common homogeneous
polynomial, `MvPolynomial.IsHomogeneous.polyDiv_xMul` follows from
`MvPolynomial.IsHomogeneous.sum_X_mul_pderiv` and the product rule.
-/

public section

namespace TauCeti

open MvPolynomial

/-- The submodule of polynomial vector fields whose components have total degree at most `k`. -/
noncomputable def polyFieldsDegLE (σ R : Type*) [CommSemiring R] (k : ℕ) :
    Submodule R (σ → MvPolynomial σ R) :=
  Submodule.pi Set.univ fun _ ↦ MvPolynomial.restrictTotalDegree σ R k

variable {σ R : Type*} [CommSemiring R]

/-- Membership in `polyFieldsDegLE` is the total-degree bound in every component. -/
@[simp] theorem mem_polyFieldsDegLE {v : σ → MvPolynomial σ R} {k : ℕ} :
    v ∈ polyFieldsDegLE σ R k ↔ ∀ i, (v i).totalDegree ≤ k := by
  rw [polyFieldsDegLE, Submodule.mem_pi]
  simp only [Set.mem_univ, mem_restrictTotalDegree, true_implies]

/-- The divergence of a polynomial vector field, the sum of its diagonal partial derivatives. -/
noncomputable def polyDiv [Fintype σ] : (σ → MvPolynomial σ R) →ₗ[R] MvPolynomial σ R :=
  ∑ i : σ, (pderiv i).toLinearMap ∘ₗ LinearMap.proj i

/-- Send a polynomial `q` to the vector field whose `i`-th component is `X i * q`. -/
noncomputable def xMul : MvPolynomial σ R →ₗ[R] (σ → MvPolynomial σ R) :=
  LinearMap.pi fun i ↦ LinearMap.mulLeft R (X i)

/-- The divergence of `v` is the sum of the derivatives of `v i` with respect to `i`. -/
@[simp] theorem polyDiv_apply [Fintype σ] (v : σ → MvPolynomial σ R) :
    polyDiv v = ∑ i : σ, pderiv i (v i) := by
  rw [polyDiv, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Derivation.coeFn_coe]

/-- The `i`-th component of `xMul q` is `X i * q`. -/
@[simp] theorem _root_.MvPolynomial.xMul_apply (q : MvPolynomial σ R) (i : σ) :
    xMul q i = X i * q := by
  rw [xMul, LinearMap.pi_apply, LinearMap.mulLeft_apply]

/-- For a homogeneous polynomial `q` of degree `k`, the divergence of `xMul q` is
`(k + Fintype.card σ) • q` (Ern–Guermond, *Finite Elements I*, Lemma 14.3). -/
theorem _root_.MvPolynomial.IsHomogeneous.polyDiv_xMul [Fintype σ] {q : MvPolynomial σ R} {k : ℕ}
    (hq : q.IsHomogeneous k) : polyDiv (xMul q) = (k + Fintype.card σ) • q := by
  have hdiv : polyDiv (xMul q) = (∑ _ : σ, q) + ∑ i : σ, X i * pderiv i q := by
    simp only [polyDiv_apply, xMul_apply, pderiv_mul, pderiv_X_self, one_mul,
      Finset.sum_add_distrib]
  have hconst : (∑ _ : σ, q) = Fintype.card σ • q := by
    rw [Finset.sum_const, Finset.card_univ]
  rw [hdiv, hconst, hq.sum_X_mul_pderiv, add_comm, add_nsmul]

end TauCeti
