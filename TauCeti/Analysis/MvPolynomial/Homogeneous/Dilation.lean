/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Dilations of a multivariate polynomial

Let `P` be a multivariate polynomial over a normed field `𝕜` of total degree at most `m`. Along
the dilations `r • w` of a point `w`, the top component dominates:
`P(r • w) / r ^ m → P_m(w)` as `r → ∞`, where `P_m = homogeneousComponent m P`
(`MvPolynomial.tendsto_eval_smul_div_pow`). Indeed `r ↦ P(r • w)` is a polynomial of degree at
most `m` whose `k`-th coefficient is `P_k(w)`, so `P(r • w) / r ^ m` is its reflection in degree
`m` evaluated at `r⁻¹`, which tends to `P_m(w)` as `r⁻¹ → 0`.
-/

public section

open Filter Topology Bornology

namespace MvPolynomial

variable {ι 𝕜 : Type*} [NormedField 𝕜]

/-- If `P` has total degree at most `m`, then `P(r • w) / r ^ m` tends to the degree-`m`
component `P_m(w)` as `r → ∞`. -/
theorem tendsto_eval_smul_div_pow {P : MvPolynomial ι 𝕜} {m : ℕ} (hm : P.totalDegree ≤ m)
    (w : ι → 𝕜) :
    Tendsto (fun r : 𝕜 ↦ eval (r • w) P / r ^ m) (cobounded 𝕜)
      (𝓝 (eval w (homogeneousComponent m P))) := by
  -- `R(r) = P(r • w)` has coefficients `P_k(w)`; its reflection `S` in degree `m` satisfies
  -- `S(r⁻¹) = P(r • w) / r ^ m` and `S(0) = P_m(w)`.
  set R := aeval (fun i ↦ Polynomial.C (w i) * Polynomial.X) P
  have hR : R.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by
    simp [R, homogeneousComponent_eq_zero k P (hm.trans_lt (by exact_mod_cast hk))]
  set S := Polynomial.reflect m R
  have hS0 : S.eval 0 = eval w (homogeneousComponent m P) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, coeff_aeval_C_mul_X]
  have hSr : ∀ᶠ r : 𝕜 in cobounded 𝕜, S.eval r⁻¹ = eval (r • w) P / r ^ m := by
    filter_upwards [eventually_ne_cobounded 0] with r hr
    let : Invertible r := invertibleOfNonzero hr
    have := Polynomial.eval₂_reflect_mul_pow (RingHom.id 𝕜) r m R hR
    rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, eval_aeval_C_mul_X] at this
    rw [← this, mul_div_cancel_right₀ _ (pow_ne_zero m hr)]
  rw [← hS0]
  exact ((S.continuous.tendsto 0).comp tendsto_inv₀_cobounded).congr' hSr

end MvPolynomial
