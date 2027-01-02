/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Algebra.Order.Field.HalfInteger
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct
import TauCeti.Data.Int.MulPred
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product

/-!
# The product formula and the zeros of Jacobi's theta functions

Jacobi's triple product identity (`TauCeti.hasSum_qTheta_mul_tprod_one_sub_pow`) writes each of
the four theta functions `θ₁(z|τ), …, θ₄(z|τ)` as an elementary factor times the theta product
`θ_Q(w) = (1 - w) ∏_{n ≥ 1} (1 - Qⁿ w) (1 - Qⁿ w⁻¹)` (`TauCeti.qTheta`) and the Euler function
`∏_{n ≥ 1} (1 - Qⁿ)`, where `Q = q² = e^{2iπτ}` and `q = e^{iπτ}`:

  `θ₁(z|τ) = i e^{iπτ/4 - iz} θ_Q(e^{2iz}) ∏ (1 - Qⁿ)`,
  `θ₂(z|τ) = e^{iπτ/4 - iz} θ_Q(-e^{2iz}) ∏ (1 - Qⁿ)`,
  `θ₃(z|τ) = θ_Q(-q e^{2iz}) ∏ (1 - Qⁿ)`,
  `θ₄(z|τ) = θ_Q(q e^{2iz}) ∏ (1 - Qⁿ)`.

For `θ₃` and `θ₄` this is the product formula in Jacobi's form,
`θ₃(z|τ) = ∏_{n ≥ 1} (1 - q^{2n}) (1 + q^{2n-1} e^{2iz}) (1 + q^{2n-1} e^{-2iz})`
(DLMF 20.5.3 with `2 cos 2z = e^{2iz} + e^{-2iz}`), as an unconditionally convergent product.

Since `θ_Q(w)` vanishes exactly at the integral powers of `Q` (`TauCeti.qTheta_eq_zero_iff`) and
the Euler function never vanishes, the zeros of the four functions are the translates of the
lattice `(ℤ + ℤτ)π` by the half periods: for `0 < τ.im`, `θ₁(z|τ) = 0` iff `z = (m + nτ)π`,
`θ₂(z|τ) = 0` iff `z = (m + ½ + nτ)π`, `θ₃(z|τ) = 0` iff `z = (m + ½ + (n + ½)τ)π` and
`θ₄(z|τ) = 0` iff `z = (m + (n + ½)τ)π`, for integers `m` and `n`. In particular the theta
constants `θ₂(0|τ)`, `θ₃(0|τ)`, `θ₄(0|τ)` do not vanish. The derivative of the theta product at
`w = 1` gives `θ₁′(0|τ) = 2 q^{1/4} ∏_{n ≥ 1} (1 - q^{2n})³` with `q^{1/4} = e^{iπτ/4}`
(DLMF 20.4.2 with 20.5.1), which does not vanish either; with the quasi-periodicity of the four
functions, every zero is simple.

These are the facts that make quotients of theta functions, such as the Jacobi elliptic functions
`sn = θ₃(0)θ₁(z)/(θ₂(0)θ₄(z))`, meromorphic functions in lowest terms: the four lattices of zeros
are pairwise disjoint, and the normalizing constants can be divided by.

## Main results

* `TauCeti.jacobiThetaOne_eq_qTheta_mul_tprod`, …, `TauCeti.jacobiThetaFour_eq_qTheta_mul_tprod`:
  the four functions through the theta product.
* `TauCeti.hasProd_jacobiThetaThree`, `TauCeti.hasProd_jacobiThetaFour`: Jacobi's product formula
  for `θ₃` and `θ₄` as `HasProd`.
* `TauCeti.hasProdLocallyUniformlyOn_cos`: locally uniform convergence of the cosine product.
* `TauCeti.jacobiThetaOne_eq_mul_sin_mul_tprod_cos`,
  `TauCeti.jacobiThetaTwo_eq_mul_cos_mul_tprod_cos`,
  `TauCeti.jacobiThetaThree_eq_mul_tprod_cos`, `TauCeti.jacobiThetaFour_eq_mul_tprod_cos`:
  the cosine products of the four theta functions (DLMF 20.5.1–20.5.4), with
  `q^{1/4} = e^{iπτ/4}`.
* `TauCeti.jacobiThetaOne_eq_zero_iff`, …, `TauCeti.jacobiThetaFour_eq_zero_iff`: the zeros.
* `TauCeti.jacobiThetaFour_ne_zero_of_abs_im_lt`: `θ₄(z|τ) ≠ 0` in the strip
  `|Im z| < π Im τ / 2`.
* `TauCeti.jacobiThetaTwo_zero_ne_zero`, `TauCeti.jacobiThetaThree_zero_ne_zero`,
  `TauCeti.jacobiThetaFour_zero_ne_zero`: the theta constants do not vanish.
* `TauCeti.jacobiThetaTwo_zero_eq_mul_tprod`, `TauCeti.jacobiThetaFour_zero_eq_tprod`: the
  products for `θ₂(0|τ)` and `θ₄(0|τ)`; the one for `θ₃(0|τ) = jacobiTheta τ` is
  `TauCeti.jacobiTheta_eq_tprod`.
* `TauCeti.hasDerivAt_jacobiThetaOne_zero`, `TauCeti.deriv_jacobiThetaOne_zero_ne_zero`:
  `θ₁′(0|τ) = 2 e^{iπτ/4} ∏_{n ≥ 1} (1 - q^{2n})³ ≠ 0`.
* `TauCeti.deriv_jacobiThetaOne_zero`: Jacobi’s identity `θ₁′(0|τ) = θ₂(0|τ) θ₃(0|τ) θ₄(0|τ)`.
* `TauCeti.deriv_jacobiThetaOne_ne_zero_of_eq_zero`, …,
  `TauCeti.deriv_jacobiThetaFour_ne_zero_of_eq_zero`: every zero of the four functions is simple.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§21.12 and 21.3,
  pp. 465–470.
* K. Chandrasekharan, *Elliptic Functions*, Grundlehren 281, Springer, 1985, Ch. V, Thm. 6, p. 69,
  and (3.13), p. 66.
* E. M. Stein, R. Shakarchi, *Complex Analysis*, Ch. 10, Thm. 1.3.
* NIST *Digital Library of Mathematical Functions*, §§20.2(iv), 20.4 and 20.5(i).

The cosine-product proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Theta/Products/InfiniteProducts.lean` and
`DLMF/Theta/Products/LogDerivativesAndDoubleProducts.lean`.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti

/-! ### The theta functions through the theta product -/

/-- The triple product identity for the series `∑_{k ∈ ℤ} q^{k²} e^{kx}`, `q = e^{iπτ}`. -/
private theorem hasSum_cexp_mul_sq_add_mul (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun k : ℤ ↦ cexp (π * I * τ * k ^ 2 + k * x))
      (qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ + x)) *
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) := by
  refine (hasSum_qTheta_mul_tprod_one_sub_pow
    (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ)
    (neg_ne_zero.2 (exp_ne_zero _))).congr_fun fun k ↦ ?_
  have hm : (2 : ℂ) * ((k * (k - 1) / 2 : ℤ) : ℂ) = k * (k - 1) := by
    exact_mod_cast Int.two_mul_mul_sub_one_ediv_two k
  have hneg : -cexp (π * I * τ + x) = cexp (π * I * τ + x + π * I) := by
    rw [exp_add _ (π * I), exp_pi_mul_I, mul_neg_one]
  rw [hneg, neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_intCast_mul, ← exp_intCast_mul,
    ← exp_add, ← exp_add, exp_eq_exp_iff_exists_int]
  exact ⟨-k, by push_cast; linear_combination (-(π * I * τ)) * hm⟩

/-- **Jacobi's triple product for `θ₃`**: for `0 < τ.im`, with `q = e^{iπτ}` and `Q = q²`,
`θ₃(z|τ) = θ_Q(-q e^{2iz}) ∏_{n ≥ 1} (1 - Qⁿ)`, where `θ_Q` is the theta product
`TauCeti.qTheta`. -/
theorem jacobiThetaThree_eq_qTheta_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaThree z τ = qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ + 2 * I * z)) *
      ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) :=
  (hasSum_int_jacobiThetaThree z hτ).unique <|
    (hasSum_cexp_mul_sq_add_mul (2 * I * z) hτ).congr_fun fun k ↦ by
      rw [← exp_add]
      ring_nf

/-- **Jacobi's triple product for `θ₄`**: for `0 < τ.im`, with `q = e^{iπτ}` and `Q = q²`,
`θ₄(z|τ) = θ_Q(q e^{2iz}) ∏_{n ≥ 1} (1 - Qⁿ)`, where `θ_Q` is the theta product
`TauCeti.qTheta`. -/
theorem jacobiThetaFour_eq_qTheta_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaFour z τ = qTheta (cexp (2 * π * I * τ)) (cexp (π * I * τ + 2 * I * z)) *
      ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  have hw : -cexp (π * I * τ + (2 * I * z + π * I)) = cexp (π * I * τ + 2 * I * z) := by
    rw [← add_assoc, exp_add _ (π * I), exp_pi_mul_I, mul_neg_one, neg_neg]
  refine (hasSum_int_jacobiThetaFour z hτ).unique ?_
  rw [← hw]
  refine (hasSum_cexp_mul_sq_add_mul (2 * I * z + π * I) hτ).congr_fun fun k ↦ ?_
  rw [neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add, ← exp_add]
  ring_nf

/-- **Jacobi's triple product for `θ₂`**: for `0 < τ.im`, with `Q = e^{2iπτ}`,
`θ₂(z|τ) = e^{iπτ/4 - iz} θ_Q(-e^{2iz}) ∏_{n ≥ 1} (1 - Qⁿ)`, where `θ_Q` is the theta product
`TauCeti.qTheta`. -/
theorem jacobiThetaTwo_eq_qTheta_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwo z τ = cexp (π * I * τ / 4 - I * z) *
      qTheta (cexp (2 * π * I * τ)) (-cexp (2 * I * z)) *
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  have h := ((hasSum_cexp_mul_sq_add_mul (π * I * τ + 2 * I * z) hτ).mul_left
    (cexp (π * I * τ / 4 + I * z))).unique <|
      (hasSum_int_jacobiThetaTwo z hτ).congr_fun fun k ↦ by
        rw [← exp_add, ← exp_add]
        ring_nf
  have hw : -cexp (π * I * τ + (π * I * τ + 2 * I * z)) =
      cexp (2 * π * I * τ) * -cexp (2 * I * z) := by
    rw [mul_neg, ← exp_add]
    congr 2
    ring
  rw [hw, qTheta_mul_left hQ (exp_ne_zero _) (neg_ne_zero.2 (exp_ne_zero _)), inv_neg, neg_neg,
    ← exp_neg] at h
  have he : cexp (π * I * τ / 4 - I * z) =
      cexp (π * I * τ / 4 + I * z) * cexp (-(2 * I * z)) := by
    rw [← exp_add]
    ring_nf
  rw [← h, he]
  ring

/-- **Jacobi's triple product for `θ₁`**: for `0 < τ.im`, with `Q = e^{2iπτ}`,
`θ₁(z|τ) = i e^{iπτ/4 - iz} θ_Q(e^{2iz}) ∏_{n ≥ 1} (1 - Qⁿ)`, where `θ_Q` is the theta product
`TauCeti.qTheta`. -/
theorem jacobiThetaOne_eq_qTheta_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaOne z τ = I * cexp (π * I * τ / 4 - I * z) *
      qTheta (cexp (2 * π * I * τ)) (cexp (2 * I * z)) *
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  have h := ((hasSum_cexp_mul_sq_add_mul (π * I * τ + 2 * I * z + π * I) hτ).mul_left
    (cexp (π * I * τ / 4 + I * z))).unique <|
      (hasSum_int_jacobiThetaOne z hτ).congr_fun fun k ↦ by
        rw [neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add, ← exp_add, ← exp_add]
        ring_nf
  have hw : -cexp (π * I * τ + (π * I * τ + 2 * I * z + π * I)) =
      cexp (2 * π * I * τ) * cexp (2 * I * z) := by
    rw [show π * I * τ + (π * I * τ + 2 * I * z + π * I) = 2 * π * I * τ + 2 * I * z + π * I by
      ring, exp_add _ (π * I), exp_pi_mul_I, exp_add]
    ring
  rw [hw, qTheta_mul_left hQ (exp_ne_zero _) (exp_ne_zero _), ← exp_neg] at h
  have he : cexp (π * I * τ / 4 - I * z) =
      cexp (π * I * τ / 4 + I * z) * cexp (-(2 * I * z)) := by
    rw [← exp_add]
    ring_nf
  have hI : jacobiThetaOne z τ = -I * (I * jacobiThetaOne z τ) := by
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  rw [hI, ← h, he]
  ring

/-! ### Jacobi's product formula -/

/-- **Jacobi's product formula for `θ₃`**: for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₃(z|τ) = ∏_{n ≥ 1} (1 - q^{2n}) (1 + q^{2n-1} e^{2iz}) (1 + q^{2n-1} e^{-2iz})`, as an
unconditionally convergent product (DLMF 20.5.3; Whittaker–Watson §21.3). -/
theorem hasProd_jacobiThetaThree (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦ (1 - cexp (π * I * τ) ^ (2 * n + 2)) *
      ((1 + cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * I * z)) *
        (1 + cexp (π * I * τ) ^ (2 * n + 1) * cexp (-(2 * I * z)))))
      (jacobiThetaThree z τ) := by
  rw [jacobiThetaThree_eq_qTheta_mul_tprod z hτ]
  refine (hasProd_qTheta_mul_tprod_one_sub_pow
    (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ) _).congr_fun fun n ↦ ?_
  have hq : cexp (π * I * τ) ≠ 0 := exp_ne_zero _
  rw [Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq, exp_add, exp_neg]
  field_simp
  ring

/-- **Jacobi's product formula for `θ₄`**: for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₄(z|τ) = ∏_{n ≥ 1} (1 - q^{2n}) (1 - q^{2n-1} e^{2iz}) (1 - q^{2n-1} e^{-2iz})`, as an
unconditionally convergent product (DLMF 20.5.4; Whittaker–Watson §21.3). -/
theorem hasProd_jacobiThetaFour (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦ (1 - cexp (π * I * τ) ^ (2 * n + 2)) *
      ((1 - cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * I * z)) *
        (1 - cexp (π * I * τ) ^ (2 * n + 1) * cexp (-(2 * I * z)))))
      (jacobiThetaFour z τ) := by
  rw [jacobiThetaFour_eq_qTheta_mul_tprod z hτ]
  refine (hasProd_qTheta_mul_tprod_one_sub_pow
    (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ) _).congr_fun fun n ↦ ?_
  have hq : cexp (π * I * τ) ≠ 0 := exp_ne_zero _
  rw [Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq, exp_add, exp_neg]
  field_simp
  ring

/-! ### Convergence of cosine products -/

section CosProduct

variable {b Q : ℂ}

/-- The factors of the cosine product minus one are bounded by a geometric sequence. -/
theorem norm_sq_sub_two_mul_cos_le (hQ : ‖Q‖ ≤ 1) (w : ℂ) (k : ℕ) :
    ‖(b * Q ^ k) ^ 2 - 2 * (b * Q ^ k) * cos (2 * w)‖ ≤
      (‖b‖ ^ 2 + 2 * ‖b‖ * ‖cos (2 * w)‖) * ‖Q‖ ^ k := by
  have hk : ‖Q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hQ
  have hk2 : (‖Q‖ ^ k) ^ 2 ≤ ‖Q‖ ^ k := by
    rw [sq]
    exact mul_le_of_le_one_left (by positivity) hk
  calc ‖(b * Q ^ k) ^ 2 - 2 * (b * Q ^ k) * cos (2 * w)‖
      ≤ ‖(b * Q ^ k) ^ 2‖ + ‖2 * (b * Q ^ k) * cos (2 * w)‖ := norm_sub_le _ _
    _ = ‖b‖ ^ 2 * (‖Q‖ ^ k) ^ 2 + 2 * ‖b‖ * ‖cos (2 * w)‖ * ‖Q‖ ^ k := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]
      ring
    _ ≤ ‖b‖ ^ 2 * ‖Q‖ ^ k + 2 * ‖b‖ * ‖cos (2 * w)‖ * ‖Q‖ ^ k := by gcongr
    _ = (‖b‖ ^ 2 + 2 * ‖b‖ * ‖cos (2 * w)‖) * ‖Q‖ ^ k := by ring

/-- For `‖Q‖ < 1` the cosine product `∏_{k ≥ 0} (1 - 2 b Qᵏ cos 2w + b² Q²ᵏ)` converges locally
uniformly on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_cos (hQ : ‖Q‖ < 1) :
    HasProdLocallyUniformlyOn
      (fun (k : ℕ) (w : ℂ) ↦ 1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2)
      (fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2)) univ := by
  simp_rw [sub_add_eq_add_sub, add_sub_assoc]
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℂ ↦ cos (2 * w))
    (by fun_prop)
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left
    (‖b‖ ^ 2 + 2 * ‖b‖ * M)).hasProdUniformlyOn_nat_one_add hK
      (.of_forall fun k w hw ↦ (norm_sq_sub_two_mul_cos_le hQ.le w k).trans ?_) fun k ↦ by
      fun_prop
  gcongr
  exact hM w hw

end CosProduct

/-! ### Cosine products of the theta functions -/

/-- For `0 < τ.im`, with `q = e^{iπτ}`, the product
`∏_{n ≥ 0} (1 - q^{2n+2}) (1 - b q^{2n} e^{2iw}) (1 - b q^{2n} e^{-2iw})` is
`∏_{n ≥ 1} (1 - q^{2n})` times the cosine product with `Q = q²`. -/
private theorem hasProd_mul_tprod_cos {τ : ℂ} (hτ : 0 < τ.im) (b w : ℂ) :
    HasProd (fun n : ℕ ↦ (1 - cexp (π * I * τ) ^ (2 * n + 2)) *
      ((1 - b * (cexp (π * I * τ) ^ 2) ^ n * cexp (2 * I * w)) *
        (1 - b * (cexp (π * I * τ) ^ 2) ^ n * cexp (-(2 * I * w)))))
      ((∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
        ∏' k : ℕ, (1 - 2 * (b * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
          (b * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) := by
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hE : Multipliable fun n : ℕ ↦ 1 - cexp (π * I * τ) ^ (2 * n + 2) :=
    (multipliable_one_sub_pow_mul hq2 1).congr fun n ↦ by ring
  exact hE.hasProd.mul (((hasProdLocallyUniformlyOn_cos hq2).hasProd (mem_univ w)).congr_fun
    fun k ↦ one_sub_mul_exp_mul_one_sub_mul_exp_neg _ _)

/-- **The cosine product of `θ₁`** (DLMF 20.5.1): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₁(w|τ) = 2 q^{1/4} ∏_{n ≥ 1} (1 - q^{2n}) sin w ∏_{n ≥ 1} (1 - 2 q^{2n} cos 2w + q^{4n})`. -/
theorem jacobiThetaOne_eq_mul_sin_mul_tprod_cos {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiThetaOne w τ = 2 * cexp (π * I * τ / 4) *
      (∏' n : ℕ, (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1))) * (sin w * ∏' k : ℕ,
        (1 - 2 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
          (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) := by
  have hT : ∏' n : ℕ, (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1) * cexp (2 * I * w)) *
      (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1) * (cexp (2 * I * w))⁻¹) = ∏' k : ℕ,
        (1 - 2 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
          (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) :=
    tprod_congr fun k ↦ by rw [← exp_neg, pow_succ', one_sub_mul_exp_mul_one_sub_mul_exp_neg]
  have h : cexp (π * I * τ / 4 - I * w) * cexp (I * w) = cexp (π * I * τ / 4) := by
    rw [← exp_add, sub_add_cancel]
  rw [jacobiThetaOne_eq_qTheta_mul_tprod w hτ, qTheta_def,
    exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq,
    hT, one_sub_exp_two_mul_I_mul]
  generalize ∏' k : ℕ, (1 - 2 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
    (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) = T
  generalize ∏' n : ℕ, (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1)) = E
  linear_combination (-2 * cexp (π * I * τ / 4 - I * w) * cexp (I * w) * sin w * T * E) * I_sq +
    (2 * sin w * T * E) * h

/-- **The cosine product of `θ₂`** (DLMF 20.5.2): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₂(w|τ) = 2 q^{1/4} ∏_{n ≥ 1} (1 - q^{2n}) cos w ∏_{n ≥ 1} (1 + 2 q^{2n} cos 2w + q^{4n})`. -/
theorem jacobiThetaTwo_eq_mul_cos_mul_tprod_cos {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiThetaTwo w τ = 2 * cexp (π * I * τ / 4) *
      (∏' n : ℕ, (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1))) * (cos w * ∏' k : ℕ,
        (1 - 2 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
          (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) := by
  have hT : ∏' n : ℕ, (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1) * -cexp (2 * I * w)) *
      (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1) * (-cexp (2 * I * w))⁻¹) = ∏' k : ℕ,
        (1 - 2 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
          (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) :=
    tprod_congr fun k ↦ by
      rw [inv_neg, ← exp_neg, pow_succ', ← one_sub_mul_exp_mul_one_sub_mul_exp_neg]
      ring
  have h : cexp (π * I * τ / 4 - I * w) * cexp (I * w) = cexp (π * I * τ / 4) := by
    rw [← exp_add, sub_add_cancel]
  rw [jacobiThetaTwo_eq_qTheta_mul_tprod w hτ, qTheta_def,
    exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq,
    hT, sub_neg_eq_add, one_add_exp_two_mul_I_mul]
  generalize ∏' k : ℕ, (1 - 2 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
    (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) = T
  generalize ∏' n : ℕ, (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1)) = E
  linear_combination (2 * cos w * T * E) * h

/-- **The cosine product of `θ₃`** (DLMF 20.5.3): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₃(w|τ) = ∏_{n ≥ 1} (1 - q^{2n}) ∏_{n ≥ 1} (1 + 2 q^{2n-1} cos 2w + q^{4n-2})`. -/
theorem jacobiThetaThree_eq_mul_tprod_cos {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiThetaThree w τ = (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
      ∏' k : ℕ, (1 - 2 * (-cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
        (-cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) :=
  (hasProd_jacobiThetaThree w hτ).unique
    ((hasProd_mul_tprod_cos hτ (-cexp (π * I * τ)) w).congr_fun fun n ↦ by ring)

/-- **The cosine product of `θ₄`** (DLMF 20.5.4): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₄(w|τ) = ∏_{n ≥ 1} (1 - q^{2n}) ∏_{n ≥ 1} (1 - 2 q^{2n-1} cos 2w + q^{4n-2})`. -/
theorem jacobiThetaFour_eq_mul_tprod_cos {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiThetaFour w τ = (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
      ∏' k : ℕ, (1 - 2 * (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
        (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) :=
  (hasProd_jacobiThetaFour w hτ).unique
    ((hasProd_mul_tprod_cos hτ (cexp (π * I * τ)) w).congr_fun fun n ↦ by ring)

/-! ### Zeros -/

/-- For `0 < τ.im`, the theta product `θ_Q(e^x)` with `Q = e^{2iπτ}` vanishes exactly when
`x ∈ 2πi(ℤ + ℤτ)`. -/
private theorem qTheta_exp_eq_zero_iff (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    qTheta (cexp (2 * π * I * τ)) (cexp x) = 0 ↔
      ∃ m n : ℤ, x = 2 * π * I * (m + n * τ) := by
  rw [qTheta_eq_zero_iff (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ)
    (exp_ne_zero _), exists_comm]
  refine exists_congr fun n ↦ ?_
  rw [← exp_intCast_mul, exp_eq_exp_iff_exists_int]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm]; ring⟩, fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm]; ring⟩⟩

/-- `2iz + 2πic ∈ 2πi(ℤ + ℤτ)` exactly when `z ∈ (ℤ + ℤτ - c)π`. -/
private theorem two_mul_I_mul_add_mem_iff (z τ c : ℂ) :
    (∃ m n : ℤ, 2 * I * z + 2 * π * I * c = 2 * π * I * (m + n * τ)) ↔
      ∃ m n : ℤ, z = (m + n * τ - c) * π := by
  have h : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  refine exists₂_congr fun m n ↦ ⟨fun hz ↦ mul_left_cancel₀ h ?_, fun hz ↦ ?_⟩
  · linear_combination hz
  · rw [hz]
    ring

/-- **Zeros of `θ₁`**: for `0 < τ.im`, `θ₁(z|τ) = 0` exactly at the lattice points
`z = (m + nτ)π`, `m, n ∈ ℤ` (Whittaker–Watson §21.12). -/
theorem jacobiThetaOne_eq_zero_iff {z τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaOne z τ = 0 ↔ ∃ m n : ℤ, z = (m + n * τ) * π := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  rw [jacobiThetaOne_eq_qTheta_mul_tprod z hτ, mul_eq_zero,
    or_iff_left (tprod_one_sub_pow_ne_zero hQ), mul_eq_zero,
    or_iff_right (mul_ne_zero I_ne_zero (exp_ne_zero _)), qTheta_exp_eq_zero_iff _ hτ]
  simpa using two_mul_I_mul_add_mem_iff z τ 0

/-- **Zeros of `θ₂`**: for `0 < τ.im`, `θ₂(z|τ) = 0` exactly at the points
`z = (m + ½ + nτ)π`, `m, n ∈ ℤ` (Whittaker–Watson §21.12). -/
theorem jacobiThetaTwo_eq_zero_iff {z τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwo z τ = 0 ↔ ∃ m n : ℤ, z = (m + 1 / 2 + n * τ) * π := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  have hw : -cexp (2 * I * z) = cexp (2 * I * z + 2 * π * I * (1 / 2)) := by
    rw [exp_add, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, exp_pi_mul_I, mul_neg_one]
  rw [jacobiThetaTwo_eq_qTheta_mul_tprod z hτ, mul_eq_zero,
    or_iff_left (tprod_one_sub_pow_ne_zero hQ), mul_eq_zero,
    or_iff_right (exp_ne_zero _), hw, qTheta_exp_eq_zero_iff _ hτ, two_mul_I_mul_add_mem_iff]
  refine ⟨fun ⟨m, n, h⟩ ↦ ⟨m - 1, n, by rw [h]; push_cast; ring⟩,
    fun ⟨m, n, h⟩ ↦ ⟨m + 1, n, by rw [h]; push_cast; ring⟩⟩

/-- **Zeros of `θ₃`**: for `0 < τ.im`, `θ₃(z|τ) = 0` exactly at the points
`z = (m + ½ + (n + ½)τ)π`, `m, n ∈ ℤ` (Whittaker–Watson §21.12). -/
theorem jacobiThetaThree_eq_zero_iff {z τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaThree z τ = 0 ↔ ∃ m n : ℤ, z = (m + 1 / 2 + (n + 1 / 2) * τ) * π := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  have hw : -cexp (π * I * τ + 2 * I * z) =
      cexp (2 * I * z + 2 * π * I * ((1 + τ) / 2)) := by
    rw [show 2 * I * z + 2 * π * I * ((1 + τ) / 2) = π * I * τ + 2 * I * z + π * I by ring,
      exp_add _ (π * I), exp_pi_mul_I, mul_neg_one]
  rw [jacobiThetaThree_eq_qTheta_mul_tprod z hτ, mul_eq_zero,
    or_iff_left (tprod_one_sub_pow_ne_zero hQ), hw, qTheta_exp_eq_zero_iff _ hτ,
    two_mul_I_mul_add_mem_iff]
  refine ⟨fun ⟨m, n, h⟩ ↦ ⟨m - 1, n - 1, by rw [h]; push_cast; ring⟩,
    fun ⟨m, n, h⟩ ↦ ⟨m + 1, n + 1, by rw [h]; push_cast; ring⟩⟩

/-- **Zeros of `θ₄`**: for `0 < τ.im`, `θ₄(z|τ) = 0` exactly at the points
`z = (m + (n + ½)τ)π`, `m, n ∈ ℤ` (Whittaker–Watson §21.12). -/
theorem jacobiThetaFour_eq_zero_iff {z τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaFour z τ = 0 ↔ ∃ m n : ℤ, z = (m + (n + 1 / 2) * τ) * π := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  have hw : cexp (π * I * τ + 2 * I * z) = cexp (2 * I * z + 2 * π * I * (τ / 2)) := by
    ring_nf
  rw [jacobiThetaFour_eq_qTheta_mul_tprod z hτ, mul_eq_zero,
    or_iff_left (tprod_one_sub_pow_ne_zero hQ), hw, qTheta_exp_eq_zero_iff _ hτ,
    two_mul_I_mul_add_mem_iff]
  refine ⟨fun ⟨m, n, h⟩ ↦ ⟨m, n - 1, by rw [h]; push_cast; ring⟩,
    fun ⟨m, n, h⟩ ↦ ⟨m, n + 1, by rw [h]; push_cast; ring⟩⟩

/-- `θ₄(·|τ)` has no zero in the strip `|Im z| < π Im τ / 2`. -/
theorem jacobiThetaFour_ne_zero_of_abs_im_lt {z τ : ℂ} (hz : |z.im| < π * τ.im / 2) :
    jacobiThetaFour z τ ≠ 0 := by
  have hτ : 0 < τ.im := pos_of_mul_pos_right (by linarith [abs_nonneg z.im]) Real.pi_pos.le
  rw [Ne, jacobiThetaFour_eq_zero_iff hτ]
  rintro ⟨m, n, rfl⟩
  have him : ((m + (n + 1 / 2) * τ) * π : ℂ).im = ((n : ℝ) + 1 / 2) * (π * τ.im) := by
    have h : (n + 1 / 2 : ℂ) = ((n + 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [im_mul_ofReal, h, add_im, im_ofReal_mul, intCast_im]
    ring
  have hn : (1 / 2 : ℝ) ≤ |(n : ℝ) + 1 / 2| := by
    rw [← abs_of_pos (one_half_pos (α := ℝ)), ← sq_le_sq]
    linarith [Int.quarter_le_cast_add_half_sq (K := ℝ) n]
  rw [him, abs_mul, abs_of_pos (mul_pos Real.pi_pos hτ)] at hz
  nlinarith [mul_pos Real.pi_pos hτ]

/-! ### The theta constants -/

/-- The theta constant `θ₂(0|τ)` does not vanish for `0 < τ.im`. -/
theorem jacobiThetaTwo_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiThetaTwo 0 τ ≠ 0 := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  -- `θ₂(0|τ) = 2 e^{iπτ/4} (∏_{n ≥ 1} (1 + Qⁿ))² ∏_{n ≥ 1} (1 - Qⁿ)`
  rw [jacobiThetaTwo_eq_qTheta_mul_tprod 0 hτ, mul_zero, mul_zero, exp_zero, qTheta_neg_one hQ]
  exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (mul_ne_zero two_ne_zero
    (pow_ne_zero 2 (tprod_one_add_pow_ne_zero hQ)))) (tprod_one_sub_pow_ne_zero hQ)

/-- The theta constant `θ₃(0|τ)` does not vanish for `0 < τ.im`. -/
theorem jacobiThetaThree_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiThetaThree 0 τ ≠ 0 := by
  rw [jacobiThetaThree_zero]
  exact jacobiTheta_ne_zero hτ

/-- The theta constant `θ₄(0|τ)` does not vanish for `0 < τ.im`. -/
theorem jacobiThetaFour_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiThetaFour 0 τ ≠ 0 := by
  rw [← jacobiThetaThree_add_one]
  exact jacobiThetaThree_zero_ne_zero (by rwa [add_im, one_im, add_zero])

/-- The product for the theta constant `θ₂(0|τ)`: for `0 < τ.im`, with `Q = e^{2iπτ}`,
`θ₂(0|τ) = 2 e^{iπτ/4} (∏_{n ≥ 1} (1 + Qⁿ))² ∏_{n ≥ 1} (1 - Qⁿ)` (DLMF 20.4.3). -/
theorem jacobiThetaTwo_zero_eq_mul_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwo 0 τ = 2 * cexp (π * I * τ / 4) *
      (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) ^ 2 *
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  rw [jacobiThetaTwo_eq_qTheta_mul_tprod 0 hτ, mul_zero, mul_zero, sub_zero, exp_zero,
    qTheta_neg_one (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ)]
  ring

/-- The product for the theta constant `θ₄(0|τ)`: for `0 < τ.im`, with `q = e^{iπτ}` and
`Q = q²`, `θ₄(0|τ) = (∏_{n ≥ 1} (1 - q^{2n-1}))² ∏_{n ≥ 1} (1 - Qⁿ)` (DLMF 20.4.5). -/
theorem jacobiThetaFour_zero_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaFour 0 τ = (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1))) ^ 2 *
      ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  rw [jacobiThetaFour_eq_qTheta_mul_tprod 0 hτ, mul_zero, add_zero,
    exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq,
    qTheta_sq_self (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.2 hτ)]

/-! ### The derivative of `θ₁` at the origin and the simple zeros -/

/-- **The derivative of `θ₁` at the origin**: for `0 < τ.im`, with `Q = e^{2iπτ}`,
`θ₁′(0|τ) = 2 e^{iπτ/4} (∏_{n ≥ 1} (1 - Qⁿ))³` (DLMF 20.4.2 with 20.5.1). -/
theorem hasDerivAt_jacobiThetaOne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiThetaOne · τ)
      (2 * cexp (π * I * τ / 4) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 3) 0 := by
  set Q := cexp (2 * π * I * τ)
  have hQ : ‖Q‖ < 1 := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  -- the theta product in the variable `z`, which has a simple zero at `z = 0`
  have hg : HasDerivAt (fun z : ℂ ↦ qTheta Q (cexp (2 * I * z)))
      (-(2 * I) * (∏' n : ℕ, (1 - Q ^ (n + 1))) ^ 2) 0 := by
    have h := (hasDerivAt_qTheta_exp_zero hQ).comp_of_eq (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).div_const (π : ℂ)) (by simp)
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    convert h using 1
    · funext z
      simp only [Function.comp_apply, id]
      congr 2
      field_simp
    · field_simp
  have hf : HasDerivAt (fun z : ℂ ↦ I * cexp (π * I * τ / 4 - I * z))
      (deriv (fun z : ℂ ↦ I * cexp (π * I * τ / 4 - I * z)) 0) 0 :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ I * cexp (π * I * τ / 4 - I * z)) 0).hasDerivAt
  have h := (hf.mul hg).mul_const (∏' n : ℕ, (1 - Q ^ (n + 1)))
  have hfun : (jacobiThetaOne · τ) = fun z ↦ I * cexp (π * I * τ / 4 - I * z) *
      qTheta Q (cexp (2 * I * z)) * ∏' n : ℕ, (1 - Q ^ (n + 1)) :=
    funext fun z ↦ jacobiThetaOne_eq_qTheta_mul_tprod z hτ
  rw [hfun]
  convert h using 1
  simp only [mul_zero, Complex.exp_zero, qTheta_one, sub_zero]
  linear_combination (2 * cexp (π * I * τ / 4) * (∏' n : ℕ, (1 - Q ^ (n + 1))) ^ 3) * I_sq

/-- Jacobi’s derivative identity (DLMF 20.4.6): `θ₁′(0|τ) = θ₂(0|τ) θ₃(0|τ) θ₄(0|τ)`.
For `τ.im ≤ 0` both sides are zero by the convention for the theta functions. -/
theorem deriv_jacobiThetaOne_zero (τ : ℂ) :
    deriv (jacobiThetaOne · τ) 0 =
      jacobiThetaTwo 0 τ * jacobiThetaThree 0 τ * jacobiThetaFour 0 τ := by
  by_cases hτ : 0 < τ.im
  · set q := cexp (π * I * τ)
    have hq : ‖q‖ < 1 := TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.2 hτ
    have hq₂ : q ^ 2 = cexp (2 * π * I * τ) :=
      (Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq τ).symm
    have hq₃ := qTheta_sq_self (s := -q) (by rwa [norm_neg])
    rw [neg_sq] at hq₃
    rw [(hasDerivAt_jacobiThetaOne_zero hτ).deriv, jacobiThetaTwo_eq_qTheta_mul_tprod 0 hτ,
      jacobiThetaThree_eq_qTheta_mul_tprod 0 hτ, jacobiThetaFour_eq_qTheta_mul_tprod 0 hτ]
    simp only [mul_zero, add_zero, sub_zero, exp_zero]
    rw [← hq₂, qTheta_neg_one (norm_pow_lt_one hq two_ne_zero), hq₃, qTheta_sq_self hq]
    have hEuler := tprod_one_add_pow_mul_tprod_one_sub_pow_odd (norm_pow_lt_one hq two_ne_zero)
    have hodd : (∏' n : ℕ, (1 - (-q) ^ (2 * n + 1))) * (∏' n : ℕ, (1 - q ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1)) := by
      rw [tprod_congr (sub_neg_pow_odd 1 q), mul_comm]
      exact tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq
    rw [← hodd] at hEuler
    have hprod := congrArg (fun x : ℂ ↦ x ^ 2) hEuler
    simp only [mul_pow, one_pow] at hprod
    linear_combination -(2 * cexp (π * I * τ / 4) * (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 3) * hprod
  · have hτ₀ := le_of_not_gt hτ
    have hz : (jacobiThetaOne · τ) = fun _ ↦ 0 := funext fun z ↦ jacobiThetaOne_undef z hτ₀
    simp only [hz, deriv_const, jacobiThetaTwo_undef 0 hτ₀, zero_mul]

/-- The derivative `θ₁′(0|τ)` does not vanish for `0 < τ.im`. -/
theorem deriv_jacobiThetaOne_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (jacobiThetaOne · τ) 0 ≠ 0 := by
  rw [deriv_jacobiThetaOne_zero]
  exact mul_ne_zero (mul_ne_zero (jacobiThetaTwo_zero_ne_zero hτ)
    (jacobiThetaThree_zero_ne_zero hτ)) (jacobiThetaFour_zero_ne_zero hτ)

/-- **The zeros of `θ₁` are simple**: for `0 < τ.im`, `θ₁′(z|τ) ≠ 0` wherever `θ₁(z|τ) = 0`. -/
theorem deriv_jacobiThetaOne_ne_zero_of_eq_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : jacobiThetaOne z τ = 0) : deriv (jacobiThetaOne · τ) z ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := (jacobiThetaOne_eq_zero_iff hτ).1 hz
  -- by quasi-periodicity, `θ₁(w + (m + nτ)π|τ) = c(w) θ₁(w|τ)` with `c` nowhere zero
  have hc : DifferentiableAt ℂ (fun w : ℂ ↦
      (-1) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * w))) 0 := by
    fun_prop
  have h : HasDerivAt (fun w ↦ jacobiThetaOne (w + (m + n * τ) * π) τ)
      (deriv (fun w : ℂ ↦
          (-1) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * w))) 0 *
        jacobiThetaOne 0 τ + (-1) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) *
          cexp (-(2 * I * n * 0)) * deriv (jacobiThetaOne · τ) 0) 0 := by
    simp only [jacobiThetaOne_add_lattice]
    exact hc.hasDerivAt.mul ((differentiable_jacobiThetaOne hτ) 0).hasDerivAt
  rw [← zero_add ((m + n * τ) * π), ← deriv_comp_add_const, h.deriv, jacobiThetaOne_zero,
    mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (exp_ne_zero _))
    (exp_ne_zero _)) (deriv_jacobiThetaOne_zero_ne_zero hτ)

/-- **The zeros of `θ₂` are simple**: for `0 < τ.im`, `θ₂′(z|τ) ≠ 0` wherever `θ₂(z|τ) = 0`. -/
theorem deriv_jacobiThetaTwo_ne_zero_of_eq_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : jacobiThetaTwo z τ = 0) : deriv (jacobiThetaTwo · τ) z ≠ 0 := by
  -- `θ₂(w|τ) = θ₁(w + π/2|τ)`
  have hz' : jacobiThetaOne (z + π / 2) τ = 0 := by rwa [jacobiThetaOne_add_pi_div_two]
  simp only [← jacobiThetaOne_add_pi_div_two]
  exact (deriv_comp_add_const (jacobiThetaOne · τ) _ z).trans_ne
    (deriv_jacobiThetaOne_ne_zero_of_eq_zero hτ hz')

/-- **The zeros of `θ₄` are simple**: for `0 < τ.im`, `θ₄′(z|τ) ≠ 0` wherever `θ₄(z|τ) = 0`. -/
theorem deriv_jacobiThetaFour_ne_zero_of_eq_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : jacobiThetaFour z τ = 0) : deriv (jacobiThetaFour · τ) z ≠ 0 := by
  -- `θ₄(w|τ) = -i M(w|τ) θ₁(w + πτ/2|τ)`
  have hθ (w : ℂ) : jacobiThetaFour w τ =
      -I * thetaMultiplier w τ * jacobiThetaOne (w + π * τ / 2) τ := by
    rw [jacobiThetaOne_add_pi_mul_div_two]
    linear_combination (jacobiThetaFour w τ * thetaMultiplier w τ * (thetaMultiplier w τ)⁻¹) *
      I_sq - jacobiThetaFour w τ * mul_inv_cancel₀ (thetaMultiplier_ne_zero w τ)
  have hM : -I * thetaMultiplier z τ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) (thetaMultiplier_ne_zero z τ)
  have hz' : jacobiThetaOne (z + π * τ / 2) τ = 0 := by
    rw [hθ, mul_eq_zero] at hz
    exact hz.resolve_left hM
  have hc : DifferentiableAt ℂ (fun w ↦ -I * thetaMultiplier w τ) z := by
    simp only [thetaMultiplier_def]
    fun_prop
  have h : HasDerivAt (fun w ↦ -I * thetaMultiplier w τ * jacobiThetaOne (w + π * τ / 2) τ)
      (deriv (fun w ↦ -I * thetaMultiplier w τ) z * jacobiThetaOne (z + π * τ / 2) τ +
        -I * thetaMultiplier z τ * deriv (jacobiThetaOne · τ) (z + π * τ / 2)) z :=
    hc.hasDerivAt.mul (((differentiable_jacobiThetaOne hτ) _).hasDerivAt.comp_add_const z _)
  simp only [hθ]
  rw [h.deriv, hz', mul_zero, zero_add]
  exact mul_ne_zero hM (deriv_jacobiThetaOne_ne_zero_of_eq_zero hτ hz')

/-- **The zeros of `θ₃` are simple**: for `0 < τ.im`, `θ₃′(z|τ) ≠ 0` wherever `θ₃(z|τ) = 0`. -/
theorem deriv_jacobiThetaThree_ne_zero_of_eq_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : jacobiThetaThree z τ = 0) : deriv (jacobiThetaThree · τ) z ≠ 0 := by
  -- `θ₃(w|τ) = θ₄(w + π/2|τ)`
  have hz' : jacobiThetaFour (z + π / 2) τ = 0 := by rwa [jacobiThetaFour_add_pi_div_two]
  simp only [← jacobiThetaFour_add_pi_div_two]
  exact (deriv_comp_add_const (jacobiThetaFour · τ) _ z).trans_ne
    (deriv_jacobiThetaFour_ne_zero_of_eq_zero hτ hz')

end TauCeti
