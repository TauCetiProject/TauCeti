/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Double power series in two complex variables

A double power series `∑_{m,n} c_{m,n} xᵐ yⁿ` whose coefficients satisfy
`∑ ‖c_{m,n}‖ r₁ᵐ r₂ⁿ < ∞` is analytic on the open polydisc `‖x‖ < r₁`, `‖y‖ < r₂`. The sum is
continuous there and holomorphic in each variable separately, by the Weierstrass test, so it is
analytic by Osgood's lemma.

## Main results

* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow`: analyticity of a double power series on a
  polydisc of absolute convergence.
* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow_div`: the criterion in quotient form, with
  summability of the norms at real radii `r₁`, `r₂`.
* `Complex.tsum_mul_pow_mul_pow_div_zero_zero`: evaluation at the origin.
-/

public section

open Filter Topology

namespace Complex

/-- A double power series `∑_{m,n} c_{m,n} xᵐ yⁿ` with `∑ ‖c_{m,n}‖ r₁ᵐ r₂ⁿ < ∞` is analytic on
the polydisc `‖x‖ < r₁`, `‖y‖ < r₂`. -/
theorem analyticOnNhd_tsum_mul_pow_mul_pow {c : ℕ × ℕ → ℂ} {r₁ r₂ : ℝ}
    (h : Summable fun p : ℕ × ℕ => ‖c p‖ * r₁ ^ p.1 * r₂ ^ p.2) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2)
      {q | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂} := by
  set D : Set (ℂ × ℂ) := {q | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂}
  have hD : IsOpen D := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hle : ∀ p : ℕ × ℕ, ∀ x y : ℂ, ‖x‖ ≤ r₁ → ‖y‖ ≤ r₂ →
      ‖c p * x ^ p.1 * y ^ p.2‖ ≤ ‖c p‖ * r₁ ^ p.1 * r₂ ^ p.2 := fun p x y hx hy => by
    have : 0 ≤ r₁ := (norm_nonneg _).trans hx
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    gcongr
  -- Transport to `Fin 2 → ℂ`, where Osgood's lemma is stated.
  let E := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  set f : ℂ × ℂ → ℂ := fun q => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2
  have hsum : AnalyticOnNhd ℂ (f ∘ E) (E ⁻¹' D) :=
    TauCeti.analyticOnNhd_tsum_of_summable_norm
      (F := fun p v => c p * v 0 ^ p.1 * v 1 ^ p.2) h (fun p => by fun_prop)
      (hD.preimage E.continuous) (fun p v hv => hle p _ _ hv.1.le hv.2.le)
  intro q hq
  have hF : AnalyticAt ℂ (f ∘ E) (E.symm q) := hsum _ (by simpa using hq)
  have hfE : (f ∘ E) ∘ E.symm = f := funext fun x => congrArg f (E.apply_symm_apply x)
  exact hfE ▸ hF.comp (E.symm.analyticAt q)

/-- At the origin only the constant term of the double series survives. -/
theorem tsum_mul_pow_mul_pow_div_zero_zero (c d : ℕ × ℕ → ℂ) :
    (∑' p : ℕ × ℕ, c p * (0 : ℂ) ^ p.1 * (0 : ℂ) ^ p.2 / d p) =
      c (0, 0) / d (0, 0) := by
  rw [tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨m, n⟩ hp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn : n ≠ 0 := fun hn => hp (by rw [hn])
      simp [zero_pow hn]
    · simp [zero_pow hm.ne']

/-- A double power series in quotient form is analytic on a polydisc if its terms have
summable norms at the real radii. -/
theorem analyticOnNhd_tsum_mul_pow_mul_pow_div {c d : ℕ × ℕ → ℂ} {r₁ r₂ : ℝ}
    (h : Summable fun p : ℕ × ℕ => ‖c p * (r₁ : ℂ) ^ p.1 * (r₂ : ℂ) ^ p.2 / d p‖) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2 / d p)
      {q | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂} := by
  -- the radii enter `h` only through `|r₁|` and `|r₂|`, which bound the polydisc from outside
  have hc := analyticOnNhd_tsum_mul_pow_mul_pow (c := fun p => c p / d p)
    (r₁ := |r₁|) (r₂ := |r₂|)
    (h.congr fun p => by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      ring)
  have he : (fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2 / d p) =
      fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p / d p * q.1 ^ p.1 * q.2 ^ p.2 := by
    funext q
    exact tsum_congr fun p => by ring
  rw [he]
  exact hc.mono fun q hq => ⟨hq.1.trans_le (le_abs_self _), hq.2.trans_le (le_abs_self _)⟩

end Complex
