/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Double power series in two complex variables

A double power series `∑_{m,n} c_{m,n} xᵐ yⁿ` whose coefficients satisfy
`∑ ‖c_{m,n}‖ r₁ᵐ r₂ⁿ < ∞` is analytic on the open polydisc `‖x‖ < r₁`, `‖y‖ < r₂`. The sum is
continuous there and holomorphic in each variable separately, by the Weierstrass test, so it is
analytic by Osgood's lemma. In the first variable it may be differentiated term by term.

## Main results

* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow`: analyticity of a double power series on a
  polydisc of absolute convergence.
* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow_div`: the criterion in quotient form, with
  summability of the norms at real radii `r₁`, `r₂`.
* `Complex.tsum_mul_pow_mul_pow_div_zero_zero`: evaluation at the origin.
* `Complex.hasDerivAt_tsum_mul_pow_mul_pow_left`: termwise differentiation in the first variable,
  `∂ₓ ∑ c_{m,n} xᵐ yⁿ = ∑ (m + 1) c_{m+1,n} xᵐ yⁿ`.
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

/-- Termwise differentiation of a double power series in its first variable: if
`∑ ‖c_{m,n} zᵐ yⁿ‖ < ∞` and `‖x‖ < ‖z‖`, then `s ↦ ∑_{m,n} c_{m,n} sᵐ yⁿ` has derivative
`∑_{m,n} (m + 1) c_{m+1,n} xᵐ yⁿ` at `x`. -/
theorem hasDerivAt_tsum_mul_pow_mul_pow_left {c : ℕ × ℕ → ℂ} {x y z : ℂ}
    (h : Summable fun p : ℕ × ℕ => ‖c p * z ^ p.1 * y ^ p.2‖) (hx : ‖x‖ < ‖z‖) :
    HasDerivAt (fun s => ∑' p : ℕ × ℕ, c p * s ^ p.1 * y ^ p.2)
      (∑' p : ℕ × ℕ, (p.1 + 1 : ℂ) * c (p.1 + 1, p.2) * x ^ p.1 * y ^ p.2) x := by
  set F : ℕ × ℕ → ℂ → ℂ := fun p s => c p * s ^ p.1 * y ^ p.2
  have hF' (p : ℕ × ℕ) (s : ℂ) : HasDerivAt (F p) (c p * (p.1 * s ^ (p.1 - 1)) * y ^ p.2) s :=
    ((hasDerivAt_pow p.1 s).const_mul (c p)).mul_const (y ^ p.2)
  have hle (p : ℕ × ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 ‖z‖) :
      ‖F p w‖ ≤ ‖c p * z ^ p.1 * y ^ p.2‖ := by
    rw [mem_ball_zero_iff] at hw
    simp only [F, norm_mul, norm_pow]
    gcongr
  have hd := hasDerivAt_tsum_of_summable_norm h
    (fun p => fun s _ => (hF' p s).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
    hle (mem_ball_zero_iff.2 hx)
  simp_rw [fun p => (hF' p x).deriv] at hd
  convert hd using 1
  -- the terms with `m = 0` vanish, and the others are indexed by `(m + 1, n)`
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + 1, p.2) := fun p q h => by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  rw [← hinj.tsum_eq (f := fun p : ℕ × ℕ => c p * (p.1 * x ^ (p.1 - 1)) * y ^ p.2)]
  · refine tsum_congr fun p => ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  · rintro ⟨m, n⟩ hp
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
      Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun hm => hp (by simp [hm]))
    exact ⟨(k, n), rfl⟩

end Complex
