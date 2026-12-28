/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power.Complex
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cpow.ContourIntegral

/-!
# Seeley's contour integral for the negative powers of a strictly positive operator

Let `A` be a self-adjoint operator with compact resolvent on a complex Hilbert space which is
strictly positive (`0 ≤ re ⟪A u, u⟫` on its domain and `ker A = 0`), with Green operator
`G = A⁻¹`. Then `A` is the inverse of `G` (`LinearPMap.eq_inverse_toPMap_top_greenOperator`), so
its resolvent at every `z` with `1 - z G` invertible is

`(z - A)⁻¹ = -G (1 - z G)⁻¹`

(`LinearPMap.resolvent_eq_neg_greenOperator_mul_ringInverse`, in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Green`). This applies in particular to every `z`
with `|z| ‖G‖ < 1`, for which `1 - z G` is invertible by the Neumann series.

Seeley's complex powers `A^{-z} = G ^ z = cfc (· ^ z) G`, with the principal branch, are for
`0 < Re z < 1` the contour integrals of the resolvent,

`A^{-z} = (i / 2π) ∫_Γ λ ^ (-z) (A - λ)⁻¹ dλ`,

over the contour `Γ` that comes in from `-∞` along the upper edge of the negative real axis,
goes clockwise around the circle `|λ| = r` and returns along the lower edge, for any
`0 ≤ r` with `r ‖G‖ < 1`, so that the circle stays below the spectrum of `A`. Written with the
two edges of the cut combined and Mathlib's counterclockwise circle integral, this is

`A^{-z} = (sin (π z) / π) ∫_r^∞ t ^ (-z) (A + t)⁻¹ dt + (i / 2π) ∮_{|w| = r} w ^ (-z) (w - A)⁻¹ dw`

(`LinearPMap.cfc_cpow_greenOperator_eq_integral_Ioi_add_circleIntegral_resolvent`), where
`(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(w - A)⁻¹ = LinearPMap.resolvent A w`. For real
`z = σ` the power is the spectral power `A^{-σ} = G ^ σ` (`LinearPMap.negPow`,
`CFC.cfc_cpow_ofReal_eq_rpow`), which gives the real form
`LinearPMap.negPow_eq_integral_Ioi_add_circleIntegral_resolvent`. For `r = 0` it is Balakrishnan's
real-axis formula `LinearPMap.negPow_eq_integral_resolvent`; the identity for `r > 0` is its
deformation onto the contour (`CFC.cfc_cpow_eq_integral_Ioi_sub_circleIntegral`). The other
negative powers follow from the semigroup laws `CFC.cfc_cpow_add` and `LinearPMap.negPow_add`.
In terms of the complex negative powers `LinearPMap.negCpow`, the same formula is
`LinearPMap.negCpow_eq_integral_Ioi_add_circleIntegral_resolvent`, and the integer composition
`LinearPMap.negCpow_add_natCast` gives the other exponents with positive real part.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §10.
-/

public section

noncomputable section

open MeasureTheory Set Metric Complex
open scoped InnerProductSpace NNReal Real

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {h : A.HasCompactResolvent}

variable (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥)
include hpos hker

/-- **Seeley's contour integral for the complex powers.** For a strictly positive operator `A`
with compact resolvent, `0 < Re z < 1` and `0 ≤ r` with `r ‖G‖ < 1` for the Green operator `G`,
the complex power `A^{-z} = G ^ z = cfc (· ^ z) G`, with the principal branch, is

`(sin (π z) / π) ∫_r^∞ t ^ (-z) (A + t)⁻¹ dt + (i / 2π) ∮_{|w| = r} w ^ (-z) (w - A)⁻¹ dw`.

Here `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(w - A)⁻¹ = LinearPMap.resolvent A w`. The
right side is `(i / 2π) ∫_Γ λ ^ (-z) (A - λ)⁻¹ dλ` over the contour `Γ` that runs in along the
upper edge of `(-∞, -r]`, clockwise around `|λ| = r` and out along the lower edge. -/
theorem cfc_cpow_greenOperator_eq_integral_Ioi_add_circleIntegral_resolvent {z : ℂ}
    (hz : 0 < z.re) (hz1 : z.re < 1) {r : ℝ} (hr : 0 ≤ r)
    (hrG : r * ‖A.greenOperator hA h‖ < 1) :
    cfc (fun x : ℂ ↦ x ^ z) (A.greenOperator hA h) = (sin (π * z) / π) •
        (∫ t in Ioi r, (t : ℂ) ^ (-z) • -A.resolvent (-(t : ℂ))) +
      (I / (2 * π)) • ∮ w in C(0, r), w ^ (-z) • A.resolvent w := by
  set G := A.greenOperator hA h
  have hG : 0 ≤ G := greenOperator_nonneg hA h hpos
  have hunit {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) : IsUnit (1 - w • G) := by
    refine isUnit_one_sub_of_norm_lt_one ((norm_smul_le w G).trans_lt ?_)
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hw) (norm_nonneg G)).trans_lt hrG
  have hneg (t : ℝ) : (1 : H →L[ℂ] H) - (-(t : ℂ)) • G = 1 + t • G := by
    rw [_root_.neg_smul, sub_neg_eq_add, Complex.coe_smul]
  have hray : ∫ t in Ioi r, (t : ℂ) ^ (-z) • (G * Ring.inverse (1 + t • G)) =
      ∫ t in Ioi r, (t : ℂ) ^ (-z) • -A.resolvent (-(t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) ↦ ?_
    have hu : IsUnit (1 - (-(t : ℂ)) • G) :=
      (mem_continuousResolventSet_iff_isUnit_one_sub_smul_greenOperator hA h hker _).1
        (neg_ofReal_mem_continuousResolventSet hA h hpos hker (hr.trans ht.le))
    rw [resolvent_eq_neg_greenOperator_mul_ringInverse hA h hker hu, neg_neg, hneg]
  have hcirc : (∮ w in C(0, r), w ^ (-z) • (G * Ring.inverse (1 - w • G))) =
      -∮ w in C(0, r), w ^ (-z) • A.resolvent w := by
    rw [circleIntegral.integral_congr hr
      (g := fun w ↦ (-1 : ℂ) • (w ^ (-z) • A.resolvent w)) fun w hw ↦ ?_]
    · rw [circleIntegral.integral_smul, neg_one_smul]
    · dsimp only
      rw [resolvent_eq_neg_greenOperator_mul_ringInverse hA h hker
        (hunit (sphere_subset_closedBall hw)), _root_.smul_neg, neg_one_smul, neg_neg]
  rw [CFC.cfc_cpow_eq_integral_Ioi_sub_circleIntegral hG hz hz1 hr fun w hw ↦ hunit hw, hray,
    hcirc, _root_.smul_neg, sub_neg_eq_add]

/-- **Seeley's contour integral for the complex negative powers.** For a strictly positive
operator `A` with compact resolvent, `0 < re s < 1` and `0 ≤ r` with `r ‖G‖ < 1` for the Green
operator `G`,

`A^{-s} = (sin (π s) / π) ∫_r^∞ t ^ (-s) (A + t)⁻¹ dt + (i / 2π) ∮_{|z| = r} z ^ (-s) (z - A)⁻¹ dz`.

Here `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(z - A)⁻¹ = LinearPMap.resolvent A z`. This is
`LinearPMap.cfc_cpow_greenOperator_eq_integral_Ioi_add_circleIntegral_resolvent` written with
`LinearPMap.negCpow`. -/
theorem negCpow_eq_integral_Ioi_add_circleIntegral_resolvent {s : ℂ} (hs : 0 < s.re)
    (hs1 : s.re < 1) {r : ℝ} (hr : 0 ≤ r) (hrG : r * ‖A.greenOperator hA h‖ < 1) :
    A.negCpow hA h s = (sin (π * s) / π) •
        (∫ t in Ioi r, (t : ℂ) ^ (-s) • -A.resolvent (-(t : ℂ))) +
      (I / (2 * π)) • ∮ z in C(0, r), z ^ (-s) • A.resolvent z := by
  rw [negCpow_def]
  exact cfc_cpow_greenOperator_eq_integral_Ioi_add_circleIntegral_resolvent hpos hker hs hs1 hr hrG

/-- **Seeley's contour integral for the negative powers.** For a strictly positive operator `A`
with compact resolvent, `0 < σ < 1` and `0 ≤ r` with `r ‖G‖ < 1` for the Green operator `G`,

`A^{-σ} = (sin (π σ) / π) ∫_r^∞ t ^ (-σ) (A + t)⁻¹ dt + (i / 2π) ∮_{|z| = r} z ^ (-σ) (z - A)⁻¹ dz`.

Here `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(z - A)⁻¹ = LinearPMap.resolvent A z`. The
right side is `(i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ` over the contour `Γ` that runs in along the
upper edge of `(-∞, -r]`, clockwise around `|λ| = r` and out along the lower edge. This is the
real case of `LinearPMap.cfc_cpow_greenOperator_eq_integral_Ioi_add_circleIntegral_resolvent`. -/
theorem negPow_eq_integral_Ioi_add_circleIntegral_resolvent {σ : ℝ≥0} (hσ : 0 < σ)
    (hσ1 : σ < 1) {r : ℝ} (hr : 0 ≤ r) (hrG : r * ‖A.greenOperator hA h‖ < 1) :
    A.negPow hA h σ = (Real.sin (π * σ) / π) •
        (∫ t in Ioi r, t ^ (-(σ : ℝ)) • -A.resolvent (-(t : ℂ))) +
      (I / (2 * π)) • ∮ z in C(0, r), z ^ (-((σ : ℝ) : ℂ)) • A.resolvent z := by
  rw [negPow_def, ← CFC.cfc_cpow_ofReal_eq_rpow (greenOperator_nonneg hA h hpos),
    cfc_cpow_greenOperator_eq_integral_Ioi_add_circleIntegral_resolvent hpos hker
      (by simpa using hσ) (by simpa using hσ1) hr hrG]
  -- For `t > 0` the complex power `(t : ℂ) ^ (-σ)` is the real power `t ^ (-σ)`.
  rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) ↦ by
      rw [← ofReal_neg, ← ofReal_cpow (hr.trans ht.le), Complex.coe_smul],
    show sin (π * ((σ : ℝ) : ℂ)) / π = ((Real.sin (π * σ) / π : ℝ) : ℂ) by norm_cast,
    Complex.coe_smul]

end LinearPMap
