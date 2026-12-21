/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power.Complex
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cpow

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

The complex negative powers `A^{-s} = G ^ s` (`LinearPMap.negCpow`) for `0 < re s < 1` are
Seeley's contour integrals of the resolvent,

`A^{-s} = (i / 2π) ∫_Γ λ ^ (-s) (A - λ)⁻¹ dλ`,

with the principal branch of `λ ^ (-s)`, over the contour `Γ` that comes in from `-∞` along the
upper edge of the negative real axis, goes clockwise around the circle `|λ| = r` and returns along
the lower edge, for any `0 ≤ r` with `r ‖G‖ < 1`, so that the circle stays below the spectrum of
`A`. Written with the two edges of the cut combined and Mathlib's counterclockwise circle integral,
this is

`A^{-s} = (sin (π s) / π) ∫_r^∞ t ^ (-s) (A + t)⁻¹ dt + (i / 2π) ∮_{|z| = r} z ^ (-s) (z - A)⁻¹ dz`

(`LinearPMap.negCpow_eq_integral_Ioi_add_circleIntegral_resolvent`), where
`(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(z - A)⁻¹ = LinearPMap.resolvent A z`. For
`r = 0` it is Balakrishnan's real-axis formula; the identity for `r > 0` is its deformation by
Cauchy's theorem on the cut annulus (`TauCeti.cfc_cpow_eq_integral_Ioi_sub_circleIntegral`). At a
real exponent `0 < σ < 1` the complex power is the spectral power `A^{-σ}` (`LinearPMap.negPow`),
which gives the same formula for it
(`LinearPMap.negPow_eq_integral_Ioi_add_circleIntegral_resolvent`). The other negative powers
follow from the semigroup laws `LinearPMap.negCpow_add_natCast` and `LinearPMap.negPow_add`.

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

/-- **Seeley's contour integral for the complex negative powers.** For a strictly positive
operator `A` with compact resolvent, `0 < re s < 1` and `0 ≤ r` with `r ‖G‖ < 1` for the Green
operator `G`,

`A^{-s} = (sin (π s) / π) ∫_r^∞ t ^ (-s) (A + t)⁻¹ dt + (i / 2π) ∮_{|z| = r} z ^ (-s) (z - A)⁻¹ dz`.

Here `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(z - A)⁻¹ = LinearPMap.resolvent A z`. The
right side is `(i / 2π) ∫_Γ λ ^ (-s) (A - λ)⁻¹ dλ` over the contour `Γ` that runs in along the
upper edge of `(-∞, -r]`, clockwise around `|λ| = r` and out along the lower edge. -/
theorem negCpow_eq_integral_Ioi_add_circleIntegral_resolvent {s : ℂ} (hs : 0 < s.re)
    (hs1 : s.re < 1) {r : ℝ} (hr : 0 ≤ r) (hrG : r * ‖A.greenOperator hA h‖ < 1) :
    A.negCpow hA h s = (sin (π * s) / π) •
        (∫ t in Ioi r, (t : ℂ) ^ (-s) • -A.resolvent (-(t : ℂ))) +
      (I / (2 * π)) • ∮ z in C(0, r), z ^ (-s) • A.resolvent z := by
  set G := A.greenOperator hA h
  have hG : 0 ≤ G := greenOperator_nonneg hA h hpos
  have hunit {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) : IsUnit (1 - z • G) := by
    refine isUnit_one_sub_of_norm_lt_one ((norm_smul_le z G).trans_lt ?_)
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hz) (norm_nonneg G)).trans_lt hrG
  have hray : ∫ t in Ioi r, (t : ℂ) ^ (-s) • (G * Ring.inverse (1 + (t : ℂ) • G)) =
      ∫ t in Ioi r, (t : ℂ) ^ (-s) • -A.resolvent (-(t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) ↦ ?_
    have hu : IsUnit (1 - (-(t : ℂ)) • G) :=
      (mem_continuousResolventSet_iff_isUnit_one_sub_smul_greenOperator hA h hker _).1
        (neg_ofReal_mem_continuousResolventSet hA h hpos hker (hr.trans ht.le))
    rw [resolvent_eq_neg_greenOperator_mul_ringInverse hA h hker hu, neg_neg, _root_.neg_smul,
      sub_neg_eq_add]
  have hcirc : (∮ z in C(0, r), z ^ (-s) • (G * Ring.inverse (1 - z • G))) =
      -∮ z in C(0, r), z ^ (-s) • A.resolvent z := by
    rw [circleIntegral.integral_congr hr
      (g := fun z ↦ (-1 : ℂ) • (z ^ (-s) • A.resolvent z)) fun z hz ↦ ?_]
    · rw [circleIntegral.integral_smul, neg_one_smul]
    · dsimp only
      rw [resolvent_eq_neg_greenOperator_mul_ringInverse hA h hker
        (hunit (sphere_subset_closedBall hz)), _root_.smul_neg, neg_one_smul, neg_neg]
  rw [negCpow_def, TauCeti.cfc_cpow_eq_integral_Ioi_sub_circleIntegral hG hs hs1 hr
    fun z hz ↦ hunit hz, hray, hcirc, _root_.smul_neg, sub_neg_eq_add]

/-- **Seeley's contour integral for the negative powers.** For a strictly positive operator `A`
with compact resolvent, `0 < σ < 1` and `0 ≤ r` with `r ‖G‖ < 1` for the Green operator `G`,

`A^{-σ} = (sin (π σ) / π) ∫_r^∞ t ^ (-σ) (A + t)⁻¹ dt + (i / 2π) ∮_{|z| = r} z ^ (-σ) (z - A)⁻¹ dz`.

Here `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(z - A)⁻¹ = LinearPMap.resolvent A z`. The
right side is `(i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ` over the contour `Γ` that runs in along the
upper edge of `(-∞, -r]`, clockwise around `|λ| = r` and out along the lower edge. This is
`LinearPMap.negCpow_eq_integral_Ioi_add_circleIntegral_resolvent` at a real exponent. -/
theorem negPow_eq_integral_Ioi_add_circleIntegral_resolvent {σ : ℝ≥0} (hσ : 0 < σ)
    (hσ1 : σ < 1) {r : ℝ} (hr : 0 ≤ r) (hrG : r * ‖A.greenOperator hA h‖ < 1) :
    A.negPow hA h σ = (Real.sin (π * σ) / π) •
        (∫ t in Ioi r, t ^ (-(σ : ℝ)) • -A.resolvent (-(t : ℂ))) +
      (I / (2 * π)) • ∮ z in C(0, r), z ^ (-((σ : ℝ) : ℂ)) • A.resolvent z := by
  have hray : ∫ t in Ioi r, t ^ (-(σ : ℝ)) • -A.resolvent (-(t : ℂ)) =
      ∫ t in Ioi r, (t : ℂ) ^ (-((σ : ℝ) : ℂ)) • -A.resolvent (-(t : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) ↦ by
      rw [← ofReal_neg (σ : ℝ), ← ofReal_cpow (hr.trans ht.le), Complex.coe_smul]
  have hsin : (Real.sin (π * σ) / π : ℝ) = (sin (π * (σ : ℝ)) / π : ℂ) := by
    rw [ofReal_div, ofReal_sin, ofReal_mul]
  rw [← negCpow_ofReal hpos, hray, ← Complex.coe_smul, hsin,
    negCpow_eq_integral_Ioi_add_circleIntegral_resolvent hpos hker (by simpa using hσ)
      (by simpa using hσ1) hr hrG]

end LinearPMap
