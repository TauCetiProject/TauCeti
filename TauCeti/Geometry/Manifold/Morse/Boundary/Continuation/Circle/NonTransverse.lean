/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.RotatingField
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Global
import TauCeti.Geometry.Manifold.Instances.AddCircle

/-!
# A path of Morse–Smale functions on the circle along which continuation is not transverse

On the circle `S¹ = ℝ ⧸ 2πℤ`, let `X` be a pseudo-gradient adapted to `f(θ) = δ cos (2 θ)` with
`δ > 0`, and let `ρ` be smooth with `ρ = 0` for `t ≤ 1/3` and `ρ = 1` for `t ≥ 2/3`. Along the
half-turn `r = π ρ`, from `f_0` to `f_π = f_0`, every slice `f_{r(t)}(θ) = δ cos (2 (θ - r(t)))`
is a Morse function and every rotation `X (θ - r(t))` of `X` is a Morse–Smale pseudo-gradient
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmale_circleCosTwo`). This file shows that, nevertheless,
the rotating continuation field `C t (1 - t²) ∂_t + X (θ - r(t))`
(`TauCeti.circleRotatingContinuationField`) is **not** transverse for some rate `C > 0`
(`IsAdaptedPseudoGradient.exists_not_isTransverseContinuation_circleRotatingContinuationField` in
the namespace `TauCeti`): the transversality condition for continuations
(`TauCeti.IsTransverseContinuation`) is a condition on the trajectories of the whole field on the
cylinder, not on its slices.

For all large rates the continuation is the one computed in
`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Rotating`: the trajectory leaving
the minimum `q₀ = π / 2` of `f_0` drifts by little across the window where `r` varies. Slowing
the rate down instead, the rotation drags that trajectory along. Write `θ(t)` for the lifted angle
of the trajectory at the level `t`, so that `θ' = X (θ - π ρ(t)) / (C t (1 - t²))` with
`θ(1/4) = π / 2`.

* **Trapping.** Since `X (π / 4) > 0`, for `C` so small that `π ρ'(t) < X (π / 4) / C` on
  `[1/4, 5/6]` the relative angle `ψ = θ - π ρ` cannot cross `π / 4` downwards, so it stays in
  `[π / 4, ∞)`; at the level `5/6`, where `ρ = 1`, the lifted angle exceeds `π + π / 4`.
* **Small drift.** For large `C` the lifted angle moves by less than `π / 2` between the levels
  `1/4` and `5/6`, so it ends below `π`.
* **Parameter continuity.** By Grönwall's inequality the angle at the level `5/6` depends
  continuously on `C`, so by the intermediate value theorem it equals `π` for some `C`
  (`IsAdaptedPseudoGradient.exists_timeDependentFlowOf_circleRotatingContinuationField_eq`).

The point `π` is a maximum of `f_π`, at which the field is stationary once `ρ = 1`. So for that
rate the trajectory from `(q₀, 0)` runs to `(π, 1)`
(`IsAdaptedPseudoGradient.exists_nonempty_morseContinuationSlice_circleRotatingContinuationField`).
Both are critical points of index `1` of the continuation field: `q₀` is a minimum of `f_0`, of
index `0`, whose index goes up by one in the repelling direction `t = 0`, and `π` is a maximum of
`f_π`, of index `1`, at the attracting end `t = 1`. A transverse continuation has no trajectory
raising the index (`TauCeti.IsTransverseContinuation.morseContinuationSlice_eq_empty`), so the
continuation is not transverse.

The rotating field uses a fixed adapted pseudo-gradient `X` and a variable rate `C`; up to the
change of time by the factor `C`, this is the same as fixing the rate and scaling the space
component by `1 / C`, as in a family `2 δ sin (2 (θ - r(t))) ∂_θ` with variable `δ`. For that
explicit family on the universal cover the trajectory from `(π / 2, 0)` to `(π, 1)` is
`TauCeti.exists_circleContinuationField_connection`. Its space component has eigenvalues `± 4 δ`
at the critical points, whereas an adapted pseudo-gradient is linear with weights `± 1` in Morse
charts, so it is not in general a continuation field between adapted pseudo-gradients, for which
`TauCeti.IsTransverseContinuation` is stated. Here the trapping and continuity arguments are run for
an arbitrary adapted `X`, of which only the sign at `π / 4`, a bound and a Lipschitz constant enter.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_timeDependentFlowOf_circleRotatingContinuationField_eq`: for some rate, the flow of the
  space component from the level `1/4` to the level `5/6` sends the minimum `π / 2` of `f_0` to the
  maximum `π` of `f_π`.
* `exists_nonempty_morseContinuationSlice_circleRotatingContinuationField`: for some rate there is a
  continuation trajectory from the minimum `π / 2` of `f_0` to the maximum `π` of `f_π`.
* `exists_not_isTransverseContinuation_circleRotatingContinuationField`: for some rate the rotating
  continuation along the half-turn is not transverse.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps and the transversality of their
  moduli spaces).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold NNReal Real Topology

namespace TauCeti

local instance circleNonTransverseTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The lifted equation on the window -/

section Lifted

variable {w ρ Θ Θ' : ℝ → ℝ} {C C' : ℝ}

/-- On `[1/4, 5/6]` the factor `t (1 - t²)` is at least `1 / 5`. -/
private theorem one_fifth_le_mul_one_sub_sq {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (5 / 6)) :
    1 / 5 ≤ t * (1 - t ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2), ht.1, ht.2]

/-- The window `[1/4, 5/6]` lies in `(0, 1)`. -/
private theorem Icc_subset_Ioo_zero_one : Icc (1 / 4 : ℝ) (5 / 6) ⊆ Ioo 0 1 :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

/-- On `[1/4, 5/6]`, the factor `1 / (C t (1 - t²))` is at most `5 / C`. -/
private theorem inv_mul_mul_one_sub_sq_le {t : ℝ} (hC : 0 < C) (ht : t ∈ Icc (1 / 4 : ℝ) (5 / 6)) :
    (C * (t * (1 - t ^ 2)))⁻¹ ≤ 5 / C := by
  have h := one_fifth_le_mul_one_sub_sq ht
  rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
  nlinarith

variable (hΘ : ∀ t ∈ Ioo (0 : ℝ) 1,
  HasDerivAt Θ (w (Θ t - π * ρ t) / (C * (t * (1 - t ^ 2)))) t)
include hΘ

/-- **Trapping.** Let `θ` solve `θ' = w (θ - π ρ(t)) / (C t (1 - t²))` on `(0, 1)`, with
`θ(1/4) - π ρ(1/4) = π / 2`. If `π ρ' < w (π / 4) / C` on `[1/4, 5/6]`, then the relative angle
`θ - π ρ` stays at least `π / 4` on `[1/4, 5/6]`: it can only cross `π / 4` upwards. -/
private theorem pi_div_four_le_sub (hC : 0 < C) (hw : 0 < w (π / 4))
    (hρ : ∀ t ∈ Icc (1 / 4 : ℝ) (5 / 6), HasDerivAt ρ (deriv ρ t) t)
    (hρw : ∀ t ∈ Icc (1 / 4 : ℝ) (5 / 6), π * deriv ρ t < w (π / 4) / C)
    (h₀ : Θ (1 / 4) - π * ρ (1 / 4) = π / 2) :
    ∀ t ∈ Icc (1 / 4 : ℝ) (5 / 6), π / 4 ≤ Θ t - π * ρ t := by
  have hd (t : ℝ) (ht : t ∈ Icc (1 / 4 : ℝ) (5 / 6)) :
      HasDerivAt (fun t ↦ -(Θ t - π * ρ t))
        (-(w (Θ t - π * ρ t) / (C * (t * (1 - t ^ 2))) - π * deriv ρ t)) t :=
    ((hΘ t (Icc_subset_Ioo_zero_one ht)).sub ((hρ t ht).const_mul π)).neg
  intro t ht
  -- Compare `-(θ - π ρ)` with the constant barrier `-π / 4`, which it can only reach going down.
  have h := image_le_of_deriv_right_lt_deriv_boundary (a := 1 / 4) (b := 5 / 6)
    (f := fun t ↦ -(Θ t - π * ρ t)) (B := fun _ ↦ -(π / 4)) (B' := fun _ ↦ 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by rw [h₀]; linarith [Real.pi_pos]) (fun _ ↦ hasDerivAt_const _ _) (fun s hs hs' ↦ by
      have hs₁ := one_fifth_le_mul_one_sub_sq (Ico_subset_Icc_self hs)
      have hs₂ : s * (1 - s ^ 2) < 1 := by
        nlinarith [hs.1, hs.2, pow_pos (show (0 : ℝ) < s by linarith [hs.1]) 3]
      have hψ : Θ s - π * ρ s = π / 4 := by linarith
      have hle : w (π / 4) / C ≤ w (π / 4) / (C * (s * (1 - s ^ 2))) :=
        div_le_div_of_nonneg_left hw.le (by positivity) (by nlinarith)
      have := hρw s (Ico_subset_Icc_self hs)
      rw [hψ]
      linarith) ht
  linarith

/-- **Small drift.** If `|w| ≤ L`, a solution of `θ' = w (θ - π ρ(t)) / (C t (1 - t²))` moves by at
most `(5 L / C) (5/6 - 1/4)` between the levels `1/4` and `5/6`. -/
private theorem abs_sub_le_of_hasDerivAt (hC : 0 < C) {L : ℝ} (hL : ∀ y, |w y| ≤ L) :
    |Θ (5 / 6) - Θ (1 / 4)| ≤ 5 * L / C * (5 / 6 - 1 / 4) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 1 / 4) (b := 5 / 6) (f := Θ)
    (C := 5 * L / C)
    (fun t ht ↦ (hΘ t (Icc_subset_Ioo_zero_one ht)).hasDerivWithinAt) (fun t ht ↦ by
      have ht' := Ico_subset_Icc_self ht
      have hpos : 0 < C * (t * (1 - t ^ 2)) := by
        have := one_fifth_le_mul_one_sub_sq ht'; positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
      calc |w (Θ t - π * ρ t)| * (C * (t * (1 - t ^ 2)))⁻¹ ≤ L * (5 / C) :=
            mul_le_mul (hL _) (inv_mul_mul_one_sub_sq_le hC ht') (by positivity)
              ((abs_nonneg _).trans (hL 0))
        _ = 5 * L / C := by ring)
    (5 / 6) (by norm_num)
  rwa [Real.norm_eq_abs] at h

omit hΘ

/-- **Grönwall's estimate in the rate.** Two solutions of `θ' = w (θ - π ρ(t)) / (C t (1 - t²))`
and of the same equation at the rate `C'`, with the same value at the level `1/4`, differ at the
level `5/6` by at most the Grönwall bound of the difference `5 L |1 / C - 1 / C'|` of the two
fields, when `w` is `K`-Lipschitz and `|w| ≤ L`. -/
private theorem abs_sub_le_gronwallBound (hC : 0 < C) (hC' : 0 < C') {K : ℝ≥0}
    (hK : LipschitzWith K w) {L : ℝ} (hL : ∀ y, |w y| ≤ L)
    (hΘ : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Θ (w (Θ t - π * ρ t) / (C * (t * (1 - t ^ 2)))) t)
    (hΘ' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Θ' (w (Θ' t - π * ρ t) / (C' * (t * (1 - t ^ 2)))) t)
    (h₀ : Θ (1 / 4) = Θ' (1 / 4)) :
    |Θ (5 / 6) - Θ' (5 / 6)| ≤
      gronwallBound 0 (K * (5 / C).toNNReal) (5 * L * |1 / C - 1 / C'|) (5 / 6 - 1 / 4) := by
  have hpos (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) (5 / 6)) : 0 < t * (1 - t ^ 2) := by
    have := one_fifth_le_mul_one_sub_sq (Ico_subset_Icc_self ht); positivity
  have h := dist_le_of_approx_trajectories_ODE_of_mem (a := 1 / 4) (b := 5 / 6)
    (v := fun t y ↦ w (y - π * ρ t) / (C * (t * (1 - t ^ 2)))) (s := fun _ ↦ univ)
    (K := K * (5 / C).toNNReal) (εf := 0) (εg := 5 * L * |1 / C - 1 / C'|) (δ := 0)
    (fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      -- The field at the level `t` is `w` shifted and scaled by at most `5 / C`.
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (mul_pos hC (hpos t ht)), div_eq_mul_inv]
      have h₁ := (hK.dist_le_mul (x - π * ρ t) (y - π * ρ t))
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at h₁
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (div_pos (by norm_num) hC).le, Real.dist_eq]
      calc |w (x - π * ρ t) - w (y - π * ρ t)| * (C * (t * (1 - t ^ 2)))⁻¹
          ≤ K * |x - y| * (5 / C) :=
            mul_le_mul h₁ (inv_mul_mul_one_sub_sq_le hC (Ico_subset_Icc_self ht))
              (inv_pos.2 (mul_pos hC (hpos t ht))).le (by positivity)
        _ = K * (5 / C) * |x - y| := by ring)
    (fun t ht ↦ (hΘ t (Icc_subset_Ioo_zero_one ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hΘ t (Icc_subset_Ioo_zero_one (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun _ _ ↦ by rw [dist_self]) (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (hΘ' t (Icc_subset_Ioo_zero_one ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hΘ' t (Icc_subset_Ioo_zero_one (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht ↦ by
      -- The two fields differ by `w (θ - π ρ) (1 / C' - 1 / C) / (t (1 - t²))`.
      have ht' := hpos t ht
      have heq : w (Θ' t - π * ρ t) / (C' * (t * (1 - t ^ 2))) -
          w (Θ' t - π * ρ t) / (C * (t * (1 - t ^ 2))) =
          w (Θ' t - π * ρ t) * (1 / C' - 1 / C) * (t * (1 - t ^ 2))⁻¹ := by
        field_simp
      rw [Real.dist_eq, heq, abs_mul, abs_mul, abs_sub_comm (1 / C'), abs_inv,
        abs_of_pos ht']
      have h₁ : (t * (1 - t ^ 2))⁻¹ ≤ 5 := by
        rw [inv_le_comm₀ ht' (by norm_num)]
        linarith [one_fifth_le_mul_one_sub_sq (Ico_subset_Icc_self ht)]
      calc |w (Θ' t - π * ρ t)| * |1 / C - 1 / C'| * (t * (1 - t ^ 2))⁻¹
          ≤ L * |1 / C - 1 / C'| * 5 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hL _) (abs_nonneg _)) h₁ (by positivity)
              (mul_nonneg ((abs_nonneg _).trans (hL 0)) (abs_nonneg _))
        _ = 5 * L * |1 / C - 1 / C'| := by ring)
    (fun _ _ ↦ mem_univ _) (by rw [h₀, dist_self]) (5 / 6) (by norm_num)
  rwa [zero_add, Real.dist_eq] at h

/-- **The angle at the level `5/6` depends continuously on the rate.** For a family of solutions
`Θ C` of `θ' = w (θ - π ρ(t)) / (C t (1 - t²))`, `C > 0`, all with the same value `π / 2` at the
level `1/4`, the value at the level `5/6` is continuous in `C`, when `w` is Lipschitz and bounded.
-/
private theorem continuousOn_apply_five_div_six {K : ℝ≥0} (hK : LipschitzWith K w) {L : ℝ}
    (hL : ∀ y, |w y| ≤ L) {Θ : ℝ → ℝ → ℝ} (hΘ₀ : ∀ C, 0 < C → Θ C (1 / 4) = π / 2)
    (hΘ : ∀ C, 0 < C → ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (Θ C) (w (Θ C t - π * ρ t) / (C * (t * (1 - t ^ 2)))) t) :
    ContinuousOn (fun C ↦ Θ C (5 / 6)) (Ioi 0) := fun C (hC : 0 < C) ↦ by
  -- The Grönwall bound tends to `0` with the difference `5 L |1 / C - 1 / C'|` of the fields.
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
    dist_nonneg) ?_ (g := fun C' ↦ gronwallBound 0 (K * (5 / C).toNNReal)
      (5 * L * |1 / C - 1 / C'|) (5 / 6 - 1 / 4)) ?_)
  · filter_upwards [self_mem_nhdsWithin] with C' (hC' : 0 < C')
    rw [Real.dist_eq, abs_sub_comm]
    exact abs_sub_le_gronwallBound hC hC' hK hL (hΘ C hC) (hΘ C' hC')
      ((hΘ₀ C hC).trans (hΘ₀ C' hC').symm)
  · have h₁ : Tendsto (fun C' : ℝ ↦ 5 * L * |1 / C - 1 / C'|) (𝓝[Ioi 0] C) (𝓝 0) := by
      have h : ContinuousAt (fun C' : ℝ ↦ 5 * L * |1 / C - 1 / C'|) C :=
        continuousAt_const.mul ((continuousAt_const.sub
          (continuousAt_const.div continuousAt_id hC.ne')).abs)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have h₂ := ((gronwallBound_continuous_ε 0 (K * (5 / C).toNNReal) (5 / 6 - 1 / 4)).tendsto
      0).comp h₁
    rwa [gronwallBound_ε0_δ0] at h₂

end Lifted

/-! ### The lifted trajectory of the rotating field -/

namespace IsAdaptedPseudoGradient

variable {δ C : ℝ} {X : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ} {ρ : ℝ → ℝ}

/-- A vector field on the circle read on `ℝ`: the value at `y` is `X y`, in the tangent line `ℝ`. -/
private noncomputable def liftField (X : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ) (y : ℝ) :
    ℝ :=
  X (y : AddCircle (2 * π))

/-- **The lifted trajectory.** For a smooth field `X` on the circle, a smooth `ρ` and a rate
`C > 0`, the flow of the space component of the rotating field along `π ρ`, from the level `1/4` to
the level `t`, applied to `π / 2`, is the class of `θ(t)`, where `θ(1/4) = π / 2` and
`θ' = X (θ - π ρ(t)) / (C t (1 - t²))` on `(0, 1)`. -/
private theorem exists_lift_timeDependentFlowOf
    (hXs : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      fun θ ↦ (⟨θ, X θ⟩ : TangentBundle 𝓘(ℝ) (AddCircle (2 * π))))
    (hρ : ContDiff ℝ ∞ ρ) (hC : 0 < C) :
    ∃ Θ : ℝ → ℝ, Θ (1 / 4) = π / 2 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Θ
        (liftField X (Θ t - π * ρ t) / (C * (t * (1 - t ^ 2)))) t) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ((Θ t : ℝ) : AddCircle (2 * π)) =
        timeDependentFlowOf
          (continuationSpaceField C (circleRotatingContinuationField X (fun t ↦ π * ρ t) C))
          (intervalBaseTimeCoordinate (1 / 4) / C) (intervalBaseTimeCoordinate t / C)
          ((π / 2 : ℝ) : AddCircle (2 * π)) := by
  set Y := continuationSpaceField C (circleRotatingContinuationField X (fun t ↦ π * ρ t) C)
  set s₀ := intervalBaseTimeCoordinate (1 / 4) / C
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ)) 𝓘(ℝ).tangent 1 fun z : ℝ × AddCircle (2 * π) ↦
      (⟨z.2, Y z.1 z.2⟩ : TangentBundle 𝓘(ℝ) (AddCircle (2 * π))) :=
    contMDiff_continuationSpaceField ((contMDiff_circleRotatingContinuationField hXs
      ((contDiff_const (c := π)).mul hρ) C).of_le (by simp))
  -- The flow line through `π / 2` at the time `s₀`, and its lift to `ℝ` through `π / 2`.
  set γ : ℝ → AddCircle (2 * π) := fun s ↦ timeDependentFlowOf Y s₀ s ((π / 2 : ℝ) : _)
  have hγ (s : ℝ) := hasMFDerivAt_timeDependentFlowOf_of_compactSpace hY (s := s₀) (t := s)
    (x := ((π / 2 : ℝ) : AddCircle (2 * π)))
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s ↦ (hγ s).continuousAt
  obtain ⟨Γ, ⟨hΓ₀, hΓ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * π)).existsUnique_continuousMap_lifts ⟨γ, hγc⟩ s₀ (π / 2)
      (by simp [γ, timeDependentFlowOf_self])
  have hΓγ (s : ℝ) : ((Γ s : ℝ) : AddCircle (2 * π)) =
      timeDependentFlowOf Y s₀ s ((π / 2 : ℝ) : AddCircle (2 * π)) :=
    congrFun hΓ s
  have hderiv (s : ℝ) : HasDerivAt Γ (liftField X (Γ s - π * ρ (intervalBaseOrbit C s))) s := by
    have h := (hγ s).congr_of_eventuallyEq (Eventually.of_forall hΓγ)
    convert AddCircle.hasDerivAt_of_hasMFDerivAt_coe_comp Γ.continuous.continuousAt h using 1
    rw [← hΓγ s]
    simp only [liftField, Y, continuationSpaceField_apply, circleRotatingContinuationField_apply,
      AddCircle.coe_sub]
  -- The lifted trajectory, read at the level `t` through the time coordinate.
  refine ⟨fun t ↦ Γ (intervalBaseTimeCoordinate t / C), hΓ₀, fun t ht ↦ ?_, fun t _ ↦ hΓγ _⟩
  have hβ : intervalBaseOrbit C (intervalBaseTimeCoordinate t / C) = t := by
    rw [intervalBaseOrbit_eq_intervalBaseOrbit_one, mul_div_cancel₀ _ hC.ne',
      intervalBaseOrbit_one_intervalBaseTimeCoordinate ht]
  refine ((hderiv _).comp t
    ((hasDerivAt_intervalBaseTimeCoordinate ht).div_const C)).congr_deriv ?_
  rw [hβ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

variable (hδ : 0 < δ) (hX : IsAdaptedPseudoGradient (circleCosTwo δ 0) X)

include hδ hX in
/-- An adapted pseudo-gradient of `δ cos (2 θ)` points forwards at `π / 4`, from the maximum `0`
to the minimum `π / 2`. -/
private theorem pos_liftField_pi_div_four : 0 < liftField X (π / 4) := by
  have hd := mvfderiv_circleCosTwo_coe δ 0 (π / 4)
  rw [sub_zero, show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, mul_one] at hd
  have hc : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(2 * δ)) ≠ 0 := fun h ↦ by
    have h₁ := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
    simp at h₁
    linarith
  have hne : mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleCosTwo δ 0) ((π / 4 : ℝ) : AddCircle (2 * π)) ≠ 0 := by
    rwa [Ne, ← mvfderiv_eq_zero_iff, hd]
  have h := hX.mvfderiv_apply_lt_zero _ hne
  rw [hd] at h
  -- On the tangent line `ℝ`, the differential `smulRight 1 (-2 δ)` is multiplication by `-2 δ`.
  have h' : liftField X (π / 4) * (-(2 * δ)) < 0 := h
  nlinarith

include hX in
/-- The lift `θ ↦ X θ` of the field to `ℝ` is Lipschitz and bounded. -/
private theorem exists_lipschitzWith_liftField_and_bound :
    ∃ (K : ℝ≥0) (L : ℝ), LipschitzWith K (liftField X) ∧ ∀ y : ℝ, |liftField X y| ≤ L := by
  have hXr : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun θ : AddCircle (2 * π) ↦ (X θ : ℝ) :=
    (AddCircle.contMDiff_totalSpace_mk_iff.1 hX.contMDiff).2
  have hw : ContDiff ℝ 1 (liftField X) :=
    (contMDiff_iff_contDiff.1 (hXr.comp (AddCircle.contMDiff_coe _ _))).of_le (by simp)
  have hper : Periodic (liftField X) (2 * π) := fun y ↦
    congrArg (fun θ : AddCircle (2 * π) ↦ (X θ : ℝ)) (AddCircle.coe_add_period (2 * π) y)
  obtain ⟨K, hK⟩ := hper.exists_lipschitzWith Real.two_pi_pos.ne' hw
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun θ : AddCircle (2 * π) ↦ (X θ : ℝ)) hXr.continuous.continuousOn
  exact ⟨K, L, hK, fun y ↦ hL _ (mem_univ _)⟩

include hδ hX in
/-- **The trajectory from the minimum `π / 2` reaches the maximum `π`.** Let `X` be a
pseudo-gradient adapted to `δ cos (2 θ)` with `δ > 0` and `ρ` smooth with `ρ(1/4) = 0` and
`ρ(5/6) = 1`. For some rate `C > 0`, the time-dependent flow of the space component of the rotating
continuation field along `π ρ`, from the time `U(1/4) / C` at which the base trajectory crosses the
level `1/4` to the time `U(5/6) / C` at which it crosses the level `5/6`, sends the minimum
`π / 2` of `δ cos (2 θ)` to the maximum `π` of `δ cos (2 (θ - π))`. -/
theorem exists_timeDependentFlowOf_circleRotatingContinuationField_eq (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ρ (1 / 4) = 0) (hρ₁ : ρ (5 / 6) = 1) :
    ∃ C > 0, timeDependentFlowOf
      (continuationSpaceField C (circleRotatingContinuationField X (fun t ↦ π * ρ t) C))
      (intervalBaseTimeCoordinate (1 / 4) / C) (intervalBaseTimeCoordinate (5 / 6) / C)
      (circleCosTwoMin 0 0) = circleCosTwoMax π 0 := by
  have hw := pos_liftField_pi_div_four hδ hX
  obtain ⟨K, L, hK, hL⟩ := exists_lipschitzWith_liftField_and_bound hX
  -- For each rate `C > 0`, a lifted trajectory `Θ C` from `π / 2`, and its angle `g C` at `5/6`.
  have hex (C : ℝ) (hC : 0 < C) := exists_lift_timeDependentFlowOf hX.contMDiff hρ hC
  choose! Θ hΘ₀ hΘ hΘc using hex
  set g : ℝ → ℝ := fun C ↦ Θ C (5 / 6)
  -- The angle at `5/6` depends continuously on the rate, by Grönwall's estimate.
  have hcont := continuousOn_apply_five_div_six hK hL hΘ₀ hΘ
  -- A bound for `|ρ'|` on `[1/4, 5/6]`.
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 5 / 6)).exists_bound_of_continuousOn
    ((hρ.continuous_deriv (by simp)).continuousOn)
  have hρd (t : ℝ) (_ : t ∈ Icc (1 / 4 : ℝ) (5 / 6)) : HasDerivAt ρ (deriv ρ t) t :=
    ((hρ.differentiable (by simp)) t).hasDerivAt
  -- For a small rate the trajectory is trapped beyond `π + π / 4` at the level `5/6`.
  set C₁ := liftField X (π / 4) / (π * |M| + 1)
  have hC₁ : 0 < C₁ := div_pos hw (by positivity)
  have hg₁ : π < g C₁ := by
    have htrap := pi_div_four_le_sub (hΘ C₁ hC₁) hC₁ hw hρd (fun t ht ↦ by
      have h := (Real.norm_eq_abs _ ▸ hM t ht).trans (le_abs_self M)
      rw [div_div_cancel₀ hw.ne']
      nlinarith [le_abs_self (deriv ρ t), Real.pi_pos, neg_abs_le (deriv ρ t)])
      (by rw [hΘ₀ C₁ hC₁, hρ₀, mul_zero, sub_zero]) (5 / 6) (by norm_num)
    simp only [g]
    rw [hρ₁, mul_one] at htrap
    linarith [Real.pi_pos]
  -- For a large rate the trajectory ends below `π`.
  set C₂ := C₁ + 6 * |L| + 1
  have hC₂ : 0 < C₂ := by positivity
  have hg₂ : g C₂ < π := by
    have h := abs_sub_le_of_hasDerivAt (hΘ C₂ hC₂) hC₂ hL
    rw [hΘ₀ C₂ hC₂] at h
    have hL' : 5 * L / C₂ * (5 / 6 - 1 / 4) < π / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hC₂]
      nlinarith [le_abs_self L, abs_nonneg L, Real.two_le_pi]
    simp only [g]
    linarith [le_abs_self (Θ C₂ (5 / 6) - π / 2)]
  -- By the intermediate value theorem some rate lands exactly on `π`.
  obtain ⟨C, hC, hgC⟩ := intermediate_value_Icc' (by linarith [abs_nonneg L] : C₁ ≤ C₂)
    (hcont.mono fun C hC ↦ hC₁.trans_le hC.1) ⟨hg₂.le, hg₁.le⟩
  have hC₀ : 0 < C := hC₁.trans_le hC.1
  refine ⟨C, hC₀, ?_⟩
  rw [circleCosTwoMin_def, circleCosTwoMax_def, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero,
    zero_add, add_zero, ← hΘc C hC₀ (5 / 6) (by norm_num)]
  exact congrArg _ hgC

include hδ hX in
/-- **A continuation trajectory from a minimum to a maximum.** Let `X` be a pseudo-gradient adapted
to `δ cos (2 θ)` with `δ > 0` and `ρ` smooth with `ρ = 0` for `t ≤ 1/3` and `ρ = 1` for `t ≥ 2/3`.
For some rate `C > 0`, the rotating continuation field along the half-turn `π ρ` has a trajectory
from `(π / 2, 0)` to `(π, 1)`: from the minimum `π / 2` of `δ cos (2 θ)`, of index `0`, to the
maximum `π` of `δ cos (2 (θ - π))`, of index `1`. -/
theorem exists_nonempty_morseContinuationSlice_circleRotatingContinuationField
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1 / 3, ρ t = 0) (hρ₁ : ∀ t ≥ 2 / 3, ρ t = 1) :
    ∃ C > 0, (morseContinuationSlice (circleRotatingContinuationField X (fun t ↦ π * ρ t) C)
      (circleCosTwoMin 0 0) (circleCosTwoMax π 0)).Nonempty := by
  obtain ⟨C, hC, hflow⟩ := exists_timeDependentFlowOf_circleRotatingContinuationField_eq hδ hX hρ
    (hρ₀ _ (by norm_num)) (hρ₁ _ (by norm_num))
  refine ⟨C, hC, ?_⟩
  set V := circleRotatingContinuationField X (fun t ↦ π * ρ t) C
  have hr₀ (t : ℝ) (ht : t ≤ 1 / 3) : π * ρ t = 0 := by rw [hρ₀ t ht, mul_zero]
  have hr₁ (t : ℝ) (ht : t ≥ 2 / 3) : π * ρ t = π := by rw [hρ₁ t ht, mul_one]
  have hV := isContinuationField_circleRotatingContinuationField (X := X) (by norm_num)
    (by norm_num) hr₀ hr₁ C
  have hVs :=
    contMDiff_circleRotatingContinuationField hX.contMDiff ((contDiff_const (c := π)).mul hρ) C
  have hY := contMDiff_continuationSpaceField (C := C) (V := V) (hVs.of_le (m := 1) (by simp))
  have hcomp := isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hY
  -- The window `[U(1/4) / C, U(5/6) / C]` contains the times at which the base trajectory crosses
  -- the levels `1/3` and `2/3`, between which the path moves.
  have hU {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : t < t') :
      intervalBaseTimeCoordinate t / C < intervalBaseTimeCoordinate t' / C :=
    div_lt_div_of_pos_right (strictMonoOn_intervalBaseTimeCoordinate ht ht' h) hC
  obtain ⟨σ, hσ⟩ := exists_intervalBaseOrbit_eq hC.ne' (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  have hX₀ := hX.circleRotatedField_circleCosTwo 0
  have hX₁ := hX.circleRotatedField_circleCosTwo π
  rw [hV.morseContinuationSlice_eq_preimage hX₀ hX₁ hC (hVs.of_le (by simp)) hσ
    (fun s hs ↦ continuationSpaceField_circleRotatingContinuationField_of_lt hC (by norm_num) hr₀
      hs)
    (fun s hs ↦ continuationSpaceField_circleRotatingContinuationField_of_gt hC (by norm_num) hr₁
      hs)
    (hU (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1 / 3))
    (hU (by norm_num) (by norm_num) (by norm_num : (2 / 3 : ℝ) < 5 / 6))]
  -- The point of the middle level on the trajectory through `π / 2` at the level `1/4`.
  refine ⟨timeDependentFlowOf (continuationSpaceField C V) (intervalBaseTimeCoordinate (1 / 4) / C)
    σ (circleCosTwoMin 0 0), ?_, ?_⟩
  · rw [mem_preimage, timeDependentFlowOf_symm hcomp hY]
    exact (hX₀.mem_unstableSet_inter_stableSet_self
      (mvfderiv_eq_zero_iff.1 (mem_criticalPoints.1 (circleCosTwoMin_mem_criticalPoints δ 0 0)))).1
  · rw [mem_preimage, timeDependentFlowOf_trans hcomp hY, hflow]
    exact (hX₁.mem_unstableSet_inter_stableSet_self
      (mvfderiv_eq_zero_iff.1 (mem_criticalPoints.1 (circleCosTwoMax_mem_criticalPoints δ π 0)))).2

include hδ hX in
/-- **Slice-wise Morse–Smale paths need not give transverse continuations.** Let `X` be a
pseudo-gradient adapted to `δ cos (2 θ)` with `δ > 0` and `ρ` smooth with `ρ = 0` for `t ≤ 1/3`
and `ρ = 1` for `t ≥ 2/3`. Every rotation of `X` is a Morse–Smale pseudo-gradient, but for some
rate `C > 0` the rotating continuation along the half-turn `π ρ`, from the rotation of `X` by `0`
to its rotation by `π`, is not transverse: it has a trajectory from a critical point of index `0` to
one of index `1`. -/
theorem exists_not_isTransverseContinuation_circleRotatingContinuationField
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1 / 3, ρ t = 0) (hρ₁ : ∀ t ≥ 2 / 3, ρ t = 1) :
    ∃ C > 0, ¬IsTransverseContinuation C (circleRotatingContinuationField X (fun t ↦ π * ρ t) C)
      (hX.circleRotatedField_circleCosTwo 0) (hX.circleRotatedField_circleCosTwo π) := by
  obtain ⟨C, hC, hne⟩ :=
    exists_nonempty_morseContinuationSlice_circleRotatingContinuationField hδ hX hρ hρ₀ hρ₁
  refine ⟨C, hC, fun hT ↦ ?_⟩
  have hV := isContinuationField_circleRotatingContinuationField (X := X)
    (r := fun t ↦ π * ρ t) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
    (fun t ht ↦ by rw [hρ₀ t ht, mul_zero]) (fun t ht ↦ by rw [hρ₁ t ht, mul_one]) C
  have h := hT.morseContinuationSlice_eq_empty hV hC
    (contMDiff_circleRotatingContinuationField hX.contMDiff ((contDiff_const (c := π)).mul hρ) C)
    (isMorse_circleCosTwo hδ.ne' 0) (isMorse_circleCosTwo hδ.ne' π) (circleCosTwoMin 0 0)
    (circleCosTwoMaxCrit δ π 0) (by
      rw [manifoldMorseIndex_circleCosTwoMin hδ, manifoldMorseIndex_circleCosTwoMaxCrit hδ]
      exact zero_lt_one)
  rw [coe_circleCosTwoMaxCrit] at h
  exact hne.ne_empty h

end IsAdaptedPseudoGradient

end TauCeti
