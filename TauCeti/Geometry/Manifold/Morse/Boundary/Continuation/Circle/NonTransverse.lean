/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.RotatingField
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transverse
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.Morse.CircleContinuation.Basic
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
`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Rotating`, where it is shown to be
transverse (`eventually_isTransverseContinuation_circleRotatingContinuationField_add_pi`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`): the trajectory leaving the minimum `q₀ = π / 2` of
`f_0` drifts by little across the window where `r` varies. Slowing the rate down instead, the
rotation drags that trajectory along. Write `θ(t)` for the lifted angle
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

variable {w r : ℝ → ℝ}

/-- On `[1/4, 5/6]` the factor `t (1 - t²)` is at least `1 / 5`. -/
private theorem one_fifth_le_mul_one_sub_sq {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (5 / 6)) :
    1 / 5 ≤ t * (1 - t ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2), ht.1, ht.2]

/-- The window `[1/4, 5/6]` lies in `(0, 1)`. -/
private theorem Icc_subset_Ioo_zero_one : Icc (1 / 4 : ℝ) (5 / 6) ⊆ Ioo 0 1 :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

/-- **Trapping.** Let `ρ(1/4) = 0` and `ρ(5/6) = 1`, and let the rate `C > 0` be so small that
`π |ρ'| C < w (π / 4)` on `[1/4, 5/6]`. A solution of `θ' = (w (θ - π ρ(t)) / C) / (t (1 - t²))`
with `θ(1/4) = π / 2` ends beyond `π` at the level `5/6`: its relative angle `θ - π ρ` can only
cross `π / 4` upwards, so it stays at least `π / 4`. -/
private theorem pi_lt_apply_five_div_six {ρ Θ : ℝ → ℝ} {C : ℝ}
    (hρ : ∀ t ∈ Icc (1 / 4 : ℝ) (5 / 6), HasDerivAt ρ (deriv ρ t) t)
    (hρw : ∀ t ∈ Icc (1 / 4 : ℝ) (5 / 6), π * |deriv ρ t| * C < w (π / 4)) (hC : 0 < C)
    (hρ₀ : ρ (1 / 4) = 0) (hρ₁ : ρ (5 / 6) = 1) (hΘ₀ : Θ (1 / 4) = π / 2)
    (hΘ : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Θ (w (Θ t - π * ρ t) / C / (t * (1 - t ^ 2))) t) :
    π < Θ (5 / 6) := by
  have htrap := le_sub_of_hasDerivWithinAt_div_mul_one_sub_sq (w := fun y ↦ w y / C)
    (r := fun t ↦ π * ρ t) (r' := fun t ↦ π * deriv ρ t) (c := π / 4) (by norm_num)
    (by norm_num) (fun t ht ↦ (hρ t ht).const_mul π) (fun t ht ↦ by
      have hm₀ := (one_fifth_le_mul_one_sub_sq ht).trans_lt' (by norm_num : (0 : ℝ) < 1 / 5)
      have hm₁ : t * (1 - t ^ 2) ≤ 1 := by nlinarith [ht.1, ht.2]
      calc π * deriv ρ t * (t * (1 - t ^ 2)) ≤ π * |deriv ρ t| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le) hm₁ hm₀.le
              (by positivity)
        _ < w (π / 4) / C := by rw [mul_one, lt_div_iff₀ hC]; exact hρw t ht)
    (fun t ht ↦ (hΘ t (Icc_subset_Ioo_zero_one ht)).hasDerivWithinAt)
    (by simp only [hΘ₀, hρ₀, mul_zero, sub_zero]; linarith [Real.pi_pos]) (5 / 6)
    ⟨by norm_num, le_rfl⟩
  simp only [hρ₁, mul_one] at htrap
  linarith [Real.pi_pos]

/-- **Small drift.** If `|w| ≤ L`, a solution of `θ' = (w (θ - r t) / C) / (t (1 - t²))` moves by
at most `(5 L / C) (5/6 - 1/4)` between the levels `1/4` and `5/6`: by Grönwall's estimate, it
stays that close to the constant solution of the zero field. -/
private theorem abs_sub_le_of_hasDerivAt {Θ : ℝ → ℝ} {C L : ℝ} (hC : 0 < C)
    (hL : ∀ y, |w y| ≤ L)
    (hΘ : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Θ (w (Θ t - r t) / C / (t * (1 - t ^ 2))) t) :
    |Θ (5 / 6) - Θ (1 / 4)| ≤ L / C / (1 / 5) * (5 / 6 - 1 / 4) := by
  have h := abs_sub_le_gronwallBound_of_hasDerivWithinAt_div_mul_one_sub_sq
    (w₁ := fun y ↦ w y / C) (w₂ := fun _ ↦ 0) (Θ₂ := fun _ ↦ Θ (1 / 4)) (ε := L / C)
    (by norm_num) (fun t ht ↦ one_fifth_le_mul_one_sub_sq ht) (LipschitzWith.const 0)
    (fun y ↦ by
      rw [sub_zero, abs_div, abs_of_pos hC]
      exact div_le_div_of_nonneg_right (hL y) hC.le)
    (fun t ht ↦ (hΘ t (Icc_subset_Ioo_zero_one ht)).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivWithinAt_const _ _ _).congr_deriv (zero_div _).symm) (5 / 6)
    ⟨by norm_num, le_rfl⟩
  rw [sub_self, abs_zero, NNReal.coe_zero, zero_div] at h
  simpa only [gronwallBound_K0, zero_add] using h

/-- **The angle at the level `5/6` depends continuously on the rate.** For a family of solutions
`Θ C` of `θ' = (w (θ - r t) / C) / (t (1 - t²))`, `C > 0`, all with the same value at the level
`1/4`, the value at the level `5/6` is continuous in `C`, when `w` is Lipschitz and bounded: by
Grönwall's estimate, since the fields at the rates `C` and `C'` differ by at most
`L |1 / C' - 1 / C|`. -/
private theorem continuousOn_apply_five_div_six {K : ℝ≥0} (hK : LipschitzWith K w) {L : ℝ}
    (hL : ∀ y, |w y| ≤ L) {Θ : ℝ → ℝ → ℝ} {θ₀ : ℝ} (hΘ₀ : ∀ C, 0 < C → Θ C (1 / 4) = θ₀)
    (hΘ : ∀ C, 0 < C → ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (Θ C) (w (Θ C t - r t) / C / (t * (1 - t ^ 2))) t) :
    ContinuousOn (fun C ↦ Θ C (5 / 6)) (Ioi 0) := fun C (hC : 0 < C) ↦ by
  have hKC : LipschitzWith (K * (C⁻¹).toNNReal) fun y ↦ w y / C :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.2 hC.le), Real.dist_eq, ← sub_div,
        abs_div, abs_of_pos hC, ← Real.dist_eq, div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hK.dist_le_mul x y) (inv_nonneg.2 hC.le)
  set G : ℝ → ℝ := fun C' ↦ gronwallBound 0 ((K * (C⁻¹).toNNReal : ℝ≥0) / (1 / 5))
    (L * |1 / C' - 1 / C| / (1 / 5)) (5 / 6 - 1 / 4)
  have hG (C' : ℝ) (hC' : 0 < C') : dist (Θ C' (5 / 6)) (Θ C (5 / 6)) ≤ G C' := by
    have hε (y : ℝ) : |w y / C' - w y / C| ≤ L * |1 / C' - 1 / C| := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (w y) C, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hL y) (abs_nonneg _)
    have h := abs_sub_le_gronwallBound_of_hasDerivWithinAt_div_mul_one_sub_sq
      (w₁ := fun y ↦ w y / C') (by norm_num) (fun t ht ↦ one_fifth_le_mul_one_sub_sq ht) hKC hε
      (fun t ht ↦ (hΘ C' hC' t (Icc_subset_Ioo_zero_one ht)).hasDerivWithinAt)
      (fun t ht ↦ (hΘ C hC t (Icc_subset_Ioo_zero_one ht)).hasDerivWithinAt) (5 / 6)
      ⟨by norm_num, le_rfl⟩
    rwa [hΘ₀ C' hC', hΘ₀ C hC, sub_self, abs_zero, ← Real.dist_eq] at h
  -- The Grönwall bound tends to `0` with the difference `L |1 / C' - 1 / C|` of the fields.
  have hG₀ : Tendsto G (𝓝[Ioi 0] C) (𝓝 0) := by
    have h : ContinuousAt (fun C' : ℝ ↦ L * |1 / C' - 1 / C| / (1 / 5)) C :=
      (continuousAt_const.mul (((continuousAt_const.div continuousAt_id hC.ne').sub
        continuousAt_const).abs)).div_const _
    have hε : Tendsto (fun C' : ℝ ↦ L * |1 / C' - 1 / C| / (1 / 5)) (𝓝[Ioi 0] C) (𝓝 0) := by
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have h₁ := ((gronwallBound_continuous_ε 0 ((K * (C⁻¹).toNNReal : ℝ≥0) / (1 / 5))
      (5 / 6 - 1 / 4)).tendsto 0).comp hε
    rwa [gronwallBound_ε0_δ0] at h₁
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (by filter_upwards [self_mem_nhdsWithin] with C' hC' using hG C' hC') hG₀)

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
`θ' = (X (θ - π ρ(t)) / C) / (t (1 - t²))` on `(0, 1)`. -/
private theorem exists_lift_timeDependentFlowOf
    (hXs : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      fun θ ↦ (⟨θ, X θ⟩ : TangentBundle 𝓘(ℝ) (AddCircle (2 * π))))
    (hρ : ContDiff ℝ ∞ ρ) (hC : 0 < C) :
    ∃ Θ : ℝ → ℝ, Θ (1 / 4) = π / 2 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Θ
        (liftField X (Θ t - π * ρ t) / C / (t * (1 - t ^ 2))) t) ∧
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
  have e (v : ℝ) : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(2 * δ)) v = v * (-(2 * δ)) := by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, smul_eq_mul]
  have h' : liftField X (π / 4) * (-(2 * δ)) < 0 := e (liftField X (π / 4)) ▸ h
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
  have hg₁ : π < g C₁ := pi_lt_apply_five_div_six hρd (fun t ht ↦ by
      have h : |deriv ρ t| ≤ |M| := (Real.norm_eq_abs _ ▸ hM t ht).trans (le_abs_self M)
      calc π * |deriv ρ t| * C₁ ≤ π * |M| * C₁ := by gcongr
        _ < (π * |M| + 1) * C₁ := by gcongr; linarith
        _ = liftField X (π / 4) := mul_div_cancel₀ _ (by positivity))
    hC₁ hρ₀ hρ₁ (hΘ₀ C₁ hC₁) (hΘ C₁ hC₁)
  -- For a large rate the trajectory ends below `π`.
  set C₂ := C₁ + 6 * |L| + 1
  have hC₂ : 0 < C₂ := by positivity
  have hg₂ : g C₂ < π := by
    have h := abs_sub_le_of_hasDerivAt hC₂ hL (hΘ C₂ hC₂)
    rw [hΘ₀ C₂ hC₂] at h
    have hL' : L / C₂ / (1 / 5) * (5 / 6 - 1 / 4) < π / 2 := by
      rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hC₂ (by norm_num))]
      nlinarith [le_abs_self L, abs_nonneg L, Real.two_le_pi, hC₁]
    simp only [g]
    linarith [le_abs_self (Θ C₂ (5 / 6) - π / 2)]
  -- By the intermediate value theorem some rate lands exactly on `π`.
  obtain ⟨C, hC, hgC⟩ := intermediate_value_Icc' (by linarith [abs_nonneg L] : C₁ ≤ C₂)
    (hcont.mono fun C hC ↦ hC₁.trans_le hC.1) ⟨hg₂.le, hg₁.le⟩
  have hC₀ : 0 < C := hC₁.trans_le hC.1
  refine ⟨C, hC₀, ?_⟩
  have hflow := hΘc C hC₀ (5 / 6) (by norm_num)
  rw [show Θ C (5 / 6) = π from hgC] at hflow
  simpa [circleCosTwoMin_def, circleCosTwoMax_def] using hflow.symm

/-- Along the half-turn `π ρ`, with `ρ = 0` for `t ≤ 1/3` and `ρ = 1` for `t ≥ 2/3`, the rotating
field is a continuation field from the rotation of `X` by `0` to its rotation by `π`. -/
private theorem isContinuationField_halfTurn (hρ₀ : ∀ t ≤ 1 / 3, ρ t = 0)
    (hρ₁ : ∀ t ≥ 2 / 3, ρ t = 1) (C : ℝ) :
    IsContinuationField (circleRotatedField X 0) (circleRotatedField X π) C
      (circleRotatingContinuationField X (fun t ↦ π * ρ t) C) :=
  isContinuationField_circleRotatingContinuationField (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1) (fun t ht ↦ by rw [hρ₀ t ht, mul_zero])
    (fun t ht ↦ by rw [hρ₁ t ht, mul_one]) C

include hX in
/-- For smooth `ρ`, the rotating field along the half-turn `π ρ` is smooth. -/
private theorem contMDiff_halfTurn (hρ : ContDiff ℝ ∞ ρ) (C : ℝ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent ∞ fun z ↦
      (⟨z, circleRotatingContinuationField X (fun t ↦ π * ρ t) C z⟩ :
        TangentBundle (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (2 * π) × ℝ)) :=
  contMDiff_circleRotatingContinuationField hX.contMDiff ((contDiff_const (c := π)).mul hρ) C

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
  have hV := isContinuationField_halfTurn (X := X) hρ₀ hρ₁ C
  have hVs := contMDiff_halfTurn hX hρ C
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
  have h := hT.morseContinuationSlice_eq_empty (isContinuationField_halfTurn hρ₀ hρ₁ C) hC
    (contMDiff_halfTurn hX hρ C)
    (isMorse_circleCosTwo hδ.ne' 0) (isMorse_circleCosTwo hδ.ne' π) (circleCosTwoMin 0 0)
    (circleCosTwoMaxCrit δ π 0) (by
      rw [manifoldMorseIndex_circleCosTwoMin hδ, manifoldMorseIndex_circleCosTwoMaxCrit hδ]
      exact zero_lt_one)
  rw [coe_circleCosTwoMaxCrit] at h
  exact hne.ne_empty h

end IsAdaptedPseudoGradient

end TauCeti
