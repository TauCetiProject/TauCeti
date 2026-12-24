/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Analysis.OptimalControl.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.OptimalControl.Trajectory

/-!
# Localizing a control problem to a closed ball

Pontryagin's maximum principle assumes the dynamics `f` and the running cost `L` are continuous on
`ℝⁿ × U` and continuously differentiable in the state, but gives no global Lipschitz bound or
growth bound in the state. The existence, uniqueness and Grönwall estimates for trajectories, and
the first-order expansion of needle variations built on them, need such bounds. The standard remedy
is to change `f` and `L` far from the trajectory under study: `P.localize R` precomposes them in
the state with the radial retraction `TauCeti.radialRetraction R` onto the closed ball of radius
`R` about the origin. In `ℝⁿ` this retraction is the nearest-point projection onto the ball.

The localized problem keeps the control set, the terminal cost and the terminal time. For
`0 ≤ R`, its dynamics and running cost are continuous on `ℝⁿ × U` and bounded when `f` and `L` are
continuous on the closed ball times a compact `U`. If `U` is compact and `f(·, u)`, `L(·, u)`
have derivatives on the closed ball depending continuously on `(x, u)`, they are Lipschitz in the
state with some constant uniform in the control; a `K`-Lipschitz bound on the closed ball becomes a
global `2K`-Lipschitz bound.
They agree with `f` and `L` on the closed ball and have the same derivatives on the open ball.
Consequently the admissible pairs of `P` and of `P.localize R` whose trajectories stay in the
closed ball on `[t, T]` are the same, with the same costs.

## Main definitions

* `TauCeti.ControlProblem.localize`: the control problem whose dynamics and running cost are
  those of `P` precomposed with the radial retraction onto the closed ball of radius `R`.

## Main statements

* `TauCeti.ControlProblem.continuousOn_localize_f`,
  `TauCeti.ControlProblem.exists_forall_norm_localize_f_le` and
  `TauCeti.ControlProblem.exists_lipschitzWith_localize_f`: the localized dynamics is continuous
  on `ℝⁿ × U`, bounded, and Lipschitz in the state uniformly in the control; likewise for the
  running cost.
* `TauCeti.ControlProblem.hasFDerivAt_localize_f_iff`: on the open ball, the localized dynamics
  has the derivatives of `f`; likewise for the running cost.
* `TauCeti.ControlProblem.exists_isAdmissiblePair_localize`: if `U` is compact, `f` and `L` are
  continuous on the closed ball times `U` and `f` is Lipschitz in the state on the closed ball
  uniformly in the control, every measurable control with values in `U` has a trajectory of the
  localized problem.
* `TauCeti.ControlProblem.isAdmissiblePair_localize_iff` and
  `TauCeti.ControlProblem.cost_localize`: a pair whose trajectory stays in the closed ball on
  `[t, T]` is admissible for `P.localize R` exactly when it is admissible for `P`, and its cost is
  the same for both problems.

## References

* L. C. Evans, *An Introduction to Mathematical Optimal Control Theory*, lecture notes, version
  0.2, University of California, Berkeley, Appendix A.
* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §3.3.1 and §4.2.
-/

public section

open Function Metric Set
open scoped NNReal

namespace TauCeti.ControlProblem

variable {n m : ℕ} (P : ControlProblem n m) (R : ℝ)

/-- The localization of `P` to the closed ball of radius `R` about the origin: the dynamics and the
running cost are precomposed in the state with the radial retraction onto that ball, and the
control set, the terminal cost and the terminal time are those of `P`. -/
noncomputable def localize : ControlProblem n m where
  U := P.U
  f x u := P.f (radialRetraction R x) u
  L x u := P.L (radialRetraction R x) u
  g := P.g
  T := P.T

@[simp] theorem localize_U : (P.localize R).U = P.U := (rfl)

@[simp] theorem localize_f (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (P.localize R).f x u = P.f (radialRetraction R x) u := (rfl)

@[simp] theorem localize_L (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (P.localize R).L x u = P.L (radialRetraction R x) u := (rfl)

@[simp] theorem localize_g : (P.localize R).g = P.g := (rfl)

@[simp] theorem localize_T : (P.localize R).T = P.T := (rfl)

variable {P R} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)}

/-! ### Agreement on the ball -/

/-- On the closed ball of radius `R`, the localized dynamics is the dynamics of `P`. -/
theorem localize_f_of_mem_closedBall (hx : x ∈ closedBall 0 R) (u : EuclideanSpace ℝ (Fin m)) :
    (P.localize R).f x u = P.f x u := by
  rw [localize_f, radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hx)]

/-- On the closed ball of radius `R`, the localized running cost is the running cost of `P`. -/
theorem localize_L_of_mem_closedBall (hx : x ∈ closedBall 0 R) (u : EuclideanSpace ℝ (Fin m)) :
    (P.localize R).L x u = P.L x u := by
  rw [localize_L, radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hx)]

/-- On the open ball of radius `R`, the localized dynamics has the derivatives of the dynamics of
`P`, since the two agree near every point of the open ball. -/
theorem hasFDerivAt_localize_f_iff (hx : x ∈ ball 0 R)
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} :
    HasFDerivAt (fun x ↦ (P.localize R).f x u) D x ↔ HasFDerivAt (fun x ↦ P.f x u) D x := by
  refine Filter.EventuallyEq.hasFDerivAt_iff ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz using
    localize_f_of_mem_closedBall (ball_subset_closedBall hz) u

/-- On the open ball of radius `R`, the localized running cost has the derivatives of the running
cost of `P`, since the two agree near every point of the open ball. -/
theorem hasFDerivAt_localize_L_iff (hx : x ∈ ball 0 R)
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} :
    HasFDerivAt (fun x ↦ (P.localize R).L x u) D x ↔ HasFDerivAt (fun x ↦ P.L x u) D x := by
  refine Filter.EventuallyEq.hasFDerivAt_iff ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz using
    localize_L_of_mem_closedBall (ball_subset_closedBall hz) u

/-! ### Continuity, bounds and Lipschitz bounds -/

/-- The localized dynamics is continuous on `ℝⁿ × U` as soon as the dynamics of `P` is continuous
on the closed ball of radius `R` times `U`. -/
theorem continuousOn_localize_f (hR : 0 ≤ R)
    (hf : ContinuousOn (uncurry P.f) (closedBall 0 R ×ˢ P.U)) :
    ContinuousOn (uncurry (P.localize R).f) (univ ×ˢ (P.localize R).U) :=
  hf.comp (((lipschitzWith_radialRetraction hR).continuous.prodMap continuous_id).continuousOn)
    fun z hz ↦ ⟨radialRetraction_mem_closedBall hR z.1, hz.2⟩

/-- The localized running cost is continuous on `ℝⁿ × U` as soon as the running cost of `P` is
continuous on the closed ball of radius `R` times `U`. -/
theorem continuousOn_localize_L (hR : 0 ≤ R)
    (hL : ContinuousOn (uncurry P.L) (closedBall 0 R ×ˢ P.U)) :
    ContinuousOn (uncurry (P.localize R).L) (univ ×ˢ (P.localize R).U) :=
  hL.comp (((lipschitzWith_radialRetraction hR).continuous.prodMap continuous_id).continuousOn)
    fun z hz ↦ ⟨radialRetraction_mem_closedBall hR z.1, hz.2⟩

/-- If `U` is compact and the dynamics of `P` is continuous on the closed ball of radius `R` times
`U`, the localized dynamics is bounded on `ℝⁿ × U`. -/
theorem exists_forall_norm_localize_f_le (hU : IsCompact P.U) (hR : 0 ≤ R)
    (hf : ContinuousOn (uncurry P.f) (closedBall 0 R ×ˢ P.U)) :
    ∃ M, ∀ x, ∀ u ∈ (P.localize R).U, ‖(P.localize R).f x u‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 R).prod hU).exists_bound_of_continuousOn hf
  exact ⟨M, fun x u hu ↦ hM (_, u) ⟨radialRetraction_mem_closedBall hR x, hu⟩⟩

/-- If `U` is compact and the running cost of `P` is continuous on the closed ball of radius `R`
times `U`, the localized running cost is bounded on `ℝⁿ × U`. -/
theorem exists_forall_abs_localize_L_le (hU : IsCompact P.U) (hR : 0 ≤ R)
    (hL : ContinuousOn (uncurry P.L) (closedBall 0 R ×ˢ P.U)) :
    ∃ M, ∀ x, ∀ u ∈ (P.localize R).U, |(P.localize R).L x u| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 R).prod hU).exists_bound_of_continuousOn hL
  exact ⟨M, fun x u hu ↦ hM (_, u) ⟨radialRetraction_mem_closedBall hR x, hu⟩⟩

/-- If every `f(·, u)`, `u ∈ U`, is `K`-Lipschitz on the closed ball of radius `R`, every
localized `f(·, u)` is `2K`-Lipschitz on the whole space. -/
theorem lipschitzWith_localize_f (hR : 0 ≤ R) {K : ℝ≥0}
    (hK : ∀ u ∈ P.U, LipschitzOnWith K (fun x ↦ P.f x u) (closedBall 0 R)) :
    ∀ u ∈ (P.localize R).U, LipschitzWith (K * 2) fun x ↦ (P.localize R).f x u :=
  fun u hu ↦ (hK u hu).comp_radialRetraction hR

/-- If every `L(·, u)`, `u ∈ U`, is `K`-Lipschitz on the closed ball of radius `R`, every
localized `L(·, u)` is `2K`-Lipschitz on the whole space. -/
theorem lipschitzWith_localize_L (hR : 0 ≤ R) {K : ℝ≥0}
    (hK : ∀ u ∈ P.U, LipschitzOnWith K (fun x ↦ P.L x u) (closedBall 0 R)) :
    ∀ u ∈ (P.localize R).U, LipschitzWith (K * 2) fun x ↦ (P.localize R).L x u :=
  fun u hu ↦ (hK u hu).comp_radialRetraction hR

/-- Let `U` be compact. If on the closed ball of radius `R` every `f(·, u)`, `u ∈ U`, has
derivative `D x u` and `(x, u) ↦ D x u` is continuous on the closed ball times `U`, the localized
dynamics is Lipschitz in the state, uniformly in the control. -/
theorem exists_lipschitzWith_localize_f (hU : IsCompact P.U) (hR : 0 ≤ R)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hfD : ∀ u ∈ P.U, ∀ x ∈ closedBall 0 R,
      HasFDerivWithinAt (fun x ↦ P.f x u) (D x u) (closedBall 0 R) x)
    (hD : ContinuousOn (uncurry D) (closedBall 0 R ×ˢ P.U)) :
    ∃ K : ℝ≥0, ∀ u ∈ (P.localize R).U, LipschitzWith K fun x ↦ (P.localize R).f x u := by
  obtain ⟨K, hK⟩ := (convex_closedBall 0 R).exists_forall_lipschitzOnWith_of_hasFDerivWithinAt
    (isCompact_closedBall 0 R) hU hfD hD
  exact ⟨K * 2, lipschitzWith_localize_f hR hK⟩

/-- Let `U` be compact. If on the closed ball of radius `R` every `L(·, u)`, `u ∈ U`, has
derivative `D x u` and `(x, u) ↦ D x u` is continuous on the closed ball times `U`, the localized
running cost is Lipschitz in the state, uniformly in the control. -/
theorem exists_lipschitzWith_localize_L (hU : IsCompact P.U) (hR : 0 ≤ R)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hLD : ∀ u ∈ P.U, ∀ x ∈ closedBall 0 R,
      HasFDerivWithinAt (fun x ↦ P.L x u) (D x u) (closedBall 0 R) x)
    (hD : ContinuousOn (uncurry D) (closedBall 0 R ×ˢ P.U)) :
    ∃ K : ℝ≥0, ∀ u ∈ (P.localize R).U, LipschitzWith K fun x ↦ (P.localize R).L x u := by
  obtain ⟨K, hK⟩ := (convex_closedBall 0 R).exists_forall_lipschitzOnWith_of_hasFDerivWithinAt
    (isCompact_closedBall 0 R) hU hLD hD
  exact ⟨K * 2, lipschitzWith_localize_L hR hK⟩

/-! ### Admissible pairs and costs -/

/-- Carathéodory existence for the localized problem. Let `U` be compact, let `f` and `L` be
continuous on the closed ball of radius `R` times `U`, and let every `f(·, u)`, `u ∈ U`, be
`K`-Lipschitz on the closed ball. Then every measurable control with values in `U` has, from every
initial time and state, a trajectory making it an admissible pair of the localized problem. If
`f(·, u)` has derivatives on the closed ball depending continuously on `(x, u)`, such a `K` is
given by `Convex.exists_forall_lipschitzOnWith_of_hasFDerivWithinAt`. -/
theorem exists_isAdmissiblePair_localize (hU : IsCompact P.U) (hR : 0 ≤ R)
    (hf : ContinuousOn (uncurry P.f) (closedBall 0 R ×ˢ P.U))
    (hL : ContinuousOn (uncurry P.L) (closedBall 0 R ×ˢ P.U)) {K : ℝ≥0}
    (hK : ∀ u ∈ P.U, LipschitzOnWith K (fun x ↦ P.f x u) (closedBall 0 R)) (hα : Measurable α)
    (hαU : ∀ s, α s ∈ P.U) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y, (P.localize R).IsAdmissiblePair t x α y :=
  exists_isAdmissiblePair (by rwa [localize_U]) (continuousOn_localize_f hR hf)
    (continuousOn_localize_L hR hL) (lipschitzWith_localize_f hR hK) hα
    (by simpa only [localize_U] using hαU) t x

/-- A pair whose trajectory stays in the closed ball of radius `R` on `[t, T]` is admissible for
the localized problem exactly when it is admissible for `P`. -/
theorem isAdmissiblePair_localize_iff (hy : MapsTo y (Icc t P.T) (closedBall 0 R)) :
    (P.localize R).IsAdmissiblePair t x α y ↔ P.IsAdmissiblePair t x α y := by
  have hf : EqOn (fun s ↦ (P.localize R).f (y s) (α s)) (fun s ↦ P.f (y s) (α s)) (Icc t P.T) :=
    fun s hs ↦ localize_f_of_mem_closedBall (hy hs) (α s)
  have hL : EqOn (fun s ↦ (P.localize R).L (y s) (α s)) (fun s ↦ P.L (y s) (α s)) (Icc t P.T) :=
    fun s hs ↦ localize_L_of_mem_closedBall (hy hs) (α s)
  have hint {s : ℝ} (hs : s ∈ Icc t P.T) :
      ∫ r in t..s, (P.localize R).f (y r) (α r) = ∫ r in t..s, P.f (y r) (α r) :=
    intervalIntegral.integral_congr (hf.mono (uIcc_subset_Icc ⟨le_rfl, hs.1.trans hs.2⟩ hs))
  constructor
  · intro h
    exact ⟨h.measurable, h.mem, h.continuousOn, h.integrableOn_f.congr_fun hf measurableSet_Icc,
      h.integrableOn_L.congr_fun hL measurableSet_Icc,
      fun s hs ↦ (h.eq_integral s hs).trans (by rw [hint hs])⟩
  · intro h
    exact ⟨h.measurable, h.mem, h.continuousOn,
      h.integrableOn_f.congr_fun hf.symm measurableSet_Icc,
      h.integrableOn_L.congr_fun hL.symm measurableSet_Icc,
      fun s hs ↦ (h.eq_integral s hs).trans (by rw [localize_T] at hs; rw [hint hs])⟩

/-- For `t ≤ T`, a pair whose trajectory stays in the closed ball of radius `R` on `[t, T]` has the
same cost for the localized problem as for `P`. -/
theorem cost_localize (ht : t ≤ P.T) (hy : MapsTo y (Icc t P.T) (closedBall 0 R)) :
    (P.localize R).cost t α y = P.cost t α y := by
  rw [cost_def, cost_def, localize_T, localize_g]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦
    localize_L_of_mem_closedBall (hy (by rwa [uIcc_of_le ht] at hs)) (α s)

end TauCeti.ControlProblem
