/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Path.TrajectorySection
import TauCeti.Analysis.ODE.HyperbolicDecay
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Manifold.Sobolev.Path.ContinuousTube
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Trajectories between hyperbolic zeros are Sobolev paths

Let `N` be a Hausdorff smooth manifold without boundary, modelled on a finite-dimensional space `E`,
and let `X s` be a `C¹` vector field on `N` depending on the time `s`, equal near `-∞` to a field
`X⁻` vanishing at `x` and near `+∞` to a field `X⁺` vanishing at `y`. Suppose that the
linearizations of `X⁻` at `x` and of `X⁺` at `y` are hyperbolic. A trajectory of `X` is a path
`β : ℝ → N` with `β' s = X s (β s)` for all `s`.

* A trajectory converging to `x` at `-∞` and to `y` at `+∞` converges exponentially fast: in every
  tube containing its graph it is given by a path `ξ` in `E` which is `O(e^{-δ |s|})` for some
  `δ > 0`, and so is `ξ'` (`TauCeti.IsPathTube.exists_isBigO_exp_symm_apply_snd`).
* Such a trajectory therefore belongs to the Banach manifold `P^{1,p}(x, y)` of Sobolev paths, for
  every `1 ≤ p < ∞` (`TauCeti.SobolevPathSpace.exists_coe_eq_iff_tendsto`).

So the trajectories from `x` to `y`, which are defined by a differential equation and by limits at
`±∞`, are exactly the zeros of the trajectory section of `X` on `P^{1,p}(x, y)`
(`TauCeti.SobolevPathSpace.exists_trajectorySection_eq_zero_iff`). In particular this set of zeros
does not depend on `p`, and no trajectory is missed by the description of the space of trajectories
as the zero set of a section with Fredholm derivative. For minus the gradient of a function `f` on a
Riemannian manifold, a critical point of `f` is a hyperbolic zero when it is nondegenerate.

## Main results

* `TauCeti.IsPathTube.tendsto_symm_apply_snd_atBot`,
  `TauCeti.IsPathTube.tendsto_symm_apply_snd_atTop`: in a tube from `x` to `y`, a path
  tending to `x` at `-∞`, or to `y` at `+∞`, tends to the origin there.
* `TauCeti.IsPathTube.exists_isBigO_exp_symm_apply_snd`: exponential convergence of trajectories.
* `TauCeti.SobolevPathSpace.exists_coe_eq_iff_tendsto`,
  `TauCeti.SobolevPathSpace.exists_coe_eq_iff_tendsto_of_isMIntegralCurve`: a trajectory is a
  Sobolev path from `x` to `y` exactly when it tends to `x` at `-∞` and to `y` at `+∞`.
* `TauCeti.SobolevPathSpace.exists_trajectorySection_eq_zero_iff`: the trajectories from `x` to `y`
  are the zeros of the trajectory section.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set TauCeti.WeakDerivStep
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

/-! ### Paths and trajectories in a tube -/

namespace IsPathTube

section Coordinates

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {x y : N}
  {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)} {β : ℝ → N}

/-- Let the truncation of the time to the interval where a tube varies be eventually equal to `c`,
and let the tube send `(c, 0)` to `(c, n)`. Then a path in the tube tending to `n` tends to the
origin in the coordinates of the tube. -/
private theorem tendsto_symm_apply_snd (h : IsPathTube J x y Θ) {a b c : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) {l : Filter ℝ}
    (hl : ∀ᶠ s in l, max a (min b s) = c) {n : N} (hc : Θ (c, 0) = (c, n))
    (hβ : ∀ᶠ s in l, (s, β s) ∈ Θ.target) (hn : Tendsto β l (𝓝 n)) :
    Tendsto (fun s ↦ (Θ.symm (s, β s)).2) l (𝓝 0) := by
  have hmem : (c, n) ∈ Θ.target := hc ▸ Θ.map_source (h.mk_zero_mem c)
  have hlim : Tendsto (fun s ↦ (Θ.symm (c, β s)).2) l (𝓝 0) := by
    have h₀ : (Θ.symm (c, n)).2 = 0 := by rw [← hc, Θ.left_inv (h.mk_zero_mem c)]
    rw [← h₀]
    exact (continuousAt_snd.comp (Θ.symm.continuousAt hmem)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hn)
  refine hlim.congr' ?_
  filter_upwards [hl, hβ] with s hsc hsβ
  have hv : (s, (Θ.symm (s, β s)).2) ∈ Θ.source := h.symm_apply_mk hsβ ▸ Θ.map_target hsβ
  have hv' : (c, (Θ.symm (s, β s)).2) ∈ Θ.source := hsc ▸ (hs.mk_mem_iff s _).1 hv
  have hval : Θ (c, (Θ.symm (s, β s)).2) = (c, β s) := by
    rw [h.apply_mk hv', ← hsc, ← hs.apply_mk hv, ← h.symm_apply_mk hsβ, Θ.right_inv hsβ]
  rw [← hval, Θ.left_inv hv']

/-- In a tube from `x` to `y`, a path tending to `x` at `-∞` tends to the origin at `-∞`. -/
theorem tendsto_symm_apply_snd_atBot (h : IsPathTube J x y Θ)
    (hβ : ∀ᶠ s in atBot, (s, β s) ∈ Θ.target) (hx : Tendsto β atBot (𝓝 x)) :
    Tendsto (fun s ↦ (Θ.symm (s, β s)).2) atBot (𝓝 0) := by
  obtain ⟨a, b, hab⟩ := h.exists_forall_isStationaryAtEnds
  obtain ⟨hs, ha, -⟩ := hab a le_rfl b le_rfl
  refine h.tendsto_symm_apply_snd hs ?_ ha hβ hx
  filter_upwards [eventually_le_atBot a] with s hsa
  rw [min_eq_right (hsa.trans hs.le), max_eq_left hsa]

/-- In a tube from `x` to `y`, a path tending to `y` at `+∞` tends to the origin at `+∞`. -/
theorem tendsto_symm_apply_snd_atTop (h : IsPathTube J x y Θ)
    (hβ : ∀ᶠ s in atTop, (s, β s) ∈ Θ.target) (hy : Tendsto β atTop (𝓝 y)) :
    Tendsto (fun s ↦ (Θ.symm (s, β s)).2) atTop (𝓝 0) := by
  obtain ⟨a, b, hab⟩ := h.exists_forall_isStationaryAtEnds
  obtain ⟨hs, -, hb⟩ := hab a le_rfl b le_rfl
  refine h.tendsto_symm_apply_snd hs ?_ hb hβ hy
  filter_upwards [eventually_ge_atTop b] with s hsb
  rw [min_eq_left hsb, max_eq_right hs.le]

/-- In a tube, a trajectory of a vector field on the manifold is a trajectory of the field read in
the tube. -/
theorem hasDerivAt_symm_apply_snd {X : ℝ → (n : N) → TangentSpace J n} (h : IsPathTube J x y Θ)
    (hβΘ : ∀ s, (s, β s) ∈ Θ.target)
    (hβ : ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J β s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β s)))) (s : ℝ) :
    HasDerivAt (fun t ↦ (Θ.symm (t, β t)).2)
      (pathTubeField J Θ X (s, (Θ.symm (s, β s)).2)) s := by
  have hmem (t : ℝ) : (t, (Θ.symm (t, β t)).2) ∈ Θ.source :=
    h.symm_apply_mk (hβΘ t) ▸ Θ.map_target (hβΘ t)
  have hval (t : ℝ) : (Θ (t, (Θ.symm (t, β t)).2)).2 = β t := by
    rw [← h.symm_apply_mk (hβΘ t), Θ.right_inv (hβΘ t)]
  have key : ∀ γ : ℝ → N, γ = β →
      HasMFDerivAt 𝓘(ℝ, ℝ) J γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s))) := by
    rintro _ rfl
    exact hβ s
  exact (h.hasMFDerivAt_snd_apply_iff (ξ := fun t ↦ (Θ.symm (t, β t)).2) (.of_forall hmem)).1
    (key _ (funext hval))

/-- If a map `Y` is stationary past the times `a` and `b`, then a solution of `ξ' = Y (s, ξ)` solves
the autonomous equation of `Y (c, ·)` near an end where the truncation of the time to `[a, b]` is
`c`. -/
private theorem eventually_hasDerivAt {O : Set (ℝ × E)} {Y : ℝ × E → E} {a b c : ℝ}
    (hs : IsStationaryAtEnds a b O Y) {l : Filter ℝ} (hl : ∀ᶠ s in l, max a (min b s) = c)
    {ξ : ℝ → E} (hmem : ∀ s, (s, ξ s) ∈ O) (hξ : ∀ s, HasDerivAt ξ (Y (s, ξ s)) s) :
    ∀ᶠ s in l, HasDerivAt ξ (Y (c, ξ s)) s := by
  filter_upwards [hl] with s hsc
  have h := hξ s
  rwa [hs.apply_mk (hmem s), hsc] at h

/-- The field in a tube is differentiable in space at the origin, at every time. -/
private theorem hasFDerivAt_pathTubeField_mk [IsManifold J 1 N] (h : IsPathTube J x y Θ)
    {X : ℝ → (n : N) → TangentSpace J n} (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
      fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N)) (c : ℝ) :
    HasFDerivAt (fun v ↦ pathTubeField J Θ X (c, v))
      (fderiv ℝ (fun v ↦ pathTubeField J Θ X (c, v)) 0) 0 :=
  (((h.contDiffOn_pathTubeField hX).differentiableOn one_ne_zero).differentiableAt
    (Θ.open_source.mem_nhds (h.mk_zero_mem c))).comp (0 : E)
      ((differentiableAt_const c).prodMk differentiableAt_id) |>.hasFDerivAt

omit [NormedSpace ℝ E] in
/-- Exponential decay at both ends of the line, with a common rate. -/
private theorem isBigO_cocompact_exp {f : ℝ → E} {δ₁ δ₂ : ℝ}
    (h₁ : f =O[atBot] fun s ↦ Real.exp (δ₁ * s)) (h₂ : f =O[atTop] fun s ↦ Real.exp (-(δ₂ * s))) :
    f =O[cocompact ℝ] fun s ↦ Real.exp (-(min δ₁ δ₂ * ‖s‖)) := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  refine ⟨(h₁.trans_eventuallyEq ?_).trans (isBigO_exp_neg_mul_norm_of_le (min_le_left _ _) _),
    (h₂.trans_eventuallyEq ?_).trans (isBigO_exp_neg_mul_norm_of_le (min_le_right _ _) _)⟩
  · filter_upwards [eventually_le_atBot 0] with s hs
    rw [Real.norm_of_nonpos hs, mul_neg, neg_neg]
  · filter_upwards [eventually_ge_atTop 0] with s hs
    rw [Real.norm_of_nonneg hs]

end Coordinates

end IsPathTube

/-! ### Exponential convergence -/

section Hyperbolic

variable {E H N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] {x y : N} {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}
  {X : ℝ → (n : N) → TangentSpace J n} {Xminus Xplus : (n : N) → TangentSpace J n} {β : ℝ → N}

namespace IsPathTube

section

variable [IsManifold J 1 N] (h : IsPathTube J x y Θ)
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
    fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
include h hX

/-- **Trajectories converge exponentially to hyperbolic zeros.** Let `X` be a `C¹` time-dependent
vector field on a finite-dimensional manifold without boundary, equal near `-∞` to a field `X⁻`
vanishing at `x` and near `+∞` to a field `X⁺` vanishing at `y`, such that the linearizations of
`X⁻` at `x` and of `X⁺` at `y` have Lyapunov forms, that is, are hyperbolic. Let `β` be a trajectory
of `X` tending to `x` at `-∞` and to `y` at `+∞`. In every tube from `x` to `y` containing the graph
of `β`, the path in `E` which gives `β` is `O(e^{-δ |s|})` at `±∞` for some `δ > 0`, together with
its derivative. -/
theorem exists_isBigO_exp_symm_apply_snd (hbot : ∀ᶠ s in atBot, X s = Xminus)
    (htop : ∀ᶠ s in atTop, X s = Xplus) (hx : Xminus x = 0) (hy : Xplus y = 0)
    (hminus : (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap.HasLyapunovForm)
    (hplus : (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap.HasLyapunovForm)
    (hβΘ : ∀ s, (s, β s) ∈ Θ.target)
    (hβ : ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J β s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β s))))
    (hβx : Tendsto β atBot (𝓝 x)) (hβy : Tendsto β atTop (𝓝 y)) :
    ∃ δ > 0, ((fun s ↦ (Θ.symm (s, β s)).2) =O[cocompact ℝ] fun s ↦ Real.exp (-(δ * ‖s‖))) ∧
      deriv (fun s ↦ (Θ.symm (s, β s)).2) =O[cocompact ℝ] fun s ↦ Real.exp (-(δ * ‖s‖)) := by
  have hξ := h.hasDerivAt_symm_apply_snd hβΘ hβ
  have hmem (s : ℝ) : (s, (Θ.symm (s, β s)).2) ∈ Θ.source :=
    h.symm_apply_mk (hβΘ s) ▸ Θ.map_target (hβΘ s)
  have hξx := h.tendsto_symm_apply_snd_atBot (.of_forall hβΘ) hβx
  have hξy := h.tendsto_symm_apply_snd_atTop (.of_forall hβΘ) hβy
  set ξ : ℝ → E := fun s ↦ (Θ.symm (s, β s)).2
  -- Times past which the field in the tube is stationary, with hyperbolic linearization.
  obtain ⟨a₀, b₀, hs⟩ := h.exists_forall_isStationaryAtEnds_pathTubeField hbot htop hx hy
  obtain ⟨a, ha, e₁, he₁⟩ := ((eventually_le_atBot a₀).and
    (h.eventually_atBot_exists_vectorFieldChartDerivative_apply_eq hX hbot hx)).exists
  obtain ⟨b, hb, e₂, he₂⟩ := ((eventually_ge_atTop b₀).and
    (h.eventually_atTop_exists_vectorFieldChartDerivative_apply_eq hX htop hy)).exists
  obtain ⟨hs, h₁, h₂⟩ := hs a ha b hb
  have hla : ∀ᶠ s in atBot, max a (min b s) = a := by
    filter_upwards [eventually_le_atBot a] with s hsa
    rw [min_eq_right (hsa.trans hs.le), max_eq_left hsa]
  have hlb : ∀ᶠ s in atTop, max a (min b s) = b := by
    filter_upwards [eventually_ge_atTop b] with s hsb
    rw [min_eq_left hsb, max_eq_right hs.le]
  have hξa := eventually_hasDerivAt hs hla hmem hξ
  have hξb := eventually_hasDerivAt hs hlb hmem hξ
  obtain ⟨δ₁, hδ₁, hO₁, hO₁'⟩ := exists_isBigO_exp_atBot_of_hasFDerivAt_of_hasLyapunovForm
    (h.hasFDerivAt_pathTubeField_mk hX a) h₁
    (hminus.of_comp_eq e₁ (ContinuousLinearMap.ext fun v ↦ (he₁ v).symm)) hξa hξx
  obtain ⟨δ₂, hδ₂, hO₂, hO₂'⟩ := exists_isBigO_exp_atTop_of_hasFDerivAt_of_hasLyapunovForm
    (h.hasFDerivAt_pathTubeField_mk hX b) h₂
    (hplus.of_comp_eq e₂ (ContinuousLinearMap.ext fun v ↦ (he₂ v).symm)) hξb hξy
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, isBigO_cocompact_exp hO₁ hO₂, isBigO_cocompact_exp
    (hO₁'.congr' (hξa.mono fun s hs ↦ hs.deriv.symm) .rfl)
    (hO₂'.congr' (hξb.mono fun s hs ↦ hs.deriv.symm) .rfl)⟩

end

end IsPathTube

/-! ### Trajectories as elements of the path space -/

namespace SobolevPathSpace

variable [T2Space N] [IsManifold J ∞ N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞))

section

variable (hX : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent 1
    fun z : ℝ × N ↦ (⟨z.2, X z.1 z.2⟩ : TangentBundle J N))
  (hbot : ∀ᶠ s in atBot, X s = Xminus) (htop : ∀ᶠ s in atTop, X s = Xplus)
  (hx : Xminus x = 0) (hy : Xplus y = 0)
  (hminus : (vectorFieldChartDerivative J Xminus x).toContinuousLinearMap.HasLyapunovForm)
  (hplus : (vectorFieldChartDerivative J Xplus y).toContinuousLinearMap.HasLyapunovForm)
include hX hbot htop hx hy hminus hplus

/-- **Trajectories between hyperbolic zeros are Sobolev paths.** On a Hausdorff finite-dimensional
smooth manifold without boundary, let `X` be a `C¹` time-dependent vector field, equal near `-∞` to
a field vanishing at `x` and near `+∞` to a field vanishing at `y`, both with hyperbolic
linearization there. For every `1 ≤ p < ∞`, a trajectory of `X` belongs to the space `P^{1,p}(x, y)`
of Sobolev paths exactly when it tends to `x` at `-∞` and to `y` at `+∞`. -/
theorem exists_coe_eq_iff_tendsto
    (hβ : ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J β s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β s)))) :
    (∃ γ : SobolevPathSpace J hp x y, ⇑γ = β) ↔
      Tendsto β atBot (𝓝 x) ∧ Tendsto β atTop (𝓝 y) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.tendsto_atBot, γ.tendsto_atTop⟩
  rintro ⟨hβx, hβy⟩
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun s ↦ (hβ s).continuousAt
  obtain ⟨Θ, h, hβΘ⟩ := exists_isPathTube_forall_mk_mem_target (J := J) hβc hβx hβy
  have hξ := h.hasDerivAt_symm_apply_snd hβΘ hβ
  obtain ⟨δ, hδ, hO, hO'⟩ := h.exists_isBigO_exp_symm_apply_snd hX hbot htop hx hy hminus hplus
    hβΘ hβ hβx hβy
  have hmem (s : ℝ) : (s, (Θ.symm (s, β s)).2) ∈ Θ.source :=
    h.symm_apply_mk (hβΘ s) ▸ Θ.map_target (hβΘ s)
  set ξ : ℝ → E := fun s ↦ (Θ.symm (s, β s)).2 with hξdef
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun s ↦ (hξ s).continuousAt
  have hξ'c : Continuous (deriv ξ) := by
    rw [funext fun s ↦ (hξ s).deriv]
    exact (h.contDiffOn_pathTubeField hX).continuousOn.comp_continuous
      (continuous_id.prodMk hξc) hmem
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨u, hu⟩ := exists_coe_toZeroAtInfty_eq hp (fun s ↦ (hξ s).differentiableAt.hasDerivAt)
    (hξc.memLp_of_isBigO_exp_neg_mul_norm hδ hO p hp₀)
    (hξ'c.memLp_of_isBigO_exp_neg_mul_norm hδ hO' p hp₀)
  refine ⟨⟨β, Θ, u, h, fun s ↦ ?_⟩, rfl⟩
  rw [hu]
  exact ⟨hmem s, by rw [hξdef, ← h.symm_apply_mk (hβΘ s), Θ.right_inv (hβΘ s)]⟩

/-- **The trajectories between hyperbolic zeros are the zeros of the trajectory section.** Under the
hypotheses of `TauCeti.SobolevPathSpace.exists_coe_eq_iff_tendsto`, a map `β : ℝ → N` is a
trajectory of `X` tending to `x` at `-∞` and to `y` at `+∞` exactly when it is a Sobolev path at
which the trajectory section of `X`, read in some tube, vanishes. -/
theorem exists_trajectorySection_eq_zero_iff :
    (∃ (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (h : IsPathTube J x y Θ),
      ∃ γ ∈ (h.sobolevChart hp).source, ⇑γ = β ∧ h.trajectorySection hp X γ = 0) ↔
      (∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J β s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (β s)))) ∧
        Tendsto β atBot (𝓝 x) ∧ Tendsto β atTop (𝓝 y) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  constructor
  · rintro ⟨Θ, h, γ, hγ, rfl, h0⟩
    exact ⟨(h.trajectorySection_eq_zero_iff hbot htop hx hy hX hγ).1 h0, γ.tendsto_atBot,
      γ.tendsto_atTop⟩
  · rintro ⟨hβ, hlim⟩
    obtain ⟨γ, rfl⟩ := (exists_coe_eq_iff_tendsto hp hX hbot htop hx hy hminus hplus hβ).2 hlim
    obtain ⟨Θ, u, h, hu⟩ := γ.exists_isPathTube
    have hγ : γ ∈ (h.sobolevChart hp).source := h.mem_sobolevChart_source.2 fun s ↦
      (hu s).2 ▸ Θ.map_source (hu s).1
    exact ⟨Θ, h, γ, hγ, rfl, (h.trajectorySection_eq_zero_iff hbot htop hx hy hX hγ).2 hβ⟩

end

/-- **Integral curves between hyperbolic zeros are Sobolev paths.** Let `V` be a `C¹` vector field
on a Hausdorff finite-dimensional smooth manifold without boundary, with hyperbolic zeros `x` and
`y`. For every `1 ≤ p < ∞`, an integral curve of `V` belongs to the space `P^{1,p}(x, y)` of Sobolev
paths exactly when it tends to `x` at `-∞` and to `y` at `+∞`. -/
theorem exists_coe_eq_iff_tendsto_of_isMIntegralCurve {V : (n : N) → TangentSpace J n}
    (hV : ContMDiff J J.tangent 1 fun n ↦ (⟨n, V n⟩ : TangentBundle J N)) (hx : V x = 0)
    (hy : V y = 0)
    (hminus : (vectorFieldChartDerivative J V x).toContinuousLinearMap.HasLyapunovForm)
    (hplus : (vectorFieldChartDerivative J V y).toContinuousLinearMap.HasLyapunovForm)
    (hβ : IsMIntegralCurve β V) :
    (∃ γ : SobolevPathSpace J hp x y, ⇑γ = β) ↔
      Tendsto β atBot (𝓝 x) ∧ Tendsto β atTop (𝓝 y) :=
  exists_coe_eq_iff_tendsto hp (X := fun _ ↦ V) (hV.comp contMDiff_snd) (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ rfl) hx hy hminus hplus hβ

end SobolevPathSpace

end Hyperbolic

end TauCeti
