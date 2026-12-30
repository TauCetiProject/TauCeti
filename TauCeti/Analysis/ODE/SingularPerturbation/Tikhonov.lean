/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SingularPerturbation.CriticalManifold
public import TauCeti.Analysis.ODE.SingularPerturbation.InvariantGraph
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.Gluing
import TauCeti.Analysis.ODE.SingularPerturbation.InitialLayer
import TauCeti.Analysis.ODE.SingularPerturbation.ReducedSolution
import TauCeti.Order.Interval.Set.Piecewise

/-!
# Tikhonov's theorem

For a small parameter `ε > 0` consider the slow–fast system

`x' = f (x, y, ε)`, `ε y' = g (x, y, ε)`, `x 0 = ξ`, `y 0 = η`.

Let `y = h x` be a branch of solutions of `g (x, y, 0) = 0` along which the fast Jacobian
`∂_y g (x, h x, 0)` is exponentially stable. Setting `ε = 0` gives the reduced equation
`x₀' = f (x₀, h x₀, 0)`, `x₀ 0 = ξ`, in which the initial value `η` is lost; it only enters the
layer equation `Y' = g (ξ, Y, 0)`, `Y 0 = η`, in the fast time `t / ε`. Tikhonov's theorem says
that if `Y` tends to `h ξ`, then the solution of the full system exists as long as `x₀` does, and
converges to `(x₀, h ∘ x₀)` as `ε → 0`, uniformly in the slow variable, and uniformly away from
`t = 0` in the fast variable.

## Main results

* `LocallyLipschitz.eventually_exists_isIntegralCurveOn_slowFastField_and_norm_sub_le`: on the whole
  interval `[0, T]` the fast component is uniformly close to `h (x₀ t) + (Y (t / ε) - h ξ)`, which
  corrects the reduced solution by the initial layer.
* `LocallyLipschitz.eventually_exists_isIntegralCurveOn_slowFastField_and_forall_norm_sub_le`:
  **Tikhonov's theorem**, the convergence to `(x₀, h ∘ x₀)`.

The spaces may be arbitrary real Banach spaces. The data `f` and `g` are only assumed locally
Lipschitz, and `g` to be `C¹` at the points of the critical manifold. Under these hypotheses the
convergence is stated without a rate.

## Proof

Fix a large fast time `S`. On `[0, ε S]` the solution stays within `O(ε)` of the layer solution
(`LocallyLipschitz.exists_isIntegralCurveOn_slowFastField_and_dist_le`). So at time `ε S` it is
close to `(ξ, h ξ)`, and hence to the reduced solution, which has hardly moved. From then on it
follows the reduced solution
(`LocallyLipschitz.exists_eventually_forall_exists_isIntegralCurveOn_slowFastField_dist_le`).

## References

* F. Verhulst, *Methods and Applications of Singular Perturbations*, Texts in Applied Mathematics
  50, Springer, 2005, §8.2, Theorem 8.1.
* R. E. O'Malley, Jr., *Singular Perturbation Methods for Ordinary Differential Equations*,
  Applied Mathematical Sciences 89, Springer, 1991, §2D, pp. 46–55.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E × F × ℝ → E} {g : E × F × ℝ → F} {h : E → F} {x₀ : ℝ → E} {Y : ℝ → F}
  {U : Set E} {T : ℝ}

/-- A continuous curve hardly moves during the initial layer. -/
private theorem eventually_dist_le_of_le_mul {X : Type*} [PseudoMetricSpace X] {p : ℝ → X}
    (hp : ContinuousOn p (Icc 0 T)) {e : ℝ} (he : 0 < e) (S : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, t ≤ ε * S → dist (p t) (p 0) ≤ e := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  obtain ⟨d, hd, hpd⟩ := Metric.continuousWithinAt_iff.mp (hp 0 (left_mem_Icc.mpr hT)) e he
  filter_upwards [(continuous_mul_const S).continuousWithinAt.eventually_lt_const
    ((zero_mul S).trans_lt hd)] with ε hε t ht hts
  refine (hpd ht ?_).le
  rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
  exact hts.trans_lt hε

/-- For small `ε` the solution from `(x₀ 0, Y 0)` exists on `[0, T]`. It is close to the layer
solution up to a time `ε S`, during which the reduced solution hardly moves, and close to the
reduced solution afterwards. -/
private theorem exists_eventually_isIntegralCurveOn_layer_and_reduced (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) (hU : IsOpen U) (hgU : ∀ x ∈ U, ContDiffAt ℝ 1 g (x, h x, 0))
    (hh : ContinuousOn h U) (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0))
    (hlim : Tendsto Y atTop (𝓝 (h (x₀ 0)))) {ρ : ℝ} (hρ : 0 < ρ) (S₀ : ℝ) :
    ∃ S ≥ S₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ γ : ℝ → E × F, γ 0 = (x₀ 0, Y 0) ∧
      IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, t ≤ ε * S → dist (γ t) (x₀ 0, Y (t / ε)) ≤ ρ ∧
        dist (x₀ t, h (x₀ t)) (x₀ 0, h (x₀ 0)) ≤ ρ) ∧
      ∀ t ∈ Icc 0 T, ε * S ≤ t → dist (γ t) (x₀ t, h (x₀ t)) ≤ ρ := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨max S₀ 1, le_max_left _ _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have ht0 {t : ℝ} (ht : t ∈ Icc 0 T) : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    refine ⟨fun _ ↦ (x₀ 0, Y 0), rfl, fun t _ ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
      (.of_subsingleton (subsingleton_Icc_of_ge hT)), fun t ht _ ↦ by simp [ht0 ht, hρ.le],
      fun t ht hts ↦ ?_⟩
    exact absurd (hts.trans_eq (ht0 ht)) (mul_pos hε (by positivity)).not_ge
  have hx₀c : ContinuousOn x₀ (Icc 0 T) := hx₀.continuousOn
  have hp : ContinuousOn (fun t ↦ (x₀ t, h (x₀ t))) (Icc 0 T) :=
    hx₀c.prodMk (hh.comp hx₀c hx₀U)
  obtain ⟨r, hr, hred⟩ :=
    hf.exists_eventually_forall_exists_isIntegralCurveOn_slowFastField_dist_le
      hU hgU hh hroot hstab hx₀ hx₀U hρ
  let e := min ρ (r / 3)
  have he : 0 < e := by positivity
  obtain ⟨S, hSS₀, hS, hYS⟩ := ((eventually_ge_atTop S₀).and ((eventually_ge_atTop 0).and
    (hlim.eventually (closedBall_mem_nhds _ he)))).exists
  obtain ⟨K, hK, hlayer⟩ := hf.exists_isIntegralCurveOn_slowFastField_and_dist_le hg hS
    (hY.mono Icc_subset_Ici_self)
  refine ⟨S, hSS₀, ?_⟩
  filter_upwards [hred, hlayer, eventually_dist_le_of_le_mul hp he S,
    (continuous_mul_const S).continuousWithinAt.eventually_lt_const ((zero_mul S).trans_lt hT),
    Ioo_mem_nhdsGT (div_pos he hK)] with ε hred ⟨⟨γ₁, hγ₁0, hγ₁⟩, hest⟩ hpt hεS ⟨hε, hεK⟩
  have hest' (t : ℝ) (ht : t ∈ Icc 0 (ε * S)) : dist (γ₁ t) (x₀ 0, Y (t / ε)) ≤ e :=
    (hest γ₁ hγ₁0 hγ₁ t ht).trans ((lt_div_iff₀' hK).mp hεK).le
  have hs0 : 0 ≤ ε * S := mul_nonneg hε.le hS
  -- At the end of the layer the solution is close enough to the reduced solution.
  have hend : γ₁ (ε * S) ∈ closedBall (x₀ (ε * S), h (x₀ (ε * S))) r := by
    have h1 := hest' _ (right_mem_Icc.mpr hs0)
    rw [mul_div_cancel_left₀ _ hε.ne'] at h1
    have h2 : dist (x₀ 0, Y S) (x₀ 0, h (x₀ 0)) ≤ e := by
      rw [Prod.dist_eq, dist_self]; exact max_le he.le hYS
    have h3 := (dist_comm _ _).trans_le (hpt _ ⟨hs0, hεS.le⟩ le_rfl)
    have h4 : e ≤ r / 3 := min_le_right _ _
    exact (dist_triangle4 _ _ _ _).trans (by linarith)
  obtain ⟨γ₂, hγ₂s, hγ₂, hγ₂d⟩ := hred _ ⟨hs0, hεS.le⟩ _ hend
  refine ⟨_, ?_, hγ₁.ite_Icc hγ₂ hγ₂s.symm, fun t ht hts ↦ ?_, fun t ht hts ↦ ?_⟩
  · simpa [hs0] using hγ₁0
  · simp only [hts, ite_true]
    exact ⟨(hest' t ⟨ht.1, hts⟩).trans (min_le_left _ _),
      (hpt t ht hts).trans (min_le_left _ _)⟩
  · exact (congrArg (dist · _) (eqOn_ite_le_Ici hγ₂s.symm hts)).trans_le (hγ₂d t ⟨hts, ht.2⟩)

/-- **Tikhonov's theorem, uniformly up to the initial time.** Let `f` and `g` be locally Lipschitz,
and let `y = h x` be a critical manifold over an open set `U`, with `h` continuous on `U`, along
which `g` is `C¹` and whose fast Jacobians are exponentially stable. Let `x₀` solve the reduced
equation `x₀' = f (x₀, h x₀, 0)` on `[0, T]` inside `U`, and let the solution `Y` of the layer
equation `Y' = g (x₀ 0, Y, 0)` tend to `h (x₀ 0)`. Then, for every `δ > 0` and all sufficiently
small `ε > 0`, the system `x' = f`, `ε y' = g` has a solution on `[0, T]` from `(x₀ 0, Y 0)`, and
every such solution `(x, y)` stays within `δ` of `x₀ t` in the slow variable and of
`h (x₀ t) + (Y (t / ε) - h (x₀ 0))` in the fast variable, for all `t ∈ [0, T]`. -/
theorem _root_.LocallyLipschitz.eventually_exists_isIntegralCurveOn_slowFastField_and_norm_sub_le
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hU : IsOpen U)
    (hgU : ∀ x ∈ U, ContDiffAt ℝ 1 g (x, h x, 0))
    (hh : ContinuousOn h U) (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0))
    (hlim : Tendsto Y atTop (𝓝 (h (x₀ 0)))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ γ : ℝ → E × F, γ 0 = (x₀ 0, Y 0) ∧
        IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T)) ∧
      ∀ γ : ℝ → E × F, γ 0 = (x₀ 0, Y 0) →
        IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T) → ∀ t ∈ Icc 0 T,
          ‖(γ t).1 - x₀ t‖ ≤ δ ∧ ‖(γ t).2 - h (x₀ t) - (Y (t / ε) - h (x₀ 0))‖ ≤ δ := by
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hlim.eventually (closedBall_mem_nhds _ (half_pos hδ)))
  obtain ⟨S, hS, hsol⟩ := exists_eventually_isIntegralCurveOn_layer_and_reduced hf hg hU hgU hh
    hroot hstab hx₀ hx₀U hY hlim (half_pos hδ) S₀
  filter_upwards [hsol, self_mem_nhdsWithin] with ε ⟨γ₀, hγ₀0, hγ₀, hearly, hlate⟩ hε
  refine ⟨⟨γ₀, hγ₀0, hγ₀⟩, fun γ hγ0 hγ t ht ↦ ?_⟩
  have heq := hγ.eqOn_of_lipschitzOnWith hγ₀ isPreconnected_Icc
    (fun u _ ↦ hf.slowFastField hg ε (γ u)) (left_mem_Icc.mpr (ht.1.trans ht.2))
    (hγ0.trans hγ₀0.symm)
  rw [heq ht]
  simp only [Prod.dist_eq, max_le_iff] at hearly hlate
  rcases le_total t (ε * S) with hts | hts
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hearly t ht hts
    rw [sub_sub_sub_comm, ← dist_eq_norm]
    rw [dist_eq_norm] at h2 h4
    exact ⟨(dist_triangle_right _ _ (x₀ 0)).trans (by linarith),
      (norm_sub_le _ _).trans (by linarith)⟩
  · obtain ⟨h1, h2⟩ := hlate t ht hts
    have h3 := hS₀ (t / ε) (hS.trans ((le_div_iff₀' hε).mpr hts))
    rw [dist_eq_norm] at h1 h2 h3
    exact ⟨h1.trans (half_le_self hδ.le), (norm_sub_le _ _).trans (by linarith)⟩

/-- **Tikhonov's theorem.** Let `f` and `g` be locally Lipschitz, and let `y = h x` be a critical
manifold over an open set `U`, with `h` continuous on `U`, along which `g` is `C¹` and whose fast
Jacobians are exponentially stable. Let `x₀` solve the reduced equation `x₀' = f (x₀, h x₀, 0)` on
`[0, T]` inside `U`, and let the solution `Y` of the layer equation `Y' = g (x₀ 0, Y, 0)` tend to
`h (x₀ 0)`. Then, for all sufficiently small `ε > 0`, the system `x' = f`, `ε y' = g` has a solution
on `[0, T]` from `(x₀ 0, Y 0)`. As `ε → 0` its slow component converges to `x₀` uniformly on
`[0, T]`, and for every `d > 0` its fast component converges to `h ∘ x₀` uniformly on `[d, T]`. -/
theorem
    _root_.LocallyLipschitz.eventually_exists_isIntegralCurveOn_slowFastField_and_forall_norm_sub_le
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hU : IsOpen U)
    (hgU : ∀ x ∈ U, ContDiffAt ℝ 1 g (x, h x, 0))
    (hh : ContinuousOn h U) (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0))
    (hlim : Tendsto Y atTop (𝓝 (h (x₀ 0)))) {d : ℝ} (hd : 0 < d) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ γ : ℝ → E × F, γ 0 = (x₀ 0, Y 0) ∧
      IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T)) ∧
    ∀ δ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → E × F, γ 0 = (x₀ 0, Y 0) →
      IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T) →
      (∀ t ∈ Icc 0 T, ‖(γ t).1 - x₀ t‖ ≤ δ) ∧ ∀ t ∈ Icc d T, ‖(γ t).2 - h (x₀ t)‖ ≤ δ := by
  have hmain {δ : ℝ} (hδ : 0 < δ) :=
    hf.eventually_exists_isIntegralCurveOn_slowFastField_and_norm_sub_le
      hg hU hgU hh hroot hstab hx₀ hx₀U hY hlim hδ
  refine ⟨(hmain one_pos).mono fun ε h ↦ h.1, fun δ hδ ↦ ?_⟩
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hlim.eventually (closedBall_mem_nhds _ (half_pos hδ)))
  have hlarge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), S ≤ d / ε :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hd).eventually_ge_atTop S
  filter_upwards [hmain (half_pos hδ), hlarge, self_mem_nhdsWithin] with ε hsol hSε hε γ hγ0 hγ
  refine ⟨fun t ht ↦ (hsol.2 γ hγ0 hγ t ht).1.trans (half_le_self hδ.le), fun t ht ↦ ?_⟩
  have h1 := (hsol.2 γ hγ0 hγ t ⟨hd.le.trans ht.1, ht.2⟩).2
  have h2 := hS (t / ε) (hSε.trans (div_le_div_of_nonneg_right ht.1 (le_of_lt hε)))
  rw [dist_eq_norm] at h2
  exact (norm_le_norm_sub_add _ (Y (t / ε) - h (x₀ 0))).trans (by linarith)

end TauCeti
