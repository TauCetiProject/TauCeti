/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Comparison of seminorms with a norm

Comparisons of seminorms, and of other real-valued functions, with the norm of a normed space: how
they are transported through changes of coordinates, and bounds that hold uniformly in a continuous
family of seminorms near a point of the parameter space.

## Main results

* `TauCeti.exists_bounds_comp_continuousLinearEquiv`: a function bounded above and below by
  positive multiples of the norm of `F` stays so bounded after precomposition with a continuous
  linear equivalence `G ≃L[𝕜] F`.
* `TauCeti.eventually_abs_sub_le_comp_continuousLinearMap`: if a seminorm `N₀` on `F` is bounded
  by a multiple of the norm, seminorms `N x` on `F` converge to `N₀` uniformly on the unit ball,
  and continuous linear maps `T x : G →L[𝕜] F` converge to `T₀`, then the seminorms
  `v ↦ N x (T x v)` converge to `v ↦ N₀ (T₀ v)` uniformly on the unit ball of `G`.
* `ContinuousAt.exists_eventually_forall_seminorm_le_mul_norm`: a continuous family of seminorms is
  bounded near each parameter by a constant multiple of the norm.
* `TauCeti.exists_eventually_forall_norm_le_mul_seminorm`: on a proper space, if one member of a
  continuous family of seminorms vanishes only on vectors of norm zero, then constant multiples of
  the nearby ones bound the norm.
* `TauCeti.eventually_forall_abs_sub_seminorm_le`: on a proper space, a continuous family of
  seminorms varies continuously uniformly on the unit ball.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A function bounded above and below by positive multiples of the norm stays so bounded after
precomposition with a continuous linear equivalence. -/
theorem exists_bounds_comp_continuousLinearEquiv {N : F → ℝ} {c C : ℝ} (hc : 0 < c)
    (hN : ∀ w, c * ‖w‖ ≤ N w ∧ N w ≤ C * ‖w‖) (T : G ≃L[𝕜] F) :
    ∃ c' > 0, ∃ C', ∀ v, c' * ‖v‖ ≤ N (T v) ∧ N (T v) ≤ C' * ‖v‖ := by
  refine ⟨c * (‖(T.symm : F →L[𝕜] G)‖ + 1)⁻¹, by positivity, max C 0 * ‖(T : G →L[𝕜] F)‖,
    fun v ↦ ⟨?_, ?_⟩⟩
  · have hv : ‖v‖ ≤ ‖(T.symm : F →L[𝕜] G)‖ * ‖T v‖ := by
      simpa using (T.symm : F →L[𝕜] G).le_opNorm (T v)
    have h1 : ‖v‖ ≤ (‖(T.symm : F →L[𝕜] G)‖ + 1) * ‖T v‖ := by nlinarith [norm_nonneg (T v)]
    calc c * (‖(T.symm : F →L[𝕜] G)‖ + 1)⁻¹ * ‖v‖
        ≤ c * (‖(T.symm : F →L[𝕜] G)‖ + 1)⁻¹ * ((‖(T.symm : F →L[𝕜] G)‖ + 1) * ‖T v‖) := by
          gcongr
      _ = c * ‖T v‖ := by field_simp
      _ ≤ N (T v) := (hN (T v)).1
  · calc N (T v) ≤ C * ‖T v‖ := (hN (T v)).2
      _ ≤ max C 0 * ‖T v‖ := by gcongr; exact le_max_left C 0
      _ ≤ max C 0 * (‖(T : G →L[𝕜] F)‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((T : G →L[𝕜] F).le_opNorm v) (le_max_right C 0)
      _ = max C 0 * ‖(T : G →L[𝕜] F)‖ * ‖v‖ := by ring

/-- Uniform convergence of seminorms on the unit ball survives precomposition with a convergent
family of continuous linear maps: if `N₀ w ≤ C * ‖w‖` for all `w`, along a filter `l` the
seminorm `N x` is eventually within `δ * ‖w‖` of `N₀`, for every `δ > 0`, and `T x` tends to
`T₀`, then for every `ε > 0`, eventually `v ↦ N x (T x v)` is within `ε * ‖v‖` of
`v ↦ N₀ (T₀ v)`. -/
theorem eventually_abs_sub_le_comp_continuousLinearMap {X : Type*} {l : Filter X}
    {N : X → Seminorm 𝕜 F} {N₀ : Seminorm 𝕜 F} {C : ℝ} (hC : ∀ w, N₀ w ≤ C * ‖w‖)
    (hN : ∀ δ > 0, ∀ᶠ x in l, ∀ w, |N x w - N₀ w| ≤ δ * ‖w‖)
    {T : X → G →L[𝕜] F} {T₀ : G →L[𝕜] F} (hT : Tendsto T l (𝓝 T₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, ∀ v, |N x (T x v) - N₀ (T₀ v)| ≤ ε * ‖v‖ := by
  set K := ‖T₀‖ + 1
  set C' := max C 0 + 1
  have hK : 0 < K := by positivity
  have hC' : 0 < C' := by positivity
  have hnear : ∀ᶠ x in l, ‖T x - T₀‖ < min 1 (ε / (2 * C')) :=
    (Metric.tendsto_nhds.1 hT (min 1 (ε / (2 * C'))) (by positivity)).mono fun x hx ↦ by
      rwa [← dist_eq_norm]
  filter_upwards [hnear, hN (ε / (2 * K)) (by positivity)] with x hx hNx v
  have hx1 : ‖T x - T₀‖ ≤ 1 := hx.le.trans (min_le_left _ _)
  have hx2 : ‖T x - T₀‖ ≤ ε / (2 * C') := hx.le.trans (min_le_right _ _)
  have hTx : ‖T x‖ ≤ K := by
    have := norm_le_insert' (T x) (T₀)
    simp only [K]
    linarith
  have hCw : ∀ w, N₀ w ≤ C' * ‖w‖ := fun w ↦ (hC w).trans (by
    gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  calc |N x (T x v) - N₀ (T₀ v)|
      ≤ |N x (T x v) - N₀ (T x v)| + |N₀ (T x v) - N₀ (T₀ v)| := abs_sub_le _ _ _
    _ ≤ ε / (2 * K) * ‖T x v‖ + N₀ (T x v - T₀ v) :=
        add_le_add (hNx _) (abs_sub_map_le_sub _ _ _)
    _ ≤ ε / (2 * K) * (K * ‖v‖) + C' * (ε / (2 * C') * ‖v‖) := by
        gcongr
        · exact ((T x).le_opNorm v).trans (by gcongr)
        · refine (hCw _).trans ?_
          gcongr
          rw [← sub_apply]
          exact ((T x - T₀).le_opNorm v).trans (by gcongr)
    _ = ε * ‖v‖ := by field_simp; ring

section ContinuousFamily

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {p : X → Seminorm 𝕜 E} {x₀ : X}

/-- If the seminorm `p x v` is continuous in `(x, v)` at `(x₀, 0)`, then it is bounded by a constant
multiple of the norm of `v`, for all `x` near `x₀`. -/
theorem _root_.ContinuousAt.exists_eventually_forall_seminorm_le_mul_norm
    (hp : ContinuousAt (fun w : X × E ↦ p w.1 w.2) (x₀, 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, p x v ≤ C * ‖v‖ := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
    (hp.eventually_lt continuousAt_const (by simp : p x₀ 0 < 1))
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r⁻¹ * ‖c‖, mul_pos (inv_pos.2 hr) (one_pos.trans hc), ?_⟩
  filter_upwards [hU] with x hx v
  have hlt {v : E} (hv : v ∈ V) : p x v < 1 := hUV (a := (x, v)) ⟨hx, hv⟩
  by_cases hv : ‖v‖ = 0
  · -- `p x` is continuous, so it vanishes on the vectors of norm zero.
    have hpx : Continuous (p x) := Seminorm.continuous (r := 1) <|
      Filter.mem_of_superset hV fun v hv ↦ (p x).mem_ball_zero.2 (hlt hv)
    rw [((inseparable_zero_iff_norm.2 hv).map hpx).eq, map_zero, hv, mul_zero]
  · refine (normSeminorm 𝕜 E).bound_of_shell (p x) hr hc (fun v hle hvr ↦ ?_) hv
    refine (hlt (hrV (mem_ball_zero_iff.2 hvr))).le.trans ?_
    rwa [mul_assoc, ← div_eq_inv_mul, one_le_div hr, ← div_le_iff₀' (one_pos.trans hc)]

/-- Let `p x` be seminorms on a proper normed space `E` such that `p x v` is continuous in `(x, v)`
at `(x₀, v)` for every `v`. If `p x₀` vanishes only on vectors of norm zero, then the norm of `v` is
bounded by a constant multiple of `p x v`, for all `x` near `x₀`. -/
theorem exists_eventually_forall_norm_le_mul_seminorm [ProperSpace E]
    (hp : ∀ v, ContinuousAt (fun w : X × E ↦ p w.1 w.2) (x₀, v))
    (hp₀ : ∀ v, p x₀ v = 0 → ‖v‖ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, ‖v‖ ≤ C * p x v := by
  -- Every vector of nonzero norm has a multiple in the compact shell `K`.
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  let K : Set E := Metric.closedBall 0 1 ∩ {v | 1 / ‖c‖ ≤ ‖v‖}
  have hK : IsCompact K := (isCompact_closedBall 0 1).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hpos {v : E} (hv : v ∈ K) : 0 < p x₀ v :=
    (apply_nonneg _ _).lt_of_ne' fun h ↦ (one_div_pos.2 (one_pos.trans hc)).not_ge <| by
      simpa [hp₀ v h] using hv.2
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (f := fun v ↦ (p x₀ v)⁻¹) fun v hv ↦
    (((hp v).comp (f := fun v ↦ (x₀, v)) (by fun_prop)).inv₀
      (hpos hv).ne').continuousWithinAt).bddAbove
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ K, 1 < (max C 0 + 1) * p x v :=
    hK.eventually_forall_of_forall_eventually fun v hv ↦
      continuousAt_const.eventually_lt (continuousAt_const.mul (hp v)) <| by
        have h := (inv_le_iff_one_le_mul₀ (hpos hv)).1 (hC ⟨v, hv, rfl⟩)
        nlinarith [le_max_left C 0, hpos hv]
  filter_upwards [hev] with x hx v
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    positivity
  obtain ⟨a, ha, ha₁, ha₂, -⟩ := rescale_to_shell_semi_normed hc one_pos hv
  have h := ha₁.le.trans (hx (a • v) ⟨mem_closedBall_zero_iff.2 ha₁.le, ha₂⟩).le
  rw [norm_smul, map_smul_eq_mul, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.2 ha)

/-- Let `p x` be seminorms on a proper normed space `E` such that `p x v` is continuous in `(x, v)`
at `(x₀, v)` for every `v`. Then `p x` converges to `p x₀` uniformly on the unit ball as `x` tends
to `x₀`. -/
theorem eventually_forall_abs_sub_seminorm_le [ProperSpace E]
    (hp : ∀ v, ContinuousAt (fun w : X × E ↦ p w.1 w.2) (x₀, v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ v, |p x v - p x₀ v| ≤ ε * ‖v‖ := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.closedBall (0 : E) 1, |p x v - p x₀ v| < ε / ‖c‖ :=
    (isCompact_closedBall 0 1).eventually_forall_of_forall_eventually fun v _ ↦ by
      have h₀ : ContinuousAt (fun w : X × E ↦ p x₀ w.2) (x₀, v) :=
        (hp v).comp (x := (x₀, v)) (f := fun w : X × E ↦ (x₀, w.2)) (by fun_prop)
      exact ((hp v).sub h₀).abs.eventually_lt continuousAt_const (by simpa using by positivity)
  -- The bound extends from the unit ball by homogeneity; vectors of norm zero need continuity.
  obtain ⟨C, -, hC⟩ := (hp 0).exists_eventually_forall_seminorm_le_mul_norm
  filter_upwards [hev, hC] with x hx hCx v
  by_cases hv : ‖v‖ = 0
  · have h₁ : p x v = 0 := le_antisymm (by simpa [hv] using hCx v) (apply_nonneg _ _)
    have h₂ : p x₀ v = 0 :=
      le_antisymm (by simpa [hv] using hC.self_of_nhds v) (apply_nonneg _ _)
    simp [h₁, h₂, hv]
  obtain ⟨a, ha, ha₁, ha₂, -⟩ := rescale_to_shell_semi_normed hc one_pos hv
  have h : |p x (a • v) - p x₀ (a • v)| ≤ ε * ‖a • v‖ :=
    (hx _ (mem_closedBall_zero_iff.2 ha₁.le)).le.trans
      ((div_eq_mul_one_div ε ‖c‖).trans_le (by gcongr))
  rw [map_smul_eq_mul, map_smul_eq_mul, ← mul_sub, abs_mul, abs_norm, norm_smul,
    mul_left_comm] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.2 ha)

end ContinuousFamily

end TauCeti
