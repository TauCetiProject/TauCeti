/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# A uniform time of existence for ODEs

Picard–Lindelöf produces a solution through a single initial point at a single initial time.
Extending a solution past a finite endpoint of its interval of definition needs more: a *single*
time `ε > 0` that works for **every** initial point near a given one, together with control on
where the resulting solutions go. This file supplies both by shrinking Mathlib's Picard–Lindelöf
solution space until all of its curves lie in a prescribed neighbourhood.

For an autonomous field `g` (in `x' = g x`), the time `ε` is uniform over all initial times. For a
nonautonomous field `V : ℝ × E → E` (in `x' = V (t, x)`) that is continuous and Lipschitz in the
state, uniformly in time, near `(t₀, x₀)`, the common interval is uniform over initial times
near `t₀`; no regularity in time beyond continuity is assumed.

## Main results

* `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem`: the Picard–Lindelöf
  solution through a point of the inner ball stays in the outer ball.
* `ContDiffAt.exists_forall_mem_ball_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem`: for a `C^1`
  autonomous vector field and a neighbourhood `u` of `c`, there are a radius `r > 0` and a time
  `ε > 0` such that, for every initial time `t₀`, every initial point of `ball c r` carries a
  solution on `Ioo (t₀ - ε) (t₀ + ε)` staying in `u`.
* `TauCeti.exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem`:
  near a point `(t₀, x₀)`, solutions of a nonautonomous ODE through all nearby initial states at
  all nearby initial times exist on one common interval around `t₀` and stay in a prescribed
  neighbourhood.
* `LocallyLipschitz.exists_eq_forall_mem_Icc_hasDerivWithinAt`: for an autonomous locally
  Lipschitz vector field, every initial point carries a solution on `Icc (t₀ - ε) (t₀ + ε)` for
  every initial time `t₀`, with `ε > 0` depending only on the initial point.
-/

public section

open Filter Metric ODE Set
open scoped NNReal Topology

namespace IsPicardLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Picard–Lindelöf (Cauchy–Lipschitz) theorem**, differential form, with the solution kept in
the ball. Under the hypotheses `IsPicardLindelof f t₀ x₀ a r L K`, every initial state `x` within
`r` of `x₀` carries a solution of `α' t = f t (α t)` on `Icc tmin tmax` with `α t₀ = x` whose
values stay within `a` of `x₀`. -/
theorem exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem {f : ℝ → E → E}
    {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ ∀ t ∈ Icc tmin tmax,
      HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t ∧ α t ∈ closedBall x₀ a := by
  -- As in Mathlib's `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`, the solution is
  -- a fixed point of the Picard operator on a space of curves with values in `closedBall x₀ a`.
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  have hαa (t : ℝ) : α.compProj t ∈ closedBall x₀ a := α.compProj_mem_closedBall hf.mul_max_le
  refine ⟨α.compProj, by rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀],
    fun t ht ↦ ⟨?_, hαa t⟩⟩
  refine hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ hαa _) x ht |>.congr_of_mem (fun t' ht' ↦ ?_) ht
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

end IsPicardLindelof

namespace ContDiffAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {g : E → E} {c : E} {u : Set E}

/-- **Uniform time of existence.** For an autonomous vector field `g` that is `C^1` at `c` and a
neighbourhood `u` of `c`, there are a radius `r > 0` and a time `ε > 0` such that, for every
initial time `t₀`, every initial point in `ball c r` carries a solution of `f' t = g (f t)` on all
of `Ioo (t₀ - ε) (t₀ + ε)`, which moreover stays inside `u`.

Picard–Lindelöf alone gives a time of existence depending on the initial point; the content here
is that it can be chosen uniformly, and that the solutions do not escape a prescribed
neighbourhood. -/
theorem exists_forall_mem_ball_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem
    (hg : ContDiffAt ℝ 1 g c) (hu : u ∈ 𝓝 c) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t₀ : ℝ, ∀ x ∈ ball c r, ∃ f : ℝ → E, f t₀ = x ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt f (g (f t)) t ∧ f t ∈ u := by
  obtain ⟨ε₀, hε₀, a, r₀, L, K, hr₀, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hg
  obtain ⟨ρ, hρ, hρu⟩ := nhds_basis_closedBall.mem_iff.mp hu
  -- the ball of radius `a` on which the Picard–Lindelöf data lives is nondegenerate
  have ha : 0 < a := by
    have h := (hpl 0).mul_max_le
    simp only [zero_add, zero_sub, sub_zero, neg_neg, max_self] at h
    have : (0 : ℝ) < r₀ := hr₀
    have : (0 : ℝ) ≤ L * ε₀ := by positivity
    exact_mod_cast (by linarith : (0 : ℝ) < a)
  -- shrink the ball so that it sits inside `u`, and shrink the time accordingly
  set a' : ℝ≥0 := min a ρ.toNNReal
  have ha' : 0 < a' := lt_min ha (Real.toNNReal_pos.mpr hρ)
  have ha'u : closedBall c a' ⊆ u :=
    (closedBall_subset_closedBall (by simp [a', hρ.le])).trans hρu
  obtain ⟨ε, hε, hpl'⟩ :=
    (hpl 0).exists_shrink_radius hε₀ (min_le_left a _) (half_lt_self ha')
  refine ⟨a' / 2, by positivity, ε, hε, fun t₀ x hx ↦ ?_⟩
  obtain ⟨α, hα0, hα⟩ :=
    hpl'.exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem (ball_subset_closedBall hx)
  -- solve with initial time `0`, then translate to initial time `t₀`: the field is autonomous
  refine ⟨fun t ↦ α (t - t₀), by simpa using hα0, fun t ht ↦ ?_⟩
  have hs : t - t₀ ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hd, hm⟩ := hα _ (Ioo_subset_Icc_self hs)
  exact ⟨(hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).comp_sub_const t t₀, ha'u hm⟩

end ContDiffAt

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {V : ℝ × E → E}

/-- **A uniform time of existence for nonautonomous ODEs.** If `V` is continuous near `(t₀, x₀)`
and Lipschitz in the state, uniformly in time, near `(t₀, x₀)`, then for every neighbourhood `W`
of `(t₀, x₀)` there are `r > 0` and `τ > 0` such that through every state `x` within `r` of `x₀`,
at every initial time `t₁` within `τ` of `t₀`, a solution of `z' t = V (t, z t)` exists on the
whole interval `Ioo (t₀ - τ) (t₀ + τ)` with graph in `W`. No differentiability in time is
assumed. -/
theorem exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem
    {t₀ : ℝ} {x₀ : E} (hVc : ∀ᶠ p in 𝓝 (t₀, x₀), ContinuousAt V p)
    (hVL : ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 (t₀, x₀) ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    {W : Set (ℝ × E)} (hW : W ∈ 𝓝 (t₀, x₀)) :
    ∃ r > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ t₁ ∈ Ioo (t₀ - τ) (t₀ + τ), ∀ x ∈ closedBall x₀ r,
      ∃ z : ℝ → E, z t₁ = x ∧
        ∀ t ∈ Ioo (t₀ - τ) (t₀ + τ), HasDerivAt z (V (t, z t)) t ∧ (t, z t) ∈ W := by
  -- A closed box of radius `ε` around `(t₀, x₀)` inside `W`, on which `V` is continuous,
  -- Lipschitz in the state with constant `K` and bounded by `M`.
  obtain ⟨K, s, hs, hK⟩ := hVL
  set M : ℝ≥0 := ‖V (t₀, x₀)‖₊ + 1 with hM
  have hM1 : (1 : ℝ) ≤ M := by simp [hM]
  have hbox : ∀ᶠ p in 𝓝 (t₀, x₀), p ∈ W ∧ ContinuousAt V p ∧ p ∈ s ∧ ‖V p‖ ≤ M := by
    refine Eventually.and hW (hVc.and (Eventually.and hs ?_))
    filter_upwards [hVc.self_of_nhds.norm.eventually
      (gt_mem_nhds (lt_add_one ‖V (t₀, x₀)‖))] with p hp
    simpa [hM] using hp.le
  obtain ⟨ε, hε, hεbox⟩ := nhds_basis_closedBall.eventually_iff.1 hbox
  lift ε to ℝ≥0 using hε.le
  -- The time radius `τ` is small enough that solutions starting within `ε / 2` of `x₀` at a time
  -- of `[t₀ - τ, t₀ + τ]` stay within `ε` of `x₀` throughout that interval.
  set τ : ℝ := ε / (4 * M) with hτ
  have hτε : τ ≤ ε := by
    rw [hτ, div_le_iff₀ (by positivity)]
    nlinarith [ε.coe_nonneg]
  have hMτ : (M : ℝ) * (2 * τ) = ε / 2 := by
    rw [hτ]
    field_simp
    ring
  have hmemBox {t : ℝ} {x : E} (ht : t ∈ Icc (t₀ - τ) (t₀ + τ)) (hx : x ∈ closedBall x₀ ε) :
      (t, x) ∈ closedBall (t₀, x₀) ε := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_sub_le_iff]
    exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hx⟩
  refine ⟨ε / 2, half_pos hε, τ, by positivity, fun t₁ ht₁ x hx ↦ ?_⟩
  have ht₁' : t₁ ∈ Icc (t₀ - τ) (t₀ + τ) := Ioo_subset_Icc_self ht₁
  -- The Picard–Lindelöf solution through `x` at time `t₁` on `[t₀ - τ, t₀ + τ]`.
  have hPL : IsPicardLindelof (fun t x ↦ V (t, x)) (⟨t₁, ht₁'⟩ : Icc (t₀ - τ) (t₀ + τ))
      x₀ ε (ε / 2) M K :=
    { lipschitzOnWith := fun t ht ↦ (hK t).mono fun x hx ↦ (hεbox (hmemBox ht hx)).2.2.1
      continuousOn := fun y hy t ht ↦ (ContinuousAt.comp (f := fun u ↦ (u, y)) (x := t)
        (hεbox (hmemBox ht hy)).2.1 (Continuous.prodMk_left y).continuousAt).continuousWithinAt
      norm_le := fun t ht x hx ↦ (hεbox (hmemBox ht hx)).2.2.2
      mul_max_le := by
        have h : max (t₀ + τ - t₁) (t₁ - (t₀ - τ)) ≤ 2 * τ :=
          max_le (by linarith [ht₁.1]) (by linarith [ht₁.2])
        rw [NNReal.coe_div, NNReal.coe_ofNat]
        linarith [mul_le_mul_of_nonneg_left h M.coe_nonneg] }
  obtain ⟨z, hz₁, hz⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem
    (by rwa [NNReal.coe_div, NNReal.coe_ofNat])
  refine ⟨z, hz₁, fun t ht ↦ ⟨?_, (hεbox (hmemBox (Ioo_subset_Icc_self ht)
    (hz t (Ioo_subset_Icc_self ht)).2)).1⟩⟩
  exact (hz t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end TauCeti

/-- **Picard–Lindelöf for a locally Lipschitz field.** An autonomous locally Lipschitz field
on a complete space has, from every initial point and at every initial time `t₀`, a solution on
`[t₀ - ε, t₀ + ε]`, where `ε > 0` depends only on the initial point.

The construction of the Picard–Lindelöf data follows Mathlib's
`IsPicardLindelof.of_contDiffAt_one`, whose proof uses only the local Lipschitz continuity of
the `C¹` field. -/
theorem LocallyLipschitz.exists_eq_forall_mem_Icc_hasDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {v : E → E}
    (hv : LocallyLipschitz v) (y : E) :
    ∃ ε > (0 : ℝ), ∀ t₀ : ℝ, ∃ α : ℝ → E, α t₀ = y ∧ ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      HasDerivWithinAt α (v (α t)) (Icc (t₀ - ε) (t₀ + ε)) t := by
  obtain ⟨C, U, hU, hC⟩ := hv y
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  -- On the closed ball of radius `a = ρ / 2` the field is `C`-Lipschitz and bounded by `B`.
  set a : ℝ≥0 := ⟨ρ / 2, by positivity⟩
  have ha : (0 : ℝ) < a := half_pos hρ
  have hball : closedBall y a ⊆ U := (closedBall_subset_ball (half_lt_self hρ)).trans hρU
  set B : ℝ≥0 := C * a + ‖v y‖₊ + 1
  have hB : (0 : ℝ) < B := by positivity
  have hbound (z : E) (hz : z ∈ closedBall y a) : ‖v z‖ ≤ B := by
    have h := (hC.norm_sub_le (hball hz) (hball (mem_closedBall_self a.property))).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) C.property)
    calc ‖v z‖ ≤ ‖v z - v y‖ + ‖v y‖ := norm_le_norm_sub_add _ _
      _ ≤ B := by
        simp only [B, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, coe_nnNorm]
        linarith
  refine ⟨a / B, div_pos ha hB, fun t₀ ↦ ?_⟩
  have hPL : IsPicardLindelof (fun _ ↦ v) (tmin := t₀ - a / B) (tmax := t₀ + a / B)
      ⟨t₀, by simp [(div_pos ha hB).le]⟩ y a 0 B C :=
    IsPicardLindelof.of_time_independent hbound (hC.mono hball) (by simp [field])
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
