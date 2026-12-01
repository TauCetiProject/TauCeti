/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.ExistUnique

/-!
# Extending solutions of nonautonomous ODEs past a finite endpoint

Let `E` be a real Banach space and `V : ℝ × E → E` a time-dependent vector field. Near a point
`(t₀, x₀)` assume `V` continuous and Lipschitz in the state, uniformly in time: there are a
neighbourhood `s` of `(t₀, x₀)` and a constant `K` such that `V (r, ·)` is `K`-Lipschitz on the
slice `{x | (r, x) ∈ s}` for every time `r`. No regularity in time beyond continuity is assumed.
This is the setting of horizontal lifts `y' = A (γ t, y) γ' t` along a `C¹` path `γ`, whose
velocity is merely continuous. The Picard–Lindelöf theorem on a fixed box around `(t₀, x₀)` then
gives solutions through all nearby initial states at all nearby initial times on one common time
interval, staying in any prescribed neighbourhood of `(t₀, x₀)`.

Consequently a solution `γ` of `γ' t = V (t, γ t)` on `Ioo a b`, with `b` finite, extends to a
solution on a strictly longer interval `Ioo a c` as soon as it accumulates as `t → b⁻` at a state
`y` near which `V` satisfies these hypotheses: the local solution through a point `(t₁, γ t₁)`
close to `(b, y)` lives past `b` and agrees with `γ` by uniqueness. No hypothesis on `V` along the
rest of the curve is needed. For a field continuous on an open set `U ⊆ ℝ × E` and Lipschitz in
the state, locally uniformly in time, on `U`, a solution whose states return near `b` to a compact
set `K` with `{b} × K ⊆ U` therefore extends past `b`. Contrapositively, the graph `t ↦ (t, γ t)`
of a solution admitting no extension past `b` eventually leaves every compact subset of `U` as
`t → b⁻`.

The same holds at a finite left endpoint `a`, by reversing time.

## Main results

* `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem`: the Picard–Lindelöf
  solution through a point of the inner ball stays in the outer ball.
* `TauCeti.exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem`:
  near a point `(t₀, x₀)`, solutions through all nearby initial states at all nearby initial
  times exist on one common interval around `t₀` and stay in a prescribed neighbourhood.
* `TauCeti.ode_exists_gt_of_mapClusterPt`: the extension criterion at a finite right endpoint,
  and `TauCeti.ode_exists_lt_of_mapClusterPt` at a finite left endpoint.
* `TauCeti.ode_exists_gt_of_frequently_mem` and `TauCeti.ode_exists_lt_of_frequently_mem`:
  a solution returning to a compact set of states near the endpoint extends past it.
* `TauCeti.ode_eventually_prodMk_notMem_nhdsLT` and `TauCeti.ode_eventually_prodMk_notMem_nhdsGT`:
  the graph of a nonextendable solution eventually leaves every compact subset of `U`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), §2.6, Corollary 2.15.
-/

public section

open Set Filter Topology Metric ODE
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace IsPicardLindelof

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

namespace TauCeti

variable {V : ℝ × E → E} {U : Set (ℝ × E)} {γ : ℝ → E} {a b : ℝ}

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

/-- **The finite-endpoint extension criterion for nonautonomous ODEs.** Let `γ` solve
`γ' t = V (t, γ t)` on `Ioo a b` and accumulate at `y` as `t → b⁻`. If `V` is continuous near
`(b, y)` and Lipschitz in the state, uniformly in time, near `(b, y)`, then `γ` extends to a
solution on a strictly longer interval `Ioo a c`. -/
theorem ode_exists_gt_of_mapClusterPt {y : E} (hVc : ∀ᶠ p in 𝓝 (b, y), ContinuousAt V p)
    (hVL : ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 (b, y) ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) (hy : MapClusterPt y (𝓝[<] b) γ) :
    ∃ c > b, ∃ δ : ℝ → E, (∀ t ∈ Ioo a c, HasDerivAt δ (V (t, δ t)) t) ∧
      EqOn δ γ (Ioo a b) := by
  obtain ⟨K, s, hs, hK⟩ := hVL
  -- Local solutions near `(b, y)` stay in the interior of `s`, where `V` is Lipschitz.
  obtain ⟨r, hr, τ, hτ, hloc⟩ :=
    exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem hVc
      ⟨K, s, hs, hK⟩ (interior_mem_nhds.2 hs)
  rcases le_or_gt b a with hba | hab
  · -- The interval `Ioo a b` is empty: any local solution near `b` will do.
    obtain ⟨z, -, hz⟩ := hloc b ⟨by linarith, by linarith⟩ y (mem_closedBall_self hr.le)
    exact ⟨b + τ, by linarith, z, fun t ht ↦ (hz t ⟨by linarith [ht.1], ht.2⟩).1,
      fun t ht ↦ absurd (ht.1.trans ht.2) hba.not_gt⟩
  -- A time `t₁ ∈ (b - τ, b)` after `a` at which `γ` is within `r` of `y`, and the local solution
  -- `z` through `γ t₁` at time `t₁`, defined on `(b - τ, b + τ)`.
  have hmem : Ioo (max a (b - τ)) b ∈ 𝓝[<] b := Ioo_mem_nhdsLT (max_lt hab (by linarith))
  obtain ⟨t₁, ht₁y, ht₁⟩ :=
    ((mapClusterPt_iff_frequently.1 hy _ (closedBall_mem_nhds y hr)).and_eventually hmem).exists
  have ht₁τ : b - τ < t₁ := (le_max_right _ _).trans_lt ht₁.1
  obtain ⟨z, hz₁, hz⟩ := hloc t₁ ⟨ht₁τ, by linarith [ht₁.2]⟩ _ ht₁y
  have hIz {t : ℝ} (ht : t ∈ Ioo (max a (b - τ)) b) : t ∈ Ioo (b - τ) (b + τ) :=
    ⟨(le_max_right _ _).trans_lt ht.1, by linarith [ht.2]⟩
  have hIγ {t : ℝ} (ht : t ∈ Ioo (max a (b - τ)) b) : t ∈ Ioo a b :=
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  -- The two solutions agree on `(max a (b - τ), b)` by uniqueness.
  have heq : EqOn z γ (Ioo (max a (b - τ)) b) :=
    isPreconnected_Ioo.ode_eqOn
      (fun t ht ↦ ⟨K, s, mem_interior_iff_mem_nhds.1 (hz t (hIz ht)).2, hK⟩) ht₁ hz₁
      (fun t ht ↦ (hz t (hIz ht)).1.hasDerivWithinAt) (fun t ht ↦ (hγ t (hIγ ht)).hasDerivWithinAt)
  -- Glue `γ` on `(a, b)` to `z` from `b` on.
  refine ⟨b + τ, by linarith, (Ioo a b).piecewise γ z, fun t ht ↦ ?_, piecewise_eqOn _ _ _⟩
  rcases le_or_gt t t₁ with htt₁ | htt₁
  · have htab : t ∈ Ioo a b := ⟨ht.1, htt₁.trans_lt ht₁.2⟩
    have hev : (Ioo a b).piecewise γ z =ᶠ[𝓝 t] γ :=
      eventually_of_mem (Ioo_mem_nhds htab.1 htab.2) fun u hu ↦ piecewise_eq_of_mem _ _ _ hu
    rw [hev.eq_of_nhds]
    exact (hγ t htab).congr_of_eventuallyEq hev
  · have hev : (Ioo a b).piecewise γ z =ᶠ[𝓝 t] z := by
      refine eventually_of_mem (Ioo_mem_nhds htt₁ ht.2) fun u hu ↦ ?_
      by_cases hub : u ∈ Ioo a b
      · rw [piecewise_eq_of_mem _ _ _ hub]
        exact (heq ⟨ht₁.1.trans hu.1, hub.2⟩).symm
      · exact piecewise_eq_of_notMem _ _ _ hub
    rw [hev.eq_of_nhds]
    exact (hz t ⟨by linarith, ht.2⟩).1.congr_of_eventuallyEq hev

/-- **The finite-endpoint extension criterion at the left endpoint.** Let `γ` solve
`γ' t = V (t, γ t)` on `Ioo a b` and accumulate at `y` as `t → a⁺`. If `V` is continuous near
`(a, y)` and Lipschitz in the state, uniformly in time, near `(a, y)`, then `γ` extends to a
solution on a strictly longer interval `Ioo c b`. -/
theorem ode_exists_lt_of_mapClusterPt {y : E} (hVc : ∀ᶠ p in 𝓝 (a, y), ContinuousAt V p)
    (hVL : ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 (a, y) ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) (hy : MapClusterPt y (𝓝[>] a) γ) :
    ∃ c < a, ∃ δ : ℝ → E, (∀ t ∈ Ioo c b, HasDerivAt δ (V (t, δ t)) t) ∧
      EqOn δ γ (Ioo a b) := by
  -- Reverse time: `t ↦ γ (-t)` solves the equation of the field `(t, x) ↦ -V (-t, x)` on
  -- `Ioo (-b) (-a)`, and accumulates at `y` as `t → (-a)⁻`.
  set σ : ℝ × E → ℝ × E := fun p ↦ (-p.1, p.2) with hσ
  have hσc : Continuous σ := by fun_prop
  have hσt : Tendsto σ (𝓝 (-a, y)) (𝓝 (a, y)) := by simpa [hσ] using hσc.tendsto (-a, y)
  have hneg {f : ℝ → E} {t : ℝ} {v : E} (hf : HasDerivAt f v (-t)) :
      HasDerivAt (fun u ↦ f (-u)) (-v) t := by
    have h := hf.scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h
    exact h
  have hσL : ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 (-a, y) ∧
      ∀ r, LipschitzOnWith K (fun x ↦ -V (σ (r, x))) {x | (r, x) ∈ s} := by
    obtain ⟨K, s, hs, hK⟩ := hVL
    exact ⟨K, σ ⁻¹' s, hσt hs, fun r ↦ (hK (-r)).neg⟩
  have hσγ : ∀ t ∈ Ioo (-b) (-a), HasDerivAt (fun u ↦ γ (-u)) (-V (σ (t, γ (-t)))) t :=
    fun t ht ↦ by
      simpa [hσ] using hneg (f := γ) (t := t)
        (by simpa using hγ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hσy : MapClusterPt y (𝓝[<] (-a)) fun t ↦ γ (-t) := by
    refine MapClusterPt.of_comp (φ := Neg.neg) (p := 𝓝[>] a) ?_ ?_
    · simpa using tendsto_neg_nhdsGT_neg (a := -a)
    · simpa [Function.comp_def] using hy
  obtain ⟨c, hc, δ, hδ, hδγ⟩ := ode_exists_gt_of_mapClusterPt
    ((hσt.eventually hVc).mono fun p hp ↦ (hp.comp hσc.continuousAt).neg) hσL hσγ hσy
  refine ⟨-c, by linarith, fun t ↦ δ (-t), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [hσ] using hneg (hδ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · simpa using hδγ (x := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Compact containment forces extension.** Let `V` be continuous on an open set `U` and
Lipschitz in the state, locally uniformly in time, on `U`. A solution of `γ' t = V (t, γ t)` on
`Ioo a b` which returns, at times arbitrarily close to `b`, to a compact set `K` of states with
`{b} × K ⊆ U` extends to a solution on a strictly longer interval `Ioo a c`. -/
theorem ode_exists_gt_of_frequently_mem (hU : IsOpen U) (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) {K : Set E} (hK : IsCompact K)
    (hKU : ∀ y ∈ K, (b, y) ∈ U) (hγK : ∃ᶠ t in 𝓝[<] b, γ t ∈ K) :
    ∃ c > b, ∃ δ : ℝ → E, (∀ t ∈ Ioo a c, HasDerivAt δ (V (t, δ t)) t) ∧
      EqOn δ γ (Ioo a b) :=
  let ⟨y, hyK, hy⟩ := hK.exists_mapClusterPt_of_frequently hγK
  ode_exists_gt_of_mapClusterPt ((hU.eventually_mem (hKU y hyK)).mono fun _ hp ↦
    hVc.continuousAt (hU.mem_nhds hp)) (hVL _ (hKU y hyK)) hγ hy

/-- **Compact containment forces extension at the left endpoint.** Let `V` be continuous on an
open set `U` and Lipschitz in the state, locally uniformly in time, on `U`. A solution of
`γ' t = V (t, γ t)` on `Ioo a b` which returns, at times arbitrarily close to `a`, to a compact
set `K` of states with `{a} × K ⊆ U` extends to a solution on a strictly longer interval
`Ioo c b`. -/
theorem ode_exists_lt_of_frequently_mem (hU : IsOpen U) (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t) {K : Set E} (hK : IsCompact K)
    (hKU : ∀ y ∈ K, (a, y) ∈ U) (hγK : ∃ᶠ t in 𝓝[>] a, γ t ∈ K) :
    ∃ c < a, ∃ δ : ℝ → E, (∀ t ∈ Ioo c b, HasDerivAt δ (V (t, δ t)) t) ∧
      EqOn δ γ (Ioo a b) :=
  let ⟨y, hyK, hy⟩ := hK.exists_mapClusterPt_of_frequently hγK
  ode_exists_lt_of_mapClusterPt ((hU.eventually_mem (hKU y hyK)).mono fun _ hp ↦
    hVc.continuousAt (hU.mem_nhds hp)) (hVL _ (hKU y hyK)) hγ hy

/-- **The escape lemma for nonautonomous ODEs.** Let `V` be continuous on an open set `U` and
Lipschitz in the state, locally uniformly in time, on `U`. The graph `t ↦ (t, γ t)` of a solution
of `γ' t = V (t, γ t)` on `Ioo a b` that admits no extension past its finite right endpoint `b`
eventually leaves every compact subset of `U` as `t → b⁻`. -/
theorem ode_eventually_prodMk_notMem_nhdsLT (hU : IsOpen U) (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t)
    (hmax : ∀ c > b, ∀ δ : ℝ → E, (∀ t ∈ Ioo a c, HasDerivAt δ (V (t, δ t)) t) →
      ¬EqOn δ γ (Ioo a b))
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∀ᶠ t in 𝓝[<] b, (t, γ t) ∉ C := by
  by_contra h
  obtain ⟨p, hpC, hp⟩ := hC.exists_mapClusterPt_of_frequently (not_eventually.1 h |>.mono
    fun _ ↦ not_not.1)
  -- The cluster point lies over `b`, since the time coordinate tends to `b`.
  have hb : ClusterPt p.1 (𝓝 b) :=
    (hp.continuousAt_comp continuous_fst.continuousAt).clusterPt.mono
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hp1 : p.1 = b := by_contra fun hne ↦ hb.ne (disjoint_nhds_nhds.2 hne).eq_bot
  have hbU : (b, p.2) ∈ U := by
    rw [← hp1]
    exact hCU hpC
  have hy : MapClusterPt p.2 (𝓝[<] b) γ :=
    hp.continuousAt_comp (f := Prod.snd) continuous_snd.continuousAt
  obtain ⟨c, hc, δ, hδ, hδγ⟩ := ode_exists_gt_of_mapClusterPt ((hU.eventually_mem hbU).mono
    fun _ hq ↦ hVc.continuousAt (hU.mem_nhds hq)) (hVL _ hbU) hγ hy
  exact hmax c hc δ hδ hδγ

/-- **The escape lemma at the left endpoint.** Let `V` be continuous on an open set `U` and
Lipschitz in the state, locally uniformly in time, on `U`. The graph `t ↦ (t, γ t)` of a solution
of `γ' t = V (t, γ t)` on `Ioo a b` that admits no extension before its finite left endpoint `a`
eventually leaves every compact subset of `U` as `t → a⁺`. -/
theorem ode_eventually_prodMk_notMem_nhdsGT (hU : IsOpen U) (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (V (t, γ t)) t)
    (hmax : ∀ c < a, ∀ δ : ℝ → E, (∀ t ∈ Ioo c b, HasDerivAt δ (V (t, δ t)) t) →
      ¬EqOn δ γ (Ioo a b))
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∀ᶠ t in 𝓝[>] a, (t, γ t) ∉ C := by
  by_contra h
  obtain ⟨p, hpC, hp⟩ := hC.exists_mapClusterPt_of_frequently (not_eventually.1 h |>.mono
    fun _ ↦ not_not.1)
  -- The cluster point lies over `a`, since the time coordinate tends to `a`.
  have ha : ClusterPt p.1 (𝓝 a) :=
    (hp.continuousAt_comp continuous_fst.continuousAt).clusterPt.mono
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hp1 : p.1 = a := by_contra fun hne ↦ ha.ne (disjoint_nhds_nhds.2 hne).eq_bot
  have haU : (a, p.2) ∈ U := by
    rw [← hp1]
    exact hCU hpC
  have hy : MapClusterPt p.2 (𝓝[>] a) γ :=
    hp.continuousAt_comp (f := Prod.snd) continuous_snd.continuousAt
  obtain ⟨c, hc, δ, hδ, hδγ⟩ := ode_exists_lt_of_mapClusterPt ((hU.eventually_mem haU).mono
    fun _ hq ↦ hVc.continuousAt (hU.mem_nhds hq)) (hVL _ haU) hγ hy
  exact hmax c hc δ hδ hδγ

end TauCeti
