/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Strip
import TauCeti.Analysis.ODE.Regularity
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.Connected.MetricSpace
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.OmegaLimit
import TauCeti.Analysis.ODE.PeriodicOrbitLimit.Accumulation

/-!
# Loops with square-integrable defect converge to periodic orbits

Let `X : ℝ → V → V` be a continuous time-dependent vector field on a real normed space,
`1`-periodic in time, and let `u : ℝ × ℝ → V` be a `C¹` map on the half-cylinder `s > a`
whose loops `t ↦ u(s, t)` are `1`-periodic and stay in a compact set `K`, with defect
`∂_t u(s, t) - X(t, u(s, t))` (`TauCeti.sliceDefect`). If the square of its norm has finite
integral over `(a, ∞) × [0, 1]`, the loops accumulate at `1`-periodic solutions of `x' = X(t, x)`
along sequences `s_n → ∞` (`TauCeti.Analysis.ODE.PeriodicOrbitLimit.Accumulation`). This file
upgrades the accumulation to convergence along the whole end.

If the derivative of `u` is bounded by `C` — for which a bound on `(a, ∞) × [0, 1]` suffices when
the loops are `1`-periodic (`TauCeti.norm_fderiv_le_of_periodic`) — the loops depend `C`-Lipschitz
continuously on `s` in the uniform distance and form a compact family by the Arzelà–Ascoli theorem.
For every `ε > 0` and every late `s` some loop at a time in `[s, s + ε]` has squared defect
integral below `ε` (`TauCeti.eventually_exists_mem_Icc_integral_norm_sq_sliceDefect_lt`), so every
cluster point of the loops in the topology of uniform convergence is approached by loops at
`σ_n → ∞` with defect tending to zero (`TauCeti.exists_tendstoUniformly_of_mapClusterPt`) and is a
`1`-periodic solution (`TauCeti.periodic_and_hasDerivAt_of_mapClusterPt`). These cluster points form
the ω-limit set of a continuous curve in a compact set, which is preconnected. If the `1`-periodic
solutions in `K` that arise as uniform cluster points of the loops are isolated from each other in
the uniform distance, it is therefore a single solution `x`, and the loops converge uniformly to
`x` as `s → ∞` (`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_mapClusterPt` and
`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_atTop`). This is how nondegeneracy of the
periodic orbits in the end's homotopy sector turns the accumulation along a sequence into
convergence along the whole end. No isolation is needed when the points `u(s, 0)` converge and only
one `1`-periodic solution passes through their limit: the loops then converge to that solution
(`TauCeti.tendstoUniformly_atTop_of_tendsto_apply_zero`).

The defect does not see the direction of `s`, so reflecting `(s, t) ↦ (-s, t)` gives the same
convergence statement on a half-cylinder `s < a` at the negative end `s → -∞`
(`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_atBot`,
`TauCeti.tendstoUniformly_atBot_of_tendsto_apply_zero`; the negative-end accumulation
statement is in `TauCeti.Analysis.ODE.PeriodicOrbitLimit.Accumulation`). For the Floer
equation this is the output end of a Floer trajectory or of a pair of pants.

The same compactness gives estimates that are uniform in the loops and in the length of the
cylinder, as needed along the necks of a breaking sequence of Floer cylinders:

* every `C¹` periodic loop in `K` with small enough defect is uniformly close to a periodic
  solution in `K` (`TauCeti.exists_pos_forall_exists_periodic_hasDerivAt_dist_lt`);
* if the periodic solutions in `K` are isolated, they are uniformly separated: two of them that are
  uniformly close coincide (`TauCeti.exists_pos_forall_eq_of_forall_dist_lt`);
* hence, for loops with derivative bounded by `C`, if the squared defect integrates to less than a
  constant `δ` over a strip `(a, b) × [0, 1]`, then all loops at `s ∈ [a + η, b - η]` are uniformly
  close to one single periodic solution, with `δ` and the margin `η` independent of the map and of
  `b - a` (`TauCeti.exists_pos_forall_exists_periodic_hasDerivAt_forall_dist_lt`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, the convergence of finite-energy Floer trajectories to periodic
  orbits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, the chapter on Floer
  homology.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal UniformConvergence

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : ℝ → V → V} {u : ℝ × ℝ → V} {a : ℝ}


section Convergence

variable {K : Set V} {C : ℝ}

/-- On the strip `(a, b) × ℝ` where `u` is `C¹`, the loop at `s ∈ (a, b)` is `C¹` and its defect is
the defect of `u`. -/
private theorem contDiff_slice_and_sliceDefect_eq {b : ℝ} (hu : ContDiffOn ℝ 1 u (Ioo a b ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    ContDiff ℝ 1 (fun t ↦ u (s, t)) ∧
      ∀ t, sliceDefect X u (s, t) = deriv (fun t ↦ u (s, t)) t - X t (u (s, t)) :=
  ⟨hu.comp_contDiff (contDiff_const.prodMk contDiff_id) fun t ↦ ⟨hs, mem_univ t⟩,
    fun t ↦ sliceDefect_eq_deriv_sub ((hu.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ t⟩))⟩

/-- If the squared defect of a map, `C¹` on the strip `(a, b) × ℝ`, integrates to less than `h δ`
over a rectangle `[s, s + h] × [0, 1]` inside the strip, then some loop at a time `σ ∈ [s, s + h]`
has squared defect integral below `δ`. -/
private theorem exists_mem_Icc_integral_norm_sq_sliceDefect_lt_of_setLIntegral_lt {b : ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioo a b ×ˢ univ)) (hX : Continuous (uncurry X)) {s h δ : ℝ}
    (hh : 0 < h) (hs : Icc s (s + h) ⊆ Ioo a b)
    (hE : ∫⁻ z in Icc s (s + h) ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) <
      ENNReal.ofReal (h * δ)) :
    ∃ σ ∈ Icc s (s + h), ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (σ, t)‖ ^ 2 < δ := by
  by_contra! hge
  refine hE.not_ge ?_
  set f : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2)
  have hmeas : AEMeasurable f (volume.restrict (Icc s (s + h) ×ˢ Icc (0 : ℝ) 1)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (((continuousOn_sliceDefect (isOpen_Ioo.prod isOpen_univ) hu hX).norm.pow 2).mono
        (prod_mono hs (subset_univ _)))).aemeasurable
      (measurableSet_Icc.prod measurableSet_Icc)
  rw [Measure.volume_eq_prod, setLIntegral_prod f (by rwa [← Measure.volume_eq_prod])]
  calc ENNReal.ofReal (h * δ) = ∫⁻ _ in Icc s (s + h), ENNReal.ofReal δ := by
        rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_mul hh.le,
          mul_comm]
    _ ≤ ∫⁻ σ in Icc s (s + h), ∫⁻ t in Icc (0 : ℝ) 1, f (σ, t) := by
        refine setLIntegral_mono' measurableSet_Icc fun σ hσ ↦ ?_
        have heq : ∫⁻ t in Icc (0 : ℝ) 1, f (σ, t) =
            ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖sliceDefect X u (σ, t)‖ ^ 2) := by
          rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
            ofReal_integral_eq_lintegral_ofReal
              ((continuous_norm_sliceDefect_sq (isOpen_Ioo.prod isOpen_univ) hu hX
                fun t ↦ ⟨hs hσ, mem_univ t⟩).integrableOn_Icc)
              (Eventually.of_forall fun t ↦ sq_nonneg _)]
        rw [heq]
        exact ENNReal.ofReal_le_ofReal (hge σ hσ)

/-- Near a cluster point `y` of the loops in the topology of uniform convergence there are loops
with arbitrarily small defect: some loops at `σ_n → ∞`, with `σ_n > a`, converge uniformly to `y`
while their squared defect integrals tend to `0`. -/
theorem exists_tendstoUniformly_of_mapClusterPt (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hX : Continuous (uncurry X))
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    (hC : ∀ z ∈ Ioi a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C) {y : ℝ →ᵤ V}
    (hy : MapClusterPt y atTop fun s ↦ UniformFun.ofFun fun t ↦ u (s, t)) :
    ∃ σ : ℕ → ℝ, (∀ n, a < σ n) ∧ Tendsto σ atTop atTop ∧
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (σ n, t)‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformly (fun n t ↦ u (σ n, t)) (UniformFun.toFun y) atTop := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (a + 1, 0) ⟨lt_add_one a, trivial⟩)
  -- By the mean value inequality on the convex half-cylinder, `u` is `C`-Lipschitz, and so is
  -- each of its slices `s ↦ u (s, t)`.
  have hL : LipschitzOnWith C.toNNReal u (Ioi a ×ˢ univ) :=
    ((convex_Ioi a).prod convex_univ).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hu.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz))
      fun z hz ↦ (Real.le_toNNReal_iff_coe_le hC0).2 (hC z hz)
  have hLs (t : ℝ) : LipschitzOnWith C.toNNReal (fun s ↦ u (s, t)) (Ioi a) := by
    simpa [Function.comp_def] using
      hL.comp (LipschitzWith.prodMk_right t).lipschitzOnWith fun s hs ↦ ⟨hs, trivial⟩
  -- For each `n`, a late loop uniformly `1 / (n + 1)`-close to `y`, and a loop with small defect
  -- at most `1 / (n + 1)` later.
  have hsel : ∀ n : ℕ, ∃ s σ : ℝ, a < s ∧ (n : ℝ) ≤ s ∧ σ ∈ Icc s (s + 1 / (n + 1)) ∧
      (∀ t, dist (u (s, t)) (UniformFun.toFun y t) < 1 / (n + 1)) ∧
      ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (σ, t)‖ ^ 2 < 1 / (n + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨S, hS⟩ := eventually_atTop.1
      (eventually_exists_mem_Icc_integral_norm_sq_sliceDefect_lt hu hX hfin hε)
    obtain ⟨s, hs, hsy⟩ := frequently_atTop.1 (mapClusterPt_iff_frequently.1 hy _
      (Metric.eball_mem_nhds y (ENNReal.ofReal_pos.2 hε))) (max (max S (a + 1)) n)
    have hsSa : max S (a + 1) ≤ s := (le_max_left _ _).trans hs
    obtain ⟨σ, hσ, hσd⟩ := hS s ((le_max_left _ _).trans hsSa)
    refine ⟨s, σ, (lt_add_one a).trans_le ((le_max_right _ _).trans hsSa),
      (le_max_right _ _).trans hs, hσ, fun t ↦ ?_, hσd⟩
    rw [Metric.mem_eball] at hsy
    exact edist_lt_ofReal.1 ((UniformFun.edist_le.1 le_rfl t).trans_lt hsy)
  choose s σ has hns hσ hsy hσd using hsel
  have hσa : ∀ n, a < σ n := fun n ↦ (has n).trans_le (hσ n).1
  refine ⟨σ, hσa, tendsto_atTop_mono (fun n ↦ (hns n).trans (hσ n).1) tendsto_natCast_atTop_atTop,
    squeeze_zero (fun n ↦ intervalIntegral.integral_nonneg zero_le_one
      fun t _ ↦ sq_nonneg _) (fun n ↦ (hσd n).le) tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  -- The loops at `σ n` are within `(C + 1) / (n + 1)` of `y`.
  refine Metric.tendstoUniformly_iff.2 fun δ hδ ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ (C + 1) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C + 1)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn t
  have hσs : |σ n - s n| ≤ 1 / (n + 1) := by
    rw [abs_of_nonneg (sub_nonneg.2 (hσ n).1)]
    linarith [(hσ n).2]
  calc dist (UniformFun.toFun y t) (u (σ n, t))
      ≤ dist (u (σ n, t)) (u (s n, t)) + dist (u (s n, t)) (UniformFun.toFun y t) := by
        rw [dist_comm]; exact dist_triangle _ _ _
    _ ≤ C * (1 / (n + 1)) + 1 / (n + 1) :=
        add_le_add (((hLs t).dist_le_mul _ (hσa n) _ (has n)).trans <| by
          rw [Real.coe_toNNReal C hC0, Real.dist_eq]
          exact mul_le_mul_of_nonneg_left hσs hC0) (hsy n t).le
    _ = (C + 1) * (1 / (n + 1)) := by ring
    _ < δ := hn

/-- **The ω-limit loops are periodic solutions.** Let `X` be a continuous, `1`-periodic
time-dependent vector field and let `u` be `C¹` on the half-cylinder `s > a`, with derivative
bounded by `C` and with `1`-periodic loops `t ↦ u(s, t)` in a compact set `K`. If the squared norm
of the defect `∂_t u - X(t, u)` has finite integral over `(a, ∞) × [0, 1]`, then every cluster point
of the loops as `s → ∞`, in the topology of uniform convergence, is a `1`-periodic solution of
`x' = X(t, x)`. -/
theorem periodic_and_hasDerivAt_of_mapClusterPt (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K) (hX : Continuous (uncurry X))
    (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    (hC : ∀ z ∈ Ioi a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C) {y : ℝ →ᵤ V}
    (hy : MapClusterPt y atTop fun s ↦ UniformFun.ofFun fun t ↦ u (s, t)) :
    Periodic (UniformFun.toFun y) 1 ∧
      ∀ t, HasDerivAt (UniformFun.toFun y) (X t (UniformFun.toFun y t)) t := by
  obtain ⟨σ, hσa, -, hdef, hσy⟩ := exists_tendstoUniformly_of_mapClusterPt hu hX hfin hC hy
  -- A subsequence converges uniformly to a periodic solution, which is then `y`.
  obtain ⟨ψ, hψ, x, hxper, hx, hux⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral (fun _ ↦ hu) hX hXper hσa
      (fun n ↦ hper _ (hσa n)) hK (fun n ↦ huK _ (hσa n)) hdef
  have hyx : UniformFun.toFun y = x := funext fun t ↦ tendsto_nhds_unique
    ((hσy.tendsto_at t).comp hψ.tendsto_atTop) (hux.tendsto_at t)
  exact hyx ▸ ⟨hxper, hx⟩

/-- A derivative bound on the strip `(a, ∞) × [0, 1]` extends to the half-cylinder `(a, ∞) × ℝ`
when the slices `t ↦ u(s, t)` are `1`-periodic. -/
theorem norm_fderiv_le_of_periodic (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hC : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ‖fderiv ℝ u z‖ ≤ C) {z : ℝ × ℝ}
    (hz : z ∈ Ioi a ×ˢ (univ : Set ℝ)) : ‖fderiv ℝ u z‖ ≤ C := by
  set n : ℤ := ⌊z.2⌋
  have heq : (fun w : ℝ × ℝ ↦ u (w + (0, -(n : ℝ)))) =ᶠ[𝓝 z] u := by
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds hz] with ⟨s, t⟩ hw
    simpa only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, mul_one] using
      (hper s hw.1).sub_int_mul_eq n
  rw [← heq.fderiv_eq, fderiv_comp_add_right]
  refine hC _ ⟨by simpa only [Prod.fst_add, add_zero] using hz.1, ?_, ?_⟩ <;>
    simp only [Prod.snd_add] <;> linarith [Int.floor_le z.2, Int.lt_floor_add_one z.2]

/-- **Convergence of the loops when uniform cluster-point orbits are isolated.** Let `X` be a
continuous, `1`-periodic time-dependent vector field and let `u` be `C¹` on the half-cylinder
`s > a`, with derivative bounded by `C` and with `1`-periodic loops `t ↦ u(s, t)` in a compact set
`K`. Suppose that the squared norm of the defect `∂_t u - X(t, u)` has finite integral over
`(a, ∞) × [0, 1]`, and that the `1`-periodic solutions of `x' = X(t, x)` in `K` that are uniform
cluster points of the loops as `s → ∞` are isolated from each other: each has a uniform
neighbourhood containing no other such cluster point. Then the loops converge uniformly, as
`s → ∞`, to a single `1`-periodic solution `x`. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_mapClusterPt
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hK : IsCompact K) (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K) (hX : Continuous (uncurry X))
    (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    (hC : ∀ z ∈ Ioi a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C)
    (hiso : ∀ x : ℝ → V, Periodic x 1 → (∀ t, HasDerivAt x (X t (x t)) t) → (∀ t, x t ∈ K) →
      MapClusterPt (UniformFun.ofFun x) atTop (fun s ↦ UniformFun.ofFun fun t ↦ u (s, t)) →
      ∃ ε > 0, ∀ y : ℝ → V, Periodic y 1 → (∀ t, HasDerivAt y (X t (y t)) t) →
        (∀ t, y t ∈ K) →
        MapClusterPt (UniformFun.ofFun y) atTop (fun s ↦ UniformFun.ofFun fun t ↦ u (s, t)) →
        (∀ t, dist (y t) (x t) < ε) → y = x) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧
      TendstoUniformly (fun s t ↦ u (s, t)) x atTop := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (a + 1, 0) ⟨lt_add_one a, trivial⟩)
  -- By the mean value inequality on the convex half-cylinder, `u` is `C`-Lipschitz.
  have hL : LipschitzOnWith C.toNNReal u (Ioi a ×ˢ univ) :=
    ((convex_Ioi a).prod convex_univ).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hu.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz))
      fun z hz ↦ (Real.le_toNNReal_iff_coe_le hC0).2 (hC z hz)
  set ℓ : ℝ → ℝ →ᵤ V := fun s ↦ UniformFun.ofFun fun t ↦ u (s, t)
  -- The loops lie in the set `S` of `1`-periodic, `C`-Lipschitz loops in `K`, which is compact by
  -- the Arzelà–Ascoli theorem.
  set S : Set (ℝ →ᵤ V) := {f | Periodic (UniformFun.toFun f) 1 ∧ (∀ t, UniformFun.toFun f t ∈ K) ∧
    LipschitzWith C.toNNReal (UniformFun.toFun f)}
  have hScpt : IsCompact S := isCompact_setOf_periodic_lipschitzWith hK C.toNNReal
  have hmaps : MapsTo ℓ (Ici (a + 1)) S := fun s hs ↦
    have has : a < s := (lt_add_one a).trans_le hs
    ⟨hper s has, huK s has, by
      have h := hL.comp (LipschitzWith.prodMk_left s).lipschitzOnWith
        fun t (_ : t ∈ univ) ↦ ⟨has, trivial⟩
      rw [lipschitzOnWith_univ, mul_one] at h
      exact h⟩
  -- The loops depend `C`-Lipschitz continuously on `s`.
  have hcont : ContinuousOn ℓ (Ici (a + 1)) := by
    refine LipschitzOnWith.continuousOn (K := C.toNNReal) fun s hs s' hs' ↦
      UniformFun.edist_le.2 fun t ↦ ?_
    have hLs : LipschitzOnWith C.toNNReal (fun s ↦ u (s, t)) (Ioi a) := by
      simpa [Function.comp_def] using
        hL.comp (LipschitzWith.prodMk_right t).lipschitzOnWith fun s hs ↦ ⟨hs, trivial⟩
    exact hLs ((lt_add_one a).trans_le hs) ((lt_add_one a).trans_le hs')
  -- Its ω-limit points are periodic solutions in `K`, and these are isolated from each other.
  set O : Set (ℝ →ᵤ V) := {f | MapClusterPt f atTop ℓ}
  have hO : ∀ f ∈ O, Periodic (UniformFun.toFun f) 1 ∧
      (∀ t, HasDerivAt (UniformFun.toFun f) (X t (UniformFun.toFun f t)) t) ∧
      ∀ t, UniformFun.toFun f t ∈ K := by
    intro f hf
    have hfS : f ∈ S := by
      have h := (setOf_mapClusterPt_atTop_eq_iInter ℓ (a + 1)).subset hf
      exact closure_minimal hmaps.image_subset hScpt.isClosed
        (mem_iInter.1 h ⟨a + 1, mem_Ici.2 le_rfl⟩)
    obtain ⟨hfper, hf'⟩ :=
      periodic_and_hasDerivAt_of_mapClusterPt hu hper hK huK hX hXper hfin hC hf
    exact ⟨hfper, hf', hfS.2.1⟩
  have hdisc : IsDiscrete O := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx ↦ ?_
    obtain ⟨hxper, hx', hxK⟩ := hO x hx
    obtain ⟨ε, hε, hxε⟩ := hiso _ hxper hx' hxK hx
    refine ⟨Metric.eball x (ENNReal.ofReal ε), Metric.isOpen_eball, ?_⟩
    refine Subset.antisymm (fun y ⟨hyx, hy⟩ ↦ ?_) ?_
    · obtain ⟨hyper, hy', hyK⟩ := hO y hy
      exact hxε _ hyper hy' hyK hy fun t ↦
        edist_lt_ofReal.1 ((UniformFun.edist_le.1 le_rfl t).trans_lt hyx)
    · rintro y rfl
      exact ⟨Metric.mem_eball_self (ENNReal.ofReal_pos.2 hε), hx⟩
  obtain ⟨x, hxO, hx⟩ := exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected
    hScpt hcont hmaps hdisc.isTotallyDisconnected Subset.rfl
  obtain ⟨hxper, hx', _⟩ := hO x hxO
  exact ⟨UniformFun.toFun x, hxper, hx', UniformFun.tendsto_iff_tendstoUniformly.1 hx⟩

/-- **Convergence of the loops to an isolated periodic solution.** Let `X` be a continuous,
`1`-periodic time-dependent vector field and let `u` be `C¹` on the half-cylinder `s > a`, with
derivative bounded by `C` and with `1`-periodic loops `t ↦ u(s, t)` in a compact set `K`. Suppose
that the squared norm of the defect `∂_t u - X(t, u)` has finite integral over `(a, ∞) × [0, 1]`,
and that the `1`-periodic solutions of `x' = X(t, x)` in `K` are isolated: each has a uniform
neighbourhood containing no other. Then the loops converge uniformly, as `s → ∞`, to a single
`1`-periodic solution `x`. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_atTop (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K) (hX : Continuous (uncurry X))
    (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    (hC : ∀ z ∈ Ioi a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C)
    (hiso : ∀ x : ℝ → V, Periodic x 1 → (∀ t, HasDerivAt x (X t (x t)) t) → (∀ t, x t ∈ K) →
      ∃ ε > 0, ∀ y : ℝ → V, Periodic y 1 → (∀ t, HasDerivAt y (X t (y t)) t) →
        (∀ t, y t ∈ K) → (∀ t, dist (y t) (x t) < ε) → y = x) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧
      TendstoUniformly (fun s t ↦ u (s, t)) x atTop :=
  exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_mapClusterPt hu hper hK huK hX hXper hfin
    hC fun x hxper hx hxK _ ↦ (hiso x hxper hx hxK).imp fun _ ⟨hε, h⟩ ↦
      ⟨hε, fun y hyper hy hyK _ ↦ h y hyper hy hyK⟩

/-- **Convergence of the loops to the solution through the limit of their base points.** Let `X` be
a continuous, `1`-periodic time-dependent vector field and let `u` be `C¹` on the half-cylinder
`s > a`, with derivative bounded by `C` and with `1`-periodic loops `t ↦ u(s, t)` in a compact set
`K`. Suppose that the squared norm of the defect `∂_t u - X(t, u)` has finite integral over
`(a, ∞) × [0, 1]`. If the points `u(s, 0)` converge to `x(0)` as `s → ∞`, and `x` is the only
`1`-periodic solution of `x' = X(t, x)` with this initial point, then the loops converge uniformly
to `x`. -/
theorem tendstoUniformly_atTop_of_tendsto_apply_zero (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K) (hX : Continuous (uncurry X))
    (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    (hC : ∀ z ∈ Ioi a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C) {x : ℝ → V}
    (huniq : ∀ y : ℝ → V, Periodic y 1 → (∀ t, HasDerivAt y (X t (y t)) t) → y 0 = x 0 → y = x)
    (hux : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (x 0))) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atTop := by
  -- A uniform cluster point of the loops passes through `x 0`, so it is `x`.
  have hcl {y : ℝ → V} (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (X t (y t)) t)
      (h : MapClusterPt (UniformFun.ofFun y) atTop fun s ↦ UniformFun.ofFun fun t ↦ u (s, t)) :
      y = x := by
    have h₀ : MapClusterPt (y 0) atTop fun s ↦ u (s, 0) :=
      h.continuousAt_comp (UniformFun.uniformContinuous_eval V 0).continuous.continuousAt
    exact huniq y hyper hy (eq_of_nhds_neBot (h₀.clusterPt.mono hux))
  obtain ⟨y, hyper, hy, hlim⟩ := exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_mapClusterPt
    hu hper hK huK hX hXper hfin hC fun z hzper hz _ hzcl ↦ ⟨1, one_pos, fun y hyper hy _ hycl _ ↦
      (hcl hyper hy hycl).trans (hcl hzper hz hzcl).symm⟩
  rwa [← huniq y hyper hy (tendsto_nhds_unique (hlim.tendsto_at 0) hux)]

end Convergence

section NegativeEnd

open LinearIsometryEquiv (negFst)

/-! ### Negative ends

The defect only involves the `t`-derivative of `u`, so it is unchanged by the reflection
`(s, t) ↦ (-s, t)` of the cylinder. The loops of `u` on the half-cylinder `s < a` are the loops of
the reflected map `(s, t) ↦ u(-s, t)` on the half-cylinder `s > -a`, with the same defects, and the
convergence result above transfers to the negative end `s → -∞`. -/

/-- A derivative bound on the half-cylinder `s < a` holds for the reflected map
`(s, t) ↦ u(-s, t)` on `s > -a`: the reflection is an isometry of `ℝ × ℝ`. -/
private theorem norm_fderiv_comp_neg_fst_le {C : ℝ} (hC : ∀ z ∈ Iio a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C) :
    ∀ z ∈ Ioi (-a) ×ˢ univ, ‖fderiv ℝ (fun z ↦ u (-z.1, z.2)) z‖ ≤ C := by
  intro z hz
  rw [fderiv_comp_neg_fst]
  exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ (negFst ℝ ℝ ℝ)).trans_le
    (hC _ ⟨neg_lt.1 hz.1, trivial⟩)

/-- **Convergence of the loops to an isolated periodic solution at the negative end.** Let `X` be
a continuous, `1`-periodic time-dependent vector field and let `u` be `C¹` on the half-cylinder
`s < a`, with derivative bounded by `C` and with `1`-periodic loops `t ↦ u(s, t)` in a compact set
`K`. Suppose that the squared norm of the defect `∂_t u - X(t, u)` has finite integral over
`(-∞, a) × [0, 1]`, and that the `1`-periodic solutions of `x' = X(t, x)` in `K` are isolated: each
has a uniform neighbourhood containing no other. Then the loops converge uniformly, as `s → -∞`,
to a single `1`-periodic solution `x`. -/
theorem exists_periodic_hasDerivAt_tendstoUniformly_atBot {K : Set V} {C : ℝ}
    (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hK : IsCompact K) (huK : ∀ s, s < a → ∀ t, u (s, t) ∈ K) (hX : Continuous (uncurry X))
    (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hfin : ∫⁻ z in Iio a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    (hC : ∀ z ∈ Iio a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C)
    (hiso : ∀ x : ℝ → V, Periodic x 1 → (∀ t, HasDerivAt x (X t (x t)) t) → (∀ t, x t ∈ K) →
      ∃ ε > 0, ∀ y : ℝ → V, Periodic y 1 → (∀ t, HasDerivAt y (X t (y t)) t) →
        (∀ t, y t ∈ K) → (∀ t, dist (y t) (x t) < ε) → y = x) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧
      TendstoUniformly (fun s t ↦ u (s, t)) x atBot := by
  obtain ⟨x, hxper, hx, hux⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_atTop (contDiffOn_comp_neg_fst hu)
      (fun s hs ↦ hper (-s) (neg_lt.1 hs)) hK (fun s hs ↦ huK (-s) (neg_lt.1 hs)) hX hXper
      (by rwa [setLIntegral_norm_sq_sliceDefect_comp_neg_fst]) (norm_fderiv_comp_neg_fst_le hC)
      hiso
  refine ⟨x, hxper, hx, Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_⟩
  simpa only [Function.comp_apply, neg_neg] using
    tendsto_neg_atBot_atTop.eventually (Metric.tendstoUniformly_iff.1 hux ε hε)

/-- **Convergence of the loops to the solution through the limit of their base points, at the
negative end.** The counterpart of `TauCeti.tendstoUniformly_atTop_of_tendsto_apply_zero` for the
half-cylinder `s < a`: if the points `u(s, 0)` converge to `x(0)` as `s → -∞`, and `x` is the only
`1`-periodic solution of `x' = X(t, x)` with this initial point, then the loops converge uniformly
to `x`. -/
theorem tendstoUniformly_atBot_of_tendsto_apply_zero {K : Set V} {C : ℝ}
    (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hK : IsCompact K) (huK : ∀ s, s < a → ∀ t, u (s, t) ∈ K) (hX : Continuous (uncurry X))
    (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hfin : ∫⁻ z in Iio a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    (hC : ∀ z ∈ Iio a ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C) {x : ℝ → V}
    (huniq : ∀ y : ℝ → V, Periodic y 1 → (∀ t, HasDerivAt y (X t (y t)) t) → y 0 = x 0 → y = x)
    (hux : Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (x 0))) :
    TendstoUniformly (fun s t ↦ u (s, t)) x atBot := by
  have h := tendstoUniformly_atTop_of_tendsto_apply_zero (contDiffOn_comp_neg_fst hu)
    (fun s hs ↦ hper (-s) (neg_lt.1 hs)) hK (fun s hs ↦ huK (-s) (neg_lt.1 hs)) hX hXper
    (by rwa [setLIntegral_norm_sq_sliceDefect_comp_neg_fst]) (norm_fderiv_comp_neg_fst_le hC) huniq
    (hux.comp tendsto_neg_atTop_atBot)
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  simpa only [Function.comp_apply, neg_neg] using
    tendsto_neg_atBot_atTop.eventually (Metric.tendstoUniformly_iff.1 h ε hε)

end NegativeEnd

section Neck

variable {K : Set V}

/-- **Loops with small defect are close to periodic solutions.** Let `X` be a continuous,
`1`-periodic time-dependent vector field and `K` a compact set. For every `ε > 0` there is `δ > 0`
such that every `C¹`, `1`-periodic loop `γ` in `K` whose defect `γ' - X(t, γ)` has squared `L²` norm
below `δ` over `[0, 1]` is uniformly within `ε` of a `1`-periodic solution of `x' = X(t, x)` with
values in `K`. -/
theorem exists_pos_forall_exists_periodic_hasDerivAt_dist_lt (hK : IsCompact K)
    (hX : Continuous (uncurry X)) (hXper : ∀ v, Periodic (fun t ↦ X t v) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ γ : ℝ → V, ContDiff ℝ 1 γ → Periodic γ 1 → (∀ t, γ t ∈ K) →
      ∫ t in (0 : ℝ)..1, ‖deriv γ t - X t (γ t)‖ ^ 2 < δ →
      ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧ (∀ t, x t ∈ K) ∧
        ∀ t, dist (γ t) (x t) < ε := by
  by_contra! h
  -- Loops with squared defect integrals below `1 / (n + 1)`, each uniformly `ε`-far from every
  -- periodic solution in `K`, have a subsequence converging to such a solution.
  choose γ hγ hper hγK hγX hfar using fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨ψ, -, x, hxper, hx, hxK, hux⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral_deriv_sub hγ hper hK hγK hX
      hXper (squeeze_zero (fun n ↦ intervalIntegral.integral_nonneg zero_le_one
        fun t _ ↦ sq_nonneg _) (fun n ↦ (hγX n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hux ε hε).exists
  obtain ⟨t, ht⟩ := hfar (ψ n) x hxper hx hxK
  exact ht.not_gt (by rw [dist_comm]; exact hn t)

/-- **Isolated periodic solutions are uniformly separated.** Let `X` be a continuous, `1`-periodic
time-dependent vector field and `K` a compact set. If the `1`-periodic solutions of `x' = X(t, x)`
in `K` are isolated, each having a uniform neighbourhood containing no other, then there is
`ε > 0` such that two of them that are uniformly within `ε` of each other coincide. -/
theorem exists_pos_forall_eq_of_forall_dist_lt (hK : IsCompact K) (hX : Continuous (uncurry X))
    (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hiso : ∀ x : ℝ → V, Periodic x 1 → (∀ t, HasDerivAt x (X t (x t)) t) → (∀ t, x t ∈ K) →
      ∃ ε > 0, ∀ y : ℝ → V, Periodic y 1 → (∀ t, HasDerivAt y (X t (y t)) t) →
        (∀ t, y t ∈ K) → (∀ t, dist (y t) (x t) < ε) → y = x) :
    ∃ ε > 0, ∀ x y : ℝ → V, Periodic x 1 → (∀ t, HasDerivAt x (X t (x t)) t) →
      (∀ t, x t ∈ K) → Periodic y 1 → (∀ t, HasDerivAt y (X t (y t)) t) → (∀ t, y t ∈ K) →
      (∀ t, dist (x t) (y t) < ε) → x = y := by
  by_contra! h
  choose x y hxper hx hxK hyper hy hyK hxy hne using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  -- Periodic solutions are `C¹` loops with vanishing defect, so a subsequence of the `x n`
  -- converges uniformly to a periodic solution `z` in `K`.
  have hderiv (n : ℕ) : deriv (x n) = fun t ↦ X t (x n t) := funext fun t ↦ (hx n t).deriv
  have hC1 (n : ℕ) : ContDiff ℝ 1 (x n) := contDiff_one_of_hasDerivAt hX (hx n)
  obtain ⟨ψ, hψ, z, hzper, hz, hzK, hxz⟩ :=
    exists_periodic_hasDerivAt_tendstoUniformly_of_tendsto_integral_deriv_sub hC1 hxper hK hxK hX
      hXper (by simp [hderiv])
  obtain ⟨ε, hε, hzε⟩ := hiso z hzper hz hzK
  -- Eventually both `x (ψ n)` and `y (ψ n)` lie in the uniform `ε`-neighbourhood of `z`.
  obtain ⟨n, hxn, hn⟩ := ((Metric.tendstoUniformly_iff.1 hxz (ε / 2) (half_pos hε)).and
    (hψ.tendsto_atTop.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat).eventually
      (gt_mem_nhds (half_pos hε))))).exists
  have hxzn : x (ψ n) = z := hzε _ (hxper _) (hx _) (hxK _) fun t ↦ by
    rw [dist_comm]; exact (hxn t).trans (half_lt_self hε)
  have hyzn : y (ψ n) = z := hzε _ (hyper _) (hy _) (hyK _) fun t ↦
    calc dist (y (ψ n) t) (z t) ≤ dist (x (ψ n) t) (y (ψ n) t) + dist (z t) (x (ψ n) t) := by
          rw [dist_comm (x (ψ n) t)]; exact dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((hxy _ t).trans hn) (hxn t)
      _ = ε := add_halves ε
  exact hne _ (hxzn.trans hyzn.symm)

/-- Let every `C¹`, `1`-periodic loop in `K` with squared defect integral below `δ` be within
`e / 2` of a periodic solution in `K`. Let `u` be `C¹` on a strip `(a, b) × ℝ`, with derivative
bounded by `C ≥ 0` and `1`-periodic loops in `K`, and let `[s, s + h]` lie in `(a, b)`, where
`C h ≤ e / 2`. If the squared defect integrates to less than `h δ` over `(a, b) × [0, 1]`, then
the loop at `s` is within `e` of a periodic solution in `K`. -/
private theorem exists_periodic_hasDerivAt_forall_dist_lt_of_Icc_subset {b C δ e h s : ℝ}
    (hclose : ∀ γ : ℝ → V, ContDiff ℝ 1 γ → Periodic γ 1 → (∀ t, γ t ∈ K) →
      ∫ t in (0 : ℝ)..1, ‖deriv γ t - X t (γ t)‖ ^ 2 < δ →
      ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧ (∀ t, x t ∈ K) ∧
        ∀ t, dist (γ t) (x t) < e / 2)
    (hX : Continuous (uncurry X)) (hC₀ : 0 ≤ C) (hh : 0 < h) (hCh : C * h ≤ e / 2)
    (hu : ContDiffOn ℝ 1 u (Ioo a b ×ˢ univ)) (hper : ∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ s ∈ Ioo a b, ∀ t, u (s, t) ∈ K) (hC : ∀ z ∈ Ioo a b ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C)
    (hs : Icc s (s + h) ⊆ Ioo a b)
    (hE : ∫⁻ z in Ioo a b ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) <
      ENNReal.ofReal (h * δ)) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧ (∀ t, x t ∈ K) ∧
      ∀ t, dist (u (s, t)) (x t) < e := by
  -- Some loop at most `h` later has small defect, so it is within `e / 2` of a solution.
  obtain ⟨σ, hσ, hσδ⟩ := exists_mem_Icc_integral_norm_sq_sliceDefect_lt_of_setLIntegral_lt hu hX
    hh hs ((lintegral_mono_set (prod_mono hs le_rfl)).trans_lt hE)
  obtain ⟨hγ, hdef⟩ := contDiff_slice_and_sliceDefect_eq (X := X) hu (hs hσ)
  obtain ⟨x, hxper, hx, hxK, hxd⟩ := hclose _ hγ (hper σ (hs hσ)) (huK σ (hs hσ))
    (by simpa only [hdef] using hσδ)
  refine ⟨x, hxper, hx, hxK, fun t ↦ ?_⟩
  have hsσ : |s - σ| ≤ h := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hσ.1])]
    linarith [hσ.2]
  calc dist (u (s, t)) (x t) ≤ dist (u (s, t)) (u (σ, t)) + dist (u (σ, t)) (x t) :=
        dist_triangle _ _ _
    _ < e / 2 + e / 2 := add_lt_add_of_le_of_lt ((dist_le_mul_abs_sub_of_norm_fderiv_le
        (hu.differentiableOn one_ne_zero) hC
        (hs ⟨le_rfl, by linarith⟩) (hs hσ) t).trans ((mul_le_mul_of_nonneg_left hsσ hC₀).trans
          hCh)) (hxd t)
    _ = e := add_halves e

/-- **A long cylinder with small defect stays near a single periodic solution.** Let `X` be a
continuous, `1`-periodic time-dependent vector field and `K` a compact set in which the
`1`-periodic solutions of `x' = X(t, x)` are isolated, each having a uniform neighbourhood
containing no other. For every bound `C` and every `ε > 0` there are `δ > 0` and a margin `η > 0`
with the following property, uniformly in the length of the strip. Let `u` be `C¹` on a strip
`(a, b) × ℝ` with `a + η ≤ b - η`, with derivative bounded by `C` and `1`-periodic loops
`t ↦ u(s, t)` in `K`. If the squared defect `‖∂_t u - X(t, u)‖²` integrates to less than `δ` over
`(a, b) × [0, 1]`, then there is a single `1`-periodic solution `x` in `K` such that every loop at
`s ∈ [a + η, b - η]` is uniformly within `ε` of `x`.

Each loop with small defect is close to some periodic solution
(`TauCeti.exists_pos_forall_exists_periodic_hasDerivAt_dist_lt`); the loops vary continuously
in `s`, and distinct periodic solutions are uniformly separated
(`TauCeti.exists_pos_forall_eq_of_forall_dist_lt`), so by connectedness of `[a + η, b - η]` the
solution does not change along the strip. -/
theorem exists_pos_forall_exists_periodic_hasDerivAt_forall_dist_lt (hK : IsCompact K)
    (hX : Continuous (uncurry X)) (hXper : ∀ v, Periodic (fun t ↦ X t v) 1)
    (hiso : ∀ x : ℝ → V, Periodic x 1 → (∀ t, HasDerivAt x (X t (x t)) t) → (∀ t, x t ∈ K) →
      ∃ ε > 0, ∀ y : ℝ → V, Periodic y 1 → (∀ t, HasDerivAt y (X t (y t)) t) →
        (∀ t, y t ∈ K) → (∀ t, dist (y t) (x t) < ε) → y = x)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ ⦃u : ℝ × ℝ → V⦄ ⦃a b : ℝ⦄, a + η ≤ b - η →
      ContDiffOn ℝ 1 u (Ioo a b ×ˢ univ) → (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ s ∈ Ioo a b, ∀ t, u (s, t) ∈ K) → (∀ z ∈ Ioo a b ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) <
        ENNReal.ofReal δ →
      ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (X t (x t)) t) ∧ (∀ t, x t ∈ K) ∧
        ∀ s ∈ Icc (a + η) (b - η), ∀ t, dist (u (s, t)) (x t) < ε := by
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_pos_forall_eq_of_forall_dist_lt hK hX hXper hiso
  -- Work at the scale `e ≤ ε` with `3 e ≤ ε₀`, and with a margin `η` such that `C η < e / 2`.
  set e := min ε (ε₀ / 3)
  have he : 0 < e := lt_min hε (by positivity)
  obtain ⟨δ₁, hδ₁, hclose⟩ :=
    exists_pos_forall_exists_periodic_hasDerivAt_dist_lt hK hX hXper (half_pos he)
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  set η := e / (2 * (C' + 1))
  have hη : 0 < η := by positivity
  have hCη : C' * η < e / 2 := by
    rw [show C' * η = e / 2 * (C' / (C' + 1)) by simp only [η]; field_simp]
    exact mul_lt_of_lt_one_right (half_pos he) ((div_lt_one (by positivity)).2 (lt_add_one C'))
  refine ⟨η / 2 * δ₁, by positivity, η, hη, fun u a b hab hu hper huK hC hE ↦ ?_⟩
  have hC'u : ∀ z ∈ Ioo a b ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C' := fun z hz ↦
    (hC z hz).trans (le_max_left _ _)
  have hIsub : Icc (a + η) (b - η) ⊆ Ioo a b := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- Every loop of the window is within `e` of a periodic solution.
  have hnear (s : ℝ) (hs : s ∈ Icc (a + η) (b - η)) :=
    exists_periodic_hasDerivAt_forall_dist_lt_of_Icc_subset hclose hX hC' (half_pos hη)
      (by nlinarith) hu hper huK hC'u
      (fun σ hσ ↦ ⟨by linarith [hs.1, hσ.1], by linarith [hs.2, hσ.2]⟩) hE
  -- Periodic solutions within `e` of loops at times at most `η` apart are within `5 e / 2` of each
  -- other, hence coincide.
  have hsame : ∀ s ∈ Icc (a + η) (b - η), ∀ s' ∈ Icc (a + η) (b - η), |s - s'| ≤ η →
      ∀ x x' : ℝ → V, Periodic x 1 → (∀ t, HasDerivAt x (X t (x t)) t) → (∀ t, x t ∈ K) →
      Periodic x' 1 → (∀ t, HasDerivAt x' (X t (x' t)) t) → (∀ t, x' t ∈ K) →
      (∀ t, dist (u (s, t)) (x t) < e) → (∀ t, dist (u (s', t)) (x' t) < e) → x = x' := by
    intro s hs s' hs' hss' x x' hxper hx hxK hx'per hx' hx'K hxd hx'd
    refine hsep x x' hxper hx hxK hx'per hx' hx'K fun t ↦ ?_
    calc dist (x t) (x' t) ≤ dist (x t) (u (s, t)) + dist (u (s, t)) (u (s', t)) +
          dist (u (s', t)) (x' t) := dist_triangle4 _ _ _ _
      _ < e + e / 2 + e := by
          gcongr
          · rw [dist_comm]; exact hxd t
          · exact (dist_le_mul_abs_sub_of_norm_fderiv_le (hu.differentiableOn one_ne_zero) hC'u
              (hIsub hs) (hIsub hs') t).trans_lt
              ((mul_le_mul_of_nonneg_left hss' hC').trans_lt hCη)
          · exact hx'd t
      _ ≤ ε₀ := by linarith [min_le_right ε (ε₀ / 3)]
  -- The solution near the first loop of the window is near every loop of it.
  obtain ⟨x, hxper, hx, hxK, hxd⟩ := hnear (a + η) ⟨le_rfl, hab⟩
  refine ⟨x, hxper, hx, hxK, fun s hs t ↦ ?_⟩
  refine (forall_dist_lt_of_forall_exists_dist_lt
    (P := fun y ↦ Periodic y 1 ∧ (∀ t, HasDerivAt y (X t (y t)) t) ∧ ∀ t, y t ∈ K) hη
    (fun s hs ↦ ?_) (fun s hs s' hs' hss' y y' hy hy' ↦ hsame s hs s' hs' hss' y y' hy.1 hy.2.1
      hy.2.2 hy'.1 hy'.2.1 hy'.2.2) ⟨hxper, hx, hxK⟩ hxd s hs t).trans_le (min_le_left _ _)
  obtain ⟨y, hyper, hy, hyK, hyd⟩ := hnear s hs
  exact ⟨y, ⟨hyper, hy, hyK⟩, hyd⟩

end Neck

end TauCeti
