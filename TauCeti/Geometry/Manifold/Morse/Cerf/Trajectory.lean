/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Analysis.Calculus.Morse.Cerf.Trajectory
public import TauCeti.Geometry.Manifold.Morse.Cerf.NormalForm
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
-- Private: used only inside proofs.
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Analysis.Calculus.Morse.Pi
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.SliceChart
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Geometry.Manifold.IntegralCurve.Barrier
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The trajectory joining the two critical points born at a birth, on a manifold

Let `f s : M → ℝ` be a one-parameter family of functions on a manifold `M` with vector fields
`X s` along which `f s` does not increase, such as the negative gradients of a metric. Suppose
that near a birth point the family is, in charts `ψ s` of `M`, the separated sum

`(a, y) ↦ g s a + Q y`

on a fixed neighbourhood `U` of `(x, b)` in the `L²` product `ℝ × F`, where `(g t)'` vanishes to
second order at `x` with `0 < (g t)'''(x)` and `b` is a nondegenerate critical point of `Q`, and
that `X s` reads there as the negative gradient of the separated sum, as it does for a metric which
is Euclidean in the charts. Then for `s` on the birth side of `t`, the two critical points `p < q`
of `g s` near `x` give points `ψ_s⁻¹ (p, b)` and `ψ_s⁻¹ (q, b)` of `M`, joined by exactly one
unparametrized integral curve of `X s`
(`TauCeti.exists_pos_eventually_isMIntegralCurve_of_eqOn_separatedSum`). The uniqueness concerns
all the integral curves of `X s` on `M`, including those that might leave the chart.

**Cerf's normal form.** At a birth–death point, Cerf's normal form
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart`) supplies a
single chart `Ψ` of `ℝ × M` which preserves the parameter, in which
`f s = y³ / 3 - σ(s) y + c(s) + Q z` with `σ(t) = 0`, `σ'(t) ≠ 0` and `Q` a nondegenerate
diagonal quadratic form. Its slices `Ψ.slice hΨ s` (`OpenPartialHomeomorph.slice`) are charts of
`M` of the kind above, on a common neighbourhood of the birth point, once the coordinates `(y, z)`
are given the `L²` product metric
(`TauCeti.exists_pos_eventually_isMIntegralCurve_of_slice_eq_separatedSum`). The critical points
of the normal form are then the points `Ψ⁻¹ (s, (∓√σ(s), 0))`, for `s` on the side of `t` where
`σ(s) > 0`, and they are joined by exactly one unparametrized integral curve of `X s` whenever
`X s` reads in the slices as the negative gradient of the normal form
(`TauCeti.eventually_exists_isMIntegralCurve_of_slice_eq_birthDeathPotential`). At a birth–death
point of a family of class `C^{2k + 15}`, Cerf's chart, with the `L²` metric on its coordinates
(`HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart_withLp`), provides all of
this except the vector fields when `k ≥ 2`
(`HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart_and_isMIntegralCurve`).
The comparison with the trajectories of a metric which is not Euclidean in the chart is not
treated here.

This is the Euclidean statement `TauCeti.exists_pos_eventually_isIntegralCurve_of_eqOn_separatedSum`
transferred to manifolds, and the proof is the same energy argument. The energy `g s p - g s q` of
a trajectory between the newborn pair tends to `0` with `s - t`, while crossing a fixed annulus
around `(x, b)`, on which the gradient of the separated sum is bounded below, costs a fixed amount
of energy (`TauCeti.exists_pos_eventually_le_norm_gradient_separatedSum_and_sub_lt_mul`). On a
manifold the annulus is read in the chart `ψ s`: the energy barrier
`TauCeti.mem_source_and_dist_le_of_sub_lt_mul` keeps every integral curve between the newborn pair
in the chart, where `IsIntegralCurve.isMIntegralCurve_symm_comp` and the Euclidean uniqueness
apply.

## Main results

* `TauCeti.exists_pos_eventually_isMIntegralCurve_of_eqOn_separatedSum`: the newborn pair of a
  family that is a separated sum in charts near a birth point, and the unique integral curve of
  `X s` joining it.
* `TauCeti.exists_pos_eventually_isMIntegralCurve_of_slice_eq_separatedSum`: the same in the
  slices of a single parameter-preserving chart of `ℝ × M`.
* `TauCeti.eventually_exists_isMIntegralCurve_of_slice_eq_birthDeathPotential`: in a chart in which
  the family is in Cerf's normal form, the unique integral curve joining the points
  `Ψ⁻¹ (s, (∓√σ(s), 0))`.
* `HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart_withLp`: Cerf's chart at
  a birth–death point, with the `L²` metric on its coordinates.
* `HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart_and_isMIntegralCurve`:
  at a birth–death point, Cerf's chart, and the unique integral curve joining the points
  `Ψ⁻¹ (s, (∓√σ(s), 0))` for every family of descent fields which read in it as the Euclidean
  negative gradient.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (births and deaths in generic one-parameter families).
-/

public section

open Filter Function Module Set
open scoped Topology Gradient Manifold

namespace TauCeti

/-! ### The birth on a manifold -/

section Birth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : ℝ → ℝ → ℝ} {t x : ℝ} {Q : F → ℝ}

/-- **The birth on a manifold, for a family that is a separated sum in charts.** Let `g s` be a
family of functions of one variable, jointly `C³` at `(t, x)` with `(g t)'(x) = 0`,
`(g t)''(x) = 0` and `0 < (g t)'''(x)`, and let `Q` be a differentiable function on a
finite-dimensional real inner product space `F` with a nondegenerate critical point `b`. Let
`f s : M → ℝ` be differentiable functions on a Hausdorff manifold `M` and `X s` vector fields on
`M` along which they do not increase. Suppose that for `s` close to `t` there are charts `ψ s` of
`M`, differentiable in both directions, whose targets contain a fixed neighbourhood `U` of `(x, b)`
in the `L²` product `ℝ × F`, in which on `U` the function `f s` is the separated sum
`(a, y) ↦ g s a + Q y` and the field `X s` is its negative gradient. There is `r > 0` such that,
for every `s` close to `t` with `(g s)'(x) < 0`, there are `p < x < q` in `(x - r, x + r)` with:

* the critical points of `g s` in `(x - r, x + r)` are `p` and `q`;
* there is a negative gradient trajectory `γ` of `g s` with values in `(p, q)`, from `p` to `q`,
  such that `σ ↦ ψ_s⁻¹ (γ σ, b)` is an integral curve of `X s`, and every integral curve of `X s`
  on `M` from `ψ_s⁻¹ (p, b)` to `ψ_s⁻¹ (q, b)` is one of its time translates.

The points `ψ_s⁻¹ (p, b)` and `ψ_s⁻¹ (q, b)` are the pair born at the birth, and they are joined
by exactly one unparametrized integral curve of `X s`, among all the integral curves on `M`, not
only those in the chart. -/
theorem exists_pos_eventually_isMIntegralCurve_of_eqOn_separatedSum [T2Space M]
    {f : ℝ → M → ℝ} {X : ℝ → (w : M) → TangentSpace I w}
    {ψ : ℝ → OpenPartialHomeomorph M (WithLp 2 (ℝ × F))} {b : F}
    {U : Set (WithLp 2 (ℝ × F))}
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hQ : Differentiable ℝ Q) (hb : IsNondegenerateCriticalPoint Q b)
    (hU : U ∈ 𝓝 (WithLp.toLp 2 (x, b)))
    (hψ : ∀ᶠ s in 𝓝 t, (ψ s).MDifferentiable I 𝓘(ℝ, WithLp 2 (ℝ × F)) ∧ U ⊆ (ψ s).target)
    (hfU : ∀ᶠ s in 𝓝 t, EqOn (f s ∘ (ψ s).symm) (separatedSum (g s) Q) U)
    (hXU : ∀ᶠ s in 𝓝 t, ∀ y ∈ U,
      mvfderiv I (ψ s) ((ψ s).symm y) (X s ((ψ s).symm y)) = -∇ (separatedSum (g s) Q) y)
    (hf : ∀ᶠ s in 𝓝 t, MDifferentiable I 𝓘(ℝ) (f s) ∧ ∀ w, mvfderiv I (f s) w (X s w) ≤ 0) :
    ∃ r > 0, ∀ᶠ s in 𝓝 t, deriv (g s) x < 0 → ∃ p q : ℝ,
      p ∈ Ioo (x - r) x ∧ q ∈ Ioo x (x + r) ∧
      {a ∈ Ioo (x - r) (x + r) | deriv (g s) a = 0} = {p, q} ∧
      ∃ γ : ℝ → ℝ, IsIntegralCurve γ (fun _ a ↦ -∇ (g s) a) ∧ (∀ σ, γ σ ∈ Ioo p q) ∧
        Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) ∧
        IsMIntegralCurve (fun σ ↦ (ψ s).symm (WithLp.toLp 2 (γ σ, b))) (X s) ∧
        ∀ z : ℝ → M, IsMIntegralCurve z (X s) →
          Tendsto z atBot (𝓝 ((ψ s).symm (WithLp.toLp 2 (p, b)))) →
          Tendsto z atTop (𝓝 ((ψ s).symm (WithLp.toLp 2 (q, b)))) →
          ∃ τ, z = fun σ ↦ (ψ s).symm (WithLp.toLp 2 (γ (σ + τ), b)) := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨ε, hε, s₁, r₁, κ, hεs, hsr, hrR, hκ, hev⟩ :=
    exists_pos_eventually_le_norm_gradient_separatedSum_and_sub_lt_mul hg h1 h2 h3 hQ hb hR
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev, hψ, hfU, hXU, hf] with s hev ⟨hψd, hUt⟩ hfUs hXUs ⟨hfd, hdec⟩ hneg
  obtain ⟨hgd, hgrad, p, q, hp, hq, hpx, hqx, hset, -, -, henergy, γ, hγ, hmem, hγx, hbot, htop,
    huniq⟩ := hev hneg
  simp only [EqOn, comp_apply] at hfUs
  set e := ψ s
  set G := separatedSum (g s) Q with hG
  set c₀ := WithLp.toLp 2 (x, b) with hc₀
  have hεI {a : ℝ} (ha : dist a x < ε) : dist (WithLp.toLp 2 (a, b)) c₀ < ε := by
    rwa [(WithLp.isometry_toLp_prodMk_right 2 b).dist_eq a x]
  have hεU {y} (hy : dist y c₀ < ε) : y ∈ U := hRU (Metric.mem_ball.2 (by linarith))
  have hγd (σ : ℝ) : DifferentiableAt ℝ (g s) (γ σ) := hgd _ (by linarith [hγx σ])
  -- Within distance `r₁` of `(x, b)` the separated sum is differentiable.
  have hGd (w : WithLp 2 (ℝ × F)) (hw : dist w c₀ ≤ r₁) : DifferentiableAt ℝ G w := by
    refine (hasGradientAt_separatedSum (hgd _ ?_) (hQ _)).differentiableAt
    exact (by simpa [hc₀] using WithLp.dist_fst_le w c₀ : dist w.fst x ≤ dist w c₀).trans hw
  -- Read in the chart, an integral curve of `X s` near `(x, b)` solves `w' = -∇ G (w)`.
  have hread {z : ℝ → M} (hz : IsMIntegralCurve z (X s)) {σ : ℝ} (hσ : z σ ∈ e.source)
      (hσR : dist (e (z σ)) c₀ < R) : HasDerivAt (e ∘ z) (-∇ G (e (z σ))) σ := by
    rw [← hXUs _ (hRU (Metric.mem_ball.2 hσR)), e.left_inv hσ]
    exact Manifold.hasDerivAt_comp_curve (hψd.mdifferentiableAt hσ) (hz σ)
  refine ⟨p, q, hp, hq, hset, γ, hγ, hmem, hbot, htop, ?_, fun z hz hzp hzq ↦ ?_⟩
  · -- The trajectory `σ ↦ (γ σ, b)` of the separated sum, carried to `M` by the chart.
    exact (hγ.separatedSum (isIntegralCurve_const_neg_gradient_iff.2 (gradient_eq_zero_iff.2
      hb.fderiv_eq_zero)) hγd fun _ ↦ hQ _).isMIntegralCurve_symm_comp hψd
        (fun σ ↦ hUt (hεU (hεI (hγx σ)))) fun σ ↦ hXUs _ (hεU (hεI (hγx σ)))
  · -- Every integral curve of `X s` between the newborn pair stays in the chart, near `(x, b)`.
    have hpt : WithLp.toLp 2 (p, b) ∈ e.target := hUt (hεU (hεI hpx))
    have hqt : WithLp.toLp 2 (q, b) ∈ e.target := hUt (hεU (hεI hqx))
    -- Read in the chart, `z` tends to `(p, b)` and `(q, b)`.
    have hlim {y} (hy : y ∈ e.target) {l} (h : Tendsto z l (𝓝 (e.symm y))) :
        Tendsto (e ∘ z) l (𝓝 y) :=
      e.right_inv hy ▸ (e.continuousAt (e.map_target hy)).tendsto.comp h
    -- The energy `g s p - g s q` of `z` is too small for it to cross the annulus
    -- `s₁ < dist w (x, b) < r₁`, so it stays where `X s` reads as `-∇ G`.
    have hconf := mem_source_and_dist_le_of_sub_lt_mul (φ := G) hz.continuous
      ((Metric.closedBall_subset_ball hrR).trans (hRU.trans hUt))
      (fun τ hτ hτr ↦ hread hz hτ (hτr.trans hrR))
      (fun τ hτ hτr ↦ by rw [← hfUs (hRU (Metric.mem_ball.2 (hτr.trans_lt hrR))), e.left_inv hτ])
      hGd (hz.antitone_comp (fun _ ↦ hfd _) fun _ ↦ hdec _) hκ
      (fun w h₁ h₂ ↦ mul_norm_neg_gradient_le_neg_fderiv (hgrad w h₁ h₂)) (hfd _).continuousAt
      (hfd _).continuousAt hzp hzq (e.map_target hpt) (by rw [e.right_inv hpt]; linarith [hεI hpx])
      -- The `Q b` terms of the two values of the separated sum cancel.
      (by simpa only [hfUs (hεU (hεI hpx)), hfUs (hεU (hεI hqx)), hG, separatedSum_apply,
        WithLp.toLp_fst, WithLp.toLp_snd, add_sub_add_right_eq_sub] using henergy)
    obtain ⟨τ, hτ⟩ := IsIntegralCurve.exists_eq_toLp_comp_add_of_separatedSum hQ hγd huniq
      (fun σ ↦ hread hz (hconf σ).1 ((hconf σ).2.trans_lt hrR)) (hlim hpt hzp) (hlim hqt hzq)
    exact ⟨τ, funext fun σ ↦ by rw [← congrFun hτ σ, comp_apply, e.left_inv (hconf σ).1]⟩

end Birth

/-! ### The birth in a chart of `ℝ × M` -/

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : ℝ → ℝ → ℝ} {t x : ℝ} {Q : F → ℝ}

/-- **The birth on a manifold, in a chart of `ℝ × M`.** Let `Ψ` be a chart of `ℝ × M` into
`ℝ × (ℝ × F)`, with the `L²` product metric on `ℝ × F`, which preserves the parameter, so that
its slices `Ψ.slice hΨ s` are charts of `M`, differentiable in both directions for `s` close to
`t`. Suppose that near the point `(t, (x, b))` of its target, read in `Ψ`, the function `f s` is
the separated sum `(a, y) ↦ g s a + Q y` and the field `X s` is its negative gradient, where
`(g t)'` vanishes to second order at `x` with `0 < (g t)'''(x)` and `b` is a nondegenerate
critical point of `Q`, and that `f s` does not increase along `X s` on all of `M`. There is
`r > 0` such that, for every `s` close to `t` with `(g s)'(x) < 0`, there are `p < x < q` in
`(x - r, x + r)` with:

* the critical points of `g s` in `(x - r, x + r)` are `p` and `q`;
* there is a negative gradient trajectory `γ` of `g s` with values in `(p, q)`, from `p` to `q`,
  such that `σ ↦ Ψ⁻¹ (s, (γ σ, b))` is an integral curve of `X s`, and every integral curve of
  `X s` on `M` from `Ψ⁻¹ (s, (p, b))` to `Ψ⁻¹ (s, (q, b))` is one of its time translates.

This is `TauCeti.exists_pos_eventually_isMIntegralCurve_of_eqOn_separatedSum` for the slices of a
single chart of `ℝ × M`, such as Cerf's normal-form chart at a birth–death point. -/
theorem exists_pos_eventually_isMIntegralCurve_of_slice_eq_separatedSum [T2Space M]
    {f : ℝ → M → ℝ} {X : ℝ → (w : M) → TangentSpace I w}
    {Ψ : OpenPartialHomeomorph (ℝ × M) (ℝ × WithLp 2 (ℝ × F))} (hΨ : ∀ p ∈ Ψ.source, (Ψ p).1 = p.1)
    {b : F} (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hQ : Differentiable ℝ Q) (hb : IsNondegenerateCriticalPoint Q b)
    (hmem : (t, WithLp.toLp 2 (x, b)) ∈ Ψ.target)
    (hΨd : ∀ᶠ s in 𝓝 t, (Ψ.slice hΨ s).MDifferentiable I 𝓘(ℝ, WithLp 2 (ℝ × F)))
    (hfΨ : ∀ᶠ q in 𝓝 (t, WithLp.toLp 2 (x, b)),
      f q.1 (Ψ.symm q).2 = separatedSum (g q.1) Q q.2)
    (hXΨ : ∀ᶠ q in 𝓝 (t, WithLp.toLp 2 (x, b)),
      mvfderiv I (Ψ.slice hΨ q.1) (Ψ.symm q).2 (X q.1 (Ψ.symm q).2) =
        -∇ (separatedSum (g q.1) Q) q.2)
    (hf : ∀ᶠ s in 𝓝 t, MDifferentiable I 𝓘(ℝ) (f s) ∧ ∀ w, mvfderiv I (f s) w (X s w) ≤ 0) :
    ∃ r > 0, ∀ᶠ s in 𝓝 t, deriv (g s) x < 0 → ∃ p q : ℝ,
      p ∈ Ioo (x - r) x ∧ q ∈ Ioo x (x + r) ∧
      {a ∈ Ioo (x - r) (x + r) | deriv (g s) a = 0} = {p, q} ∧
      ∃ γ : ℝ → ℝ, IsIntegralCurve γ (fun _ a ↦ -∇ (g s) a) ∧ (∀ σ, γ σ ∈ Ioo p q) ∧
        Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) ∧
        IsMIntegralCurve (fun σ ↦ (Ψ.symm (s, WithLp.toLp 2 (γ σ, b))).2) (X s) ∧
        ∀ z : ℝ → M, IsMIntegralCurve z (X s) →
          Tendsto z atBot (𝓝 (Ψ.symm (s, WithLp.toLp 2 (p, b))).2) →
          Tendsto z atTop (𝓝 (Ψ.symm (s, WithLp.toLp 2 (q, b))).2) →
          ∃ τ, z = fun σ ↦ (Ψ.symm (s, WithLp.toLp 2 (γ (σ + τ), b))).2 := by
  -- A product neighbourhood `A × B` of `(t, (x, b))` in the target of `Ψ`, on which `f` and `X`
  -- read as the separated sum and its negative gradient.
  have hev := (Ψ.open_target.eventually_mem hmem).and (hfΨ.and hXΨ)
  rw [nhds_prod_eq] at hev
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hev
  have hψ : ∀ᶠ s in 𝓝 t, (Ψ.slice hΨ s).MDifferentiable I 𝓘(ℝ, WithLp 2 (ℝ × F)) ∧
      {y | B y} ⊆ (Ψ.slice hΨ s).target := by
    filter_upwards [hΨd, hA] with s hd hs
    exact ⟨hd, fun y hy ↦ (Ψ.mem_slice_target hΨ s).2 (hAB hs hy).1⟩
  have hfU : ∀ᶠ s in 𝓝 t, EqOn (f s ∘ (Ψ.slice hΨ s).symm) (separatedSum (g s) Q) {y | B y} := by
    filter_upwards [hA] with s hs y hy
    simpa using (hAB hs hy).2.1
  have hXU : ∀ᶠ s in 𝓝 t, ∀ y ∈ {y | B y}, mvfderiv I (Ψ.slice hΨ s) ((Ψ.slice hΨ s).symm y)
      (X s ((Ψ.slice hΨ s).symm y)) = -∇ (separatedSum (g s) Q) y := by
    filter_upwards [hA] with s hs y hy
    -- The field `X s` lives in the tangent space at the point, so rewrite the point at once.
    generalize hw : (Ψ.slice hΨ s).symm y = w
    rw [OpenPartialHomeomorph.slice_symm_apply] at hw
    subst hw
    exact (hAB hs hy).2.2
  simpa only [OpenPartialHomeomorph.slice_symm_apply] using
    exists_pos_eventually_isMIntegralCurve_of_eqOn_separatedSum hg h1 h2 h3 hQ hb hB hψ hfU hXU hf

end Chart

/-! ### In a normal-form chart -/

section NormalForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {t : ℝ} {Q : F → ℝ}

/-- **The trajectory created at a birth, in a normal-form chart.** Let `Ψ` be a chart of `ℝ × M`
into `ℝ × (ℝ × F)`, with the `L²` product metric on `ℝ × F`, which preserves the parameter and
whose slices are differentiable in both directions for `s` close to `t`. Suppose that near
`(t, 0)`, read in `Ψ`, the family `f s` is in Cerf's normal form

`(y, z) ↦ y³ / 3 - σ(s) y + c(s) + Q z`,

with `σ` of class `C³` at `t`, `σ(t) = 0`, and `Q` differentiable with a nondegenerate critical
point at `0`, and the field `X s` is the negative gradient of `(y, z) ↦ y³ / 3 - σ(s) y + Q z`.
Suppose also that `f s` does not increase along `X s` on all of `M`. Then for every `s` close to
`t` with `σ(s) > 0`, the two points `Ψ⁻¹ (s, (∓√σ(s), 0))` are joined by exactly one
unparametrized integral curve of `X s`, among all the integral curves of `X s` on `M`. -/
theorem eventually_exists_isMIntegralCurve_of_slice_eq_birthDeathPotential [T2Space M]
    {f : ℝ → M → ℝ} {X : ℝ → (w : M) → TangentSpace I w}
    {Ψ : OpenPartialHomeomorph (ℝ × M) (ℝ × WithLp 2 (ℝ × F))} (hΨ : ∀ p ∈ Ψ.source, (Ψ p).1 = p.1)
    {σ c : ℝ → ℝ} (hσ : ContDiffAt ℝ 3 σ t) (hσ0 : σ t = 0) (hQ : Differentiable ℝ Q)
    (hb : IsNondegenerateCriticalPoint Q 0) (hmem : (t, 0) ∈ Ψ.target)
    (hΨd : ∀ᶠ s in 𝓝 t, (Ψ.slice hΨ s).MDifferentiable I 𝓘(ℝ, WithLp 2 (ℝ × F)))
    (hfΨ : ∀ᶠ q in 𝓝 (t, 0),
      f q.1 (Ψ.symm q).2 = birthDeathPotential (σ q.1) q.2.fst + c q.1 + Q q.2.snd)
    (hXΨ : ∀ᶠ q in 𝓝 (t, 0),
      mvfderiv I (Ψ.slice hΨ q.1) (Ψ.symm q).2 (X q.1 (Ψ.symm q).2) =
        -∇ (separatedSum (birthDeathPotential (σ q.1)) Q) q.2)
    (hf : ∀ᶠ s in 𝓝 t, MDifferentiable I 𝓘(ℝ) (f s) ∧ ∀ w, mvfderiv I (f s) w (X s w) ≤ 0) :
    ∀ᶠ s in 𝓝 t, 0 < σ s → ∃ γ : ℝ → M, IsMIntegralCurve γ (X s) ∧
      Tendsto γ atBot (𝓝 (Ψ.symm (s, WithLp.toLp 2 (-√(σ s), 0))).2) ∧
      Tendsto γ atTop (𝓝 (Ψ.symm (s, WithLp.toLp 2 (√(σ s), 0))).2) ∧
      ∀ z : ℝ → M, IsMIntegralCurve z (X s) →
        Tendsto z atBot (𝓝 (Ψ.symm (s, WithLp.toLp 2 (-√(σ s), 0))).2) →
        Tendsto z atTop (𝓝 (Ψ.symm (s, WithLp.toLp 2 (√(σ s), 0))).2) →
        ∃ τ, z = fun r ↦ γ (r + τ) := by
  have h00 : WithLp.toLp 2 ((0 : ℝ), (0 : F)) = 0 := by simp
  have hd2 (a : ℝ) : deriv (fun y : ℝ ↦ y ^ 2 - a) = fun y ↦ 2 * y := by
    funext y
    simp
  -- Apply the birth in a chart to `f s - c s`, which is the separated sum in the chart and has the
  -- same derivatives as `f s`.
  have hfX : ∀ᶠ s in 𝓝 t, MDifferentiable I 𝓘(ℝ) (fun w ↦ f s w - c s) ∧
      ∀ w, mvfderiv I (fun w ↦ f s w - c s) w (X s w) ≤ 0 := by
    filter_upwards [hf] with s ⟨hd, hle⟩
    have hd' : MDifferentiable I 𝓘(ℝ) (f s - fun _ ↦ c s) := hd.sub mdifferentiable_const
    exact ⟨hd', fun w ↦ (mvfderiv_sub_const (I := I) (f s) (c s) w).symm ▸ hle w⟩
  obtain ⟨r, -, hev⟩ := exists_pos_eventually_isMIntegralCurve_of_slice_eq_separatedSum
    (f := fun s w ↦ f s w - c s) (g := fun s ↦ birthDeathPotential (σ s)) (x := 0) (b := 0) hΨ
    (contDiff_birthDeathPotential_uncurry.contDiffAt.comp (t, 0)
      ((hσ.comp (t, 0) contDiffAt_fst).prodMk contDiffAt_snd))
    (by simp [hσ0]) (by simp) (by simp [hd2]) hQ hb (by rwa [h00])
    hΨd (by rw [h00]; filter_upwards [hfΨ] with q hq; rw [hq, separatedSum_apply]; ring)
    (by rwa [h00]) hfX
  -- For `s` close to `t`, the two newborn points lie in the target of `Ψ`.
  have hσc : ContinuousAt σ t := hσ.continuousAt
  have hlim : ∀ᶠ s in 𝓝 t, (s, WithLp.toLp 2 (-√(σ s), (0 : F))) ∈ Ψ.target ∧
      (s, WithLp.toLp 2 (√(σ s), (0 : F))) ∈ Ψ.target := by
    have hc1 : ContinuousAt (fun s ↦ (s, WithLp.toLp 2 (-√(σ s), (0 : F)))) t := by fun_prop
    have hc2 : ContinuousAt (fun s ↦ (s, WithLp.toLp 2 (√(σ s), (0 : F)))) t := by fun_prop
    exact (hc1.eventually_mem (Ψ.open_target.mem_nhds (by simpa [hσ0, h00] using hmem))).and
      (hc2.eventually_mem (Ψ.open_target.mem_nhds (by simpa [hσ0, h00] using hmem)))
  filter_upwards [hev, hlim] with s hs ⟨hpt, hqt⟩ hσs
  obtain ⟨p, q, hp, hq, hset, γ, -, -, hbot, htop, hγ, huniq⟩ := hs (by simp [hσs])
  -- The newborn critical points of the cubic are `∓√σ(s)`.
  have hroot {a : ℝ} (ha : a ∈ ({p, q} : Set ℝ)) : a ^ 2 = σ s := by
    rw [← hset] at ha
    simpa [sub_eq_zero] using ha.2
  have hp' : p = -√(σ s) := by
    rw [← hroot (mem_insert p {q}), Real.sqrt_sq_eq_abs, abs_of_neg (by simpa using hp.2),
      neg_neg]
  have hq' : q = √(σ s) := by
    rw [← hroot (mem_insert_of_mem p rfl), Real.sqrt_sq_eq_abs, abs_of_pos (by simpa using hq.1)]
  subst hp' hq'
  have hcs {u : ℝ} (hu : (s, WithLp.toLp 2 (u, (0 : F))) ∈ Ψ.target) :
      ContinuousAt (fun a : ℝ ↦ (Ψ.symm (s, WithLp.toLp 2 (a, (0 : F)))).2) u :=
    continuous_snd.continuousAt.comp ((Ψ.continuousAt_symm hu).comp
      (f := fun a : ℝ ↦ (s, WithLp.toLp 2 (a, (0 : F)))) (by fun_prop))
  exact ⟨_, hγ, (hcs hpt).tendsto.comp hbot, (hcs hqt).tendsto.comp htop,
    fun z hz h1 h2 ↦ huniq z hz h1 h2⟩

end NormalForm

/-! ### At a birth–death point -/

section BirthDeath

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Cerf's normal form of a birth–death point on a manifold, in `L²` coordinates.** This is
`TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart` with the
coordinates `(y, z)` of the chart given the `L²` product metric, so that the slices of the chart
are charts of `M` into the `L²` product `ℝ × ℝ^{dim M - 1}`. Let `f t : M → ℝ` be a one-parameter
family of functions on a boundaryless finite-dimensional `C^{k + 1}` manifold `M`, jointly of class
`C^{2k + 15}` at `(t, x)`, with only birth–death degeneracies at `(t, x)`, and let `x` be a
degenerate critical point of `f t`, of Morse index `λ`.

Then there are a chart `Ψ` of `ℝ × M` around `(t, x)` preserving the parameter in both directions,
of class `C^{k + 1}` with `C^{k + 1}` inverse and sending `(t, x)` to `(t, 0)`, and functions
`σ`, `c` of class `C^{k + 1}` with `σ(t) = 0` and `σ'(t) ≠ 0`, in which, writing
`Ψ (s, w) = (s, (y, z))`,

`f s w = y³ / 3 - σ(s) y + c(s) - Σ_{i < λ} zᵢ² + Σ_{i ≥ λ} zᵢ²`. -/
theorem HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart_withLp
    [I.Boundaryless] [FiniteDimensional ℝ E] {k : ℕ} [IsManifold I (k + 1 : ℕ) M]
    {f : ℝ → M → ℝ} {t : ℝ} {x : M} (h : HasManifoldBirthDeathCriticalPointsOn I f {(t, x)})
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (2 * k + 15 : ℕ) (uncurry f) (t, x))
    (hc : x ∈ criticalPoints I (f t)) (hdeg : ¬ IsManifoldNondegenerateCriticalPoint I (f t) x) :
    ∃ (σ c : ℝ → ℝ) (Ψ : OpenPartialHomeomorph (ℝ × M)
        (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1))))),
      ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧ σ t = 0 ∧ deriv σ t ≠ 0 ∧
      (t, x) ∈ Ψ.source ∧ Ψ (t, x) = (t, 0) ∧ (∀ p ∈ Ψ.source, (Ψ p).1 = p.1) ∧
      (∀ q ∈ Ψ.target, (Ψ.symm q).1 = q.1) ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1))))
        (k + 1 : ℕ) Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1))))
        (𝓘(ℝ).prod I) (k + 1 : ℕ) Ψ.symm Ψ.target ∧
      ∀ p ∈ Ψ.source, f p.1 p.2 = birthDeathPotential (σ p.1) (Ψ p).2.fst + c p.1 +
        ∑ i, (if i.val < manifoldMorseIndex I (f t) x then -1 else 1) * (Ψ p).2.snd i ^ 2 := by
  set G := EuclideanSpace ℝ (Fin (finrank ℝ E - 1))
  obtain ⟨σ, c, Ψc, hσ, hc', hσ0, hσd, htx, hΨt, hΨ1, -, hΨc, hΨcinv, hΨf⟩ :=
    h.exists_birthDeathPotential_chart hf hc hdeg
  -- Give the coordinates `(y, z)` of Cerf's chart the `L²` metric.
  set L : (ℝ × ℝ × G) ≃L[ℝ] ℝ × WithLp 2 (ℝ × G) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ G).symm
  set Ψ := Ψc.transHomeomorph L.toHomeomorph
  have hΨapp (p : ℝ × M) : Ψ p = ((Ψc p).1, WithLp.toLp 2 (Ψc p).2) := by simp [Ψ, L]
  have hΨ : ∀ p ∈ Ψ.source, (Ψ p).1 = p.1 := fun p hp ↦ by
    rw [hΨapp]
    exact hΨ1 p hp
  refine ⟨σ, c, Ψ, hσ, hc', hσ0, hσd, by simpa [Ψ] using htx, by rw [hΨapp, hΨt]; simp, hΨ,
    fun q hq ↦ Ψ.fst_symm_of_fst_eq hΨ hq, L.contDiff.contMDiff.comp_contMDiffOn hΨc,
    hΨcinv.comp L.symm.contDiff.contMDiff.contMDiffOn fun q hq ↦ hq, fun p hp ↦ ?_⟩
  simp only [hΨapp, WithLp.toLp_fst, WithLp.toLp_snd]
  exact hΨf p (by simpa [Ψ] using hp)

/-- **The trajectory created at a birth–death point of a family on a manifold.** Let `f t : M → ℝ`
be a one-parameter family of functions on a boundaryless finite-dimensional Hausdorff `C^{k + 1}`
manifold `M`, with `k ≥ 2`, jointly of class `C^{2k + 15}` at `(t, x)`, with only birth–death
degeneracies at `(t, x)`, and let `x` be a degenerate critical point of `f t`, of Morse index `λ`.

Then Cerf's normal form holds in a `C^{k + 1}` chart `Ψ` of `ℝ × M` around `(t, x)` which
preserves the parameter, with `C^{k + 1}` inverse: writing `Ψ (s, w) = (s, (y, z))`, with the `L²`
metric on the coordinates `(y, z)`,

`f s w = y³ / 3 - σ(s) y + c(s) - Σ_{i < λ} zᵢ² + Σ_{i ≥ λ} zᵢ²`,

where `σ`, `c` are `C^{k + 1}`, `σ(t) = 0` and `σ'(t) ≠ 0`
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart_withLp`).
Moreover, let `X s` be vector fields on `M` along which `f s` does not increase, which read in the
slices of `Ψ` near `(t, x)` as the negative gradient of the normal form, as for a metric which is
Euclidean in the chart. Then for every `s` close to `t` with `σ(s) > 0`, on one side of `t`, the
points `Ψ⁻¹ (s, (∓√σ(s), 0))`, at which the normal form has its two critical points, are joined by
exactly one unparametrized integral curve of `X s`, among all the integral curves of `X s` on
`M`. -/
theorem HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart_and_isMIntegralCurve
    [I.Boundaryless] [FiniteDimensional ℝ E] {k : ℕ} [IsManifold I (k + 1 : ℕ) M] [T2Space M]
    {f : ℝ → M → ℝ} {t : ℝ} {x : M} (h : HasManifoldBirthDeathCriticalPointsOn I f {(t, x)})
    (hk : 2 ≤ k) (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (2 * k + 15 : ℕ) (uncurry f) (t, x))
    (hc : x ∈ criticalPoints I (f t)) (hdeg : ¬ IsManifoldNondegenerateCriticalPoint I (f t) x) :
    ∃ (σ c : ℝ → ℝ) (Ψ : OpenPartialHomeomorph (ℝ × M)
        (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))))
      (hΨ : ∀ p ∈ Ψ.source, (Ψ p).1 = p.1),
      ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧ σ t = 0 ∧ deriv σ t ≠ 0 ∧
      (t, x) ∈ Ψ.source ∧ Ψ (t, x) = (t, 0) ∧ (∀ q ∈ Ψ.target, (Ψ.symm q).1 = q.1) ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1))))
        (k + 1 : ℕ) Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E - 1))))
        (𝓘(ℝ).prod I) (k + 1 : ℕ) Ψ.symm Ψ.target ∧
      (∀ p ∈ Ψ.source, f p.1 p.2 = birthDeathPotential (σ p.1) (Ψ p).2.fst + c p.1 +
        ∑ i, (if i.val < manifoldMorseIndex I (f t) x then -1 else 1) * (Ψ p).2.snd i ^ 2) ∧
      ∀ X : ℝ → (w : M) → TangentSpace I w,
        (∀ᶠ q in 𝓝 (t, 0), mvfderiv I (Ψ.slice hΨ q.1) (Ψ.symm q).2 (X q.1 (Ψ.symm q).2) =
          -∇ (separatedSum (birthDeathPotential (σ q.1))
            fun z : EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) ↦
              ∑ i, (if i.val < manifoldMorseIndex I (f t) x then -1 else 1) * z i ^ 2) q.2) →
        (∀ᶠ s in 𝓝 t, MDifferentiable I 𝓘(ℝ) (f s) ∧ ∀ w, mvfderiv I (f s) w (X s w) ≤ 0) →
        ∀ᶠ s in 𝓝 t, 0 < σ s → ∃ γ : ℝ → M, IsMIntegralCurve γ (X s) ∧
          Tendsto γ atBot (𝓝 (Ψ.symm (s, WithLp.toLp 2 (-√(σ s), 0))).2) ∧
          Tendsto γ atTop (𝓝 (Ψ.symm (s, WithLp.toLp 2 (√(σ s), 0))).2) ∧
          ∀ z : ℝ → M, IsMIntegralCurve z (X s) →
            Tendsto z atBot (𝓝 (Ψ.symm (s, WithLp.toLp 2 (-√(σ s), 0))).2) →
            Tendsto z atTop (𝓝 (Ψ.symm (s, WithLp.toLp 2 (√(σ s), 0))).2) →
            ∃ τ, z = fun r ↦ γ (r + τ) := by
  have hQd : Differentiable ℝ fun z : EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) ↦
      ∑ i, (if i.val < manifoldMorseIndex I (f t) x then (-1 : ℝ) else 1) * z i ^ 2 := by
    have hproj (i : Fin (finrank ℝ E - 1)) :
        Differentiable ℝ fun z : EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) ↦ z i :=
      EuclideanSpace.coe_proj ℝ ▸ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
    fun_prop
  obtain ⟨σ, c, Ψ, hσ, hc', hσ0, hσd, htx, hΨt, hΨ, hΨ', hΨsm, hΨsminv, hΨf⟩ :=
    h.exists_birthDeathPotential_chart_withLp hf hc hdeg
  have hk1 : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  refine ⟨σ, c, Ψ, hΨ, hσ, hc', hσ0, hσd, htx, hΨt, hΨ', hΨsm, hΨsminv, hΨf, fun X hX hdec ↦ ?_⟩
  have hmem : (t, 0) ∈ Ψ.target := hΨt ▸ Ψ.map_source htx
  refine eventually_exists_isMIntegralCurve_of_slice_eq_birthDeathPotential (c := c) hΨ
    (hσ.contDiffAt.of_le (by exact_mod_cast Nat.succ_le_succ hk)) hσ0 hQd
    ((isNondegenerateCriticalPoint_sum_mul_sq_zero_iff _).2 fun i ↦ by split_ifs <;> norm_num)
    hmem (.of_forall (OpenPartialHomeomorph.MDifferentiable.slice hΨ
      ⟨hΨsm.mdifferentiableOn hk1, hΨsminv.mdifferentiableOn hk1⟩)) ?_ hX hdec
  filter_upwards [Ψ.open_target.eventually_mem hmem] with q hq
  have hnf := hΨf _ (Ψ.map_target hq)
  rwa [Ψ.right_inv hq, Ψ.fst_symm_of_fst_eq hΨ hq] at hnf

end BirthDeath

end TauCeti
