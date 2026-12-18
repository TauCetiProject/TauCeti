/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import TauCeti.Analysis.Calculus.Morse.Cerf.Trajectory
-- Private: used only inside proofs.
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Stable
import TauCeti.Analysis.Normed.Lp.ProdLp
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
is Euclidean in the charts. Cerf's normal form
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_birthDeathPotential_chart`) gives such
charts at a birth–death point, with `g s a = a³ / 3 - σ(s) a + c(s)` and `Q` a nondegenerate
quadratic form, once its target is given the `L²` product metric. Then for `s` on the birth side of
`t`, the two critical points `p < q` of `g s` near `x` give points `ψ_s⁻¹ (p, b)` and
`ψ_s⁻¹ (q, b)` of `M`, joined by exactly one unparametrized integral curve of `X s`
(`TauCeti.exists_pos_eventually_isMIntegralCurve_of_eqOn_separatedSum`). The uniqueness concerns
all the integral curves of `X s` on `M`, including those that might leave the chart.

This is the Euclidean statement `TauCeti.exists_pos_eventually_isIntegralCurve_of_eqOn_separatedSum`
transferred to manifolds, and the proof is the same energy argument. The energy `g s p - g s q` of
a trajectory between the newborn pair tends to `0` with `s - t`, while crossing a fixed annulus
around `(x, b)`, on which the gradient of the separated sum is bounded below, costs a fixed amount
of energy (`TauCeti.exists_pos_eventually_le_norm_gradient_separatedSum_and_sub_lt_mul`). On a
manifold the annulus is read in a chart `ψ`: a curve along which `f` does not increase, which reads
in `ψ` as a solution of `w' = V(w)` near `x₀`, with `f` decreasing at rate at least `c ‖V‖` on the
annulus `s < dist w x₀ < r`, stays in the chart within distance `r` of `x₀` from any time at which
it is within distance `s` at a value below its infimum plus `c * (r - s)`
(`TauCeti.mem_source_and_dist_le_of_lt_add_mul`). The closed ball of radius `r` must lie in the
target of the chart; its preimage is then compact, and so closed when `M` is Hausdorff, which keeps
a curve leaving the ball inside the chart until it reaches distance `r`.

## Main results

* `TauCeti.mem_source_and_dist_le_of_lt_add_mul`: the energy barrier for a curve on a manifold,
  read in a chart.
* `TauCeti.mem_source_and_dist_le_of_sub_lt_mul`: the energy barrier for a curve on a manifold
  joining two points, whose energy is small.
* `IsIntegralCurve.isMIntegralCurve_symm_comp`: an integral curve in the target of a chart is
  carried by the inverse chart to an integral curve on the manifold.
* `TauCeti.exists_pos_eventually_isMIntegralCurve_of_eqOn_separatedSum`: the newborn pair of a
  family that is a separated sum in charts near a birth point, and the unique integral curve of
  `X s` joining it.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (births and deaths in generic one-parameter families).
-/

public section

open Filter Function Set
open scoped Topology Gradient Manifold

namespace TauCeti

/-! ### The energy barrier on a manifold -/

section Barrier

variable {M : Type*} [TopologicalSpace M] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- **An energy barrier in a chart confines a curve on a manifold.** Let `z` be a continuous curve
in `M`, along which `f` does not increase and is bounded below by `m`. Let `ψ` be a chart of `M`
whose target contains the closed ball of radius `r` about `x₀`. Suppose that while `z` is in that
ball, read in `ψ`, the function `f` is `φ ∘ ψ`, with `φ` differentiable there, and that in the open
ball `z` solves `w' = V(w)`. If `φ` decreases at rate at least `c` times `‖V‖` on the annulus
`s < dist w x₀ < r`, and `z a` is within distance `s` of `x₀` at a value below `m + c * (r - s)`,
then at every later time `z` stays in the chart, within distance `r` of `x₀`: to cross the annulus
it would have to lose at least `c * (r - s)` of `f`, more than it has to spare above `m`. -/
theorem mem_source_and_dist_le_of_lt_add_mul [T2Space M] [ProperSpace W]
    {ψ : OpenPartialHomeomorph M W} {z : ℝ → M} {f : M → ℝ} {φ : W → ℝ} {V : W → W} {x₀ : W}
    {s r c m a : ℝ} (hz : Continuous z) (hr : Metric.closedBall x₀ r ⊆ ψ.target)
    (hψz : ∀ σ, z σ ∈ ψ.source → dist (ψ (z σ)) x₀ < r → HasDerivAt (ψ ∘ z) (V (ψ (z σ))) σ)
    (hfφ : ∀ σ, z σ ∈ ψ.source → dist (ψ (z σ)) x₀ ≤ r → f (z σ) = φ (ψ (z σ)))
    (hφ : ∀ w, dist w x₀ ≤ r → DifferentiableAt ℝ φ w) (hanti : Antitone (f ∘ z)) (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x₀ → dist w x₀ < r → c * ‖V w‖ ≤ -fderiv ℝ φ w (V w))
    (hm : ∀ σ, m ≤ f (z σ)) (haψ : z a ∈ ψ.source) (has : dist (ψ (z a)) x₀ ≤ s)
    (hfa : f (z a) < m + c * (r - s)) {σ : ℝ} (hσ : a ≤ σ) :
    z σ ∈ ψ.source ∧ dist (ψ (z σ)) x₀ ≤ r := by
  have hsr : s < r := by by_contra! h; nlinarith [hm a]
  -- `K` is the preimage of the closed ball of radius `r`, a compact subset of the source, and `S`
  -- the preimage of the open ball, an open subset of `K`.
  set K := ψ.symm '' Metric.closedBall x₀ r
  set S := ψ.source ∩ ψ ⁻¹' Metric.ball x₀ r
  have hKc : IsClosed K :=
    ((isCompact_closedBall x₀ r).image_of_continuousOn (ψ.continuousOn_symm.mono hr)).isClosed
  have hK {w : M} (hw : w ∈ K) : w ∈ ψ.source ∧ dist (ψ w) x₀ ≤ r := by
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨ψ.map_target (hr hy), by rwa [ψ.right_inv (hr hy), ← Metric.mem_closedBall]⟩
  have hSK : S ⊆ K := fun w hw ↦ ⟨ψ w, Metric.ball_subset_closedBall hw.2, ψ.left_inv hw.1⟩
  have hSo : IsOpen S := ψ.isOpen_inter_preimage Metric.isOpen_ball
  suffices hKσ : z σ ∈ K from hK hKσ
  by_contra hσK
  -- `b` is the first time after `a` at which `z` leaves `S`.
  set A : Set ℝ := {τ ∈ Icc a σ | z τ ∉ S}
  have hAbdd : BddBelow A := ⟨a, fun τ hτ ↦ hτ.1.1⟩
  have hbA : sInf A ∈ A :=
    (isClosed_Icc.inter (hSo.isClosed_compl.preimage hz)).csInf_mem
      ⟨σ, ⟨hσ, le_rfl⟩, fun h ↦ hσK (hSK h)⟩ hAbdd
  set b := sInf A
  have hbefore : ∀ τ, a ≤ τ → τ < b → z τ ∈ S := fun τ h0 hτ ↦ by
    by_contra hh
    exact (not_le.2 hτ) (csInf_le hAbdd ⟨⟨h0, hτ.le.trans hbA.1.2⟩, hh⟩)
  have haS : z a ∈ S := ⟨haψ, Metric.mem_ball.2 (has.trans_lt hsr)⟩
  have hab : a < b := hbA.1.1.lt_of_ne fun h ↦ hbA.2 (h ▸ haS)
  -- Up to the time `b`, the curve lies in the closed set `K`.
  have hKab : ∀ τ ∈ Icc a b, z τ ∈ K := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with hτb | rfl
    · exact hSK (hbefore τ hτ.1 hτb)
    · refine hKc.mem_of_tendsto
        (hz.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with τ hτ
      exact hSK (hbefore τ hτ.1.le hτ.2)
  have hsrc (τ : ℝ) (hτ : τ ∈ Icc a b) := hK (hKab τ hτ)
  have hfφ' (τ : ℝ) (hτ : τ ∈ Icc a b) := hfφ τ (hsrc τ hτ).1 (hsrc τ hτ).2
  -- Read in the chart, the curve crosses the annulus between `a` and `b`, losing `c * (r - s)`
  -- of `f`.
  have hcont : ContinuousOn (ψ ∘ z) (Icc a b) :=
    ψ.continuousOn.comp hz.continuousOn fun τ hτ ↦ (hsrc τ hτ).1
  have hcross := mul_sub_le_sub_of_dist_le_of_le_dist (V := V) (f := φ) (x := x₀) hab.le hcont
    (ContinuousOn.comp (t := Metric.closedBall x₀ r)
      (fun w hw ↦ (hφ w (Metric.mem_closedBall.1 hw)).continuousAt.continuousWithinAt)
      hcont fun τ hτ ↦ Metric.mem_closedBall.2 (hsrc τ hτ).2)
    (fun τ hτ τ' hτ' h ↦ by
      simpa only [comp_apply, ← hfφ' τ hτ, ← hfφ' τ' hτ'] using hanti h)
    (fun τ hτ ↦ hψz τ (hbefore τ hτ.1.le hτ.2).1 (Metric.mem_ball.1 (hbefore τ hτ.1.le hτ.2).2))
    (fun τ hτ ↦ hφ _ (hsrc τ (Ioo_subset_Icc_self hτ)).2) hc hbar has
    (fun τ hτ ↦ Metric.mem_ball.1 (hbefore τ hτ.1 hτ.2).2)
    (not_lt.1 fun h ↦ hbA.2 ⟨(hsrc b ⟨hab.le, le_rfl⟩).1, h⟩)
  simp only [comp_apply, ← hfφ' a ⟨le_rfl, hab.le⟩, ← hfφ' b ⟨hab.le, le_rfl⟩] at hcross
  linarith [hm b]

/-- **An energy barrier in a chart confines a connecting curve on a manifold.** Let `z` be a
continuous curve in `M` from `P` to `P'`, along which `f` does not increase, with `f` continuous at
`P` and `P'`. Let `ψ` be a chart of `M` whose target contains the closed ball of radius `r` about
`x₀`. Suppose that while `z` is in that ball, read in `ψ`, the function `f` is `φ ∘ ψ`, with `φ`
differentiable there, and that in the open ball `z` solves `w' = V(w)`. If `φ` decreases at rate
at least `c` times `‖V‖` on the annulus `s < dist w x₀ < r`, if `P` lies in the chart within
distance `s` of `x₀`, and if the energy `f P - f P'` is less than `c * (r - s)`, then `z` stays in
the chart, within distance `r` of `x₀`, at all times. -/
theorem mem_source_and_dist_le_of_sub_lt_mul [T2Space M] [ProperSpace W]
    {ψ : OpenPartialHomeomorph M W} {z : ℝ → M} {f : M → ℝ} {φ : W → ℝ} {V : W → W} {x₀ : W}
    {P P' : M} {s r c : ℝ} (hz : Continuous z) (hr : Metric.closedBall x₀ r ⊆ ψ.target)
    (hψz : ∀ σ, z σ ∈ ψ.source → dist (ψ (z σ)) x₀ < r → HasDerivAt (ψ ∘ z) (V (ψ (z σ))) σ)
    (hfφ : ∀ σ, z σ ∈ ψ.source → dist (ψ (z σ)) x₀ ≤ r → f (z σ) = φ (ψ (z σ)))
    (hφ : ∀ w, dist w x₀ ≤ r → DifferentiableAt ℝ φ w) (hanti : Antitone (f ∘ z)) (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x₀ → dist w x₀ < r → c * ‖V w‖ ≤ -fderiv ℝ φ w (V w))
    (hfP : ContinuousAt f P) (hfP' : ContinuousAt f P') (hzP : Tendsto z atBot (𝓝 P))
    (hzP' : Tendsto z atTop (𝓝 P')) (hP : P ∈ ψ.source) (hPs : dist (ψ P) x₀ < s)
    (henergy : f P - f P' < c * (r - s)) (σ : ℝ) :
    z σ ∈ ψ.source ∧ dist (ψ (z σ)) x₀ ≤ r := by
  -- A time `a ≤ σ` at which `z` is in the chart within distance `s` of `x₀`, close to `P`.
  obtain ⟨a, ⟨has, haψ⟩, haσ⟩ := ((((((ψ.continuousAt hP).tendsto.comp hzP).dist
    tendsto_const_nhds).eventually (gt_mem_nhds hPs)).and
    (hzP.eventually (ψ.open_source.mem_nhds hP))).and (eventually_le_atBot σ)).exists
  have hfa : f (z a) ≤ f P := hanti.ge_of_tendsto (hfP.tendsto.comp hzP) a
  exact mem_source_and_dist_le_of_lt_add_mul hz hr hψz hfφ hφ hanti hc hbar
    (fun τ ↦ hanti.le_of_tendsto (hfP'.tendsto.comp hzP') τ) haψ has.le (by linarith) haσ

end Barrier

/-! ### Integral curves read in a chart -/

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **An integral curve in the target of a chart is an integral curve on the manifold.** Let `ψ`
be a chart of `M`, differentiable in both directions, whose derivative sends a vector field `X` on
`M` to the field `V` on its target along a curve `c` in the target. If `c` solves `c' = V(c)`, then
`ψ⁻¹ ∘ c` is an integral curve of `X`. -/
theorem _root_.IsIntegralCurve.isMIntegralCurve_symm_comp {ψ : OpenPartialHomeomorph M W}
    (hψ : ψ.MDifferentiable I 𝓘(ℝ, W)) {X : (w : M) → TangentSpace I w} {V : W → W}
    {c : ℝ → W} (hc : IsIntegralCurve c fun _ w ↦ V w) (hct : ∀ σ, c σ ∈ ψ.target)
    (hX : ∀ σ, mvfderiv I ψ (ψ.symm (c σ)) (X (ψ.symm (c σ))) = V (c σ)) :
    IsMIntegralCurve (ψ.symm ∘ c) X := by
  refine IsMIntegralCurve.of_comp_of_injective_mfderiv (I' := 𝓘(ℝ, W)) (f := ψ)
    (W := fun w ↦ V w) (fun σ ↦ ?_) (fun σ ↦ ?_) (fun σ ↦ ?_) ?_
  · exact (hψ.mdifferentiableAt_symm (hct σ)).comp σ (hc σ).differentiableAt.mdifferentiableAt
  · -- The derivative of the inverse chart is a left inverse of the derivative of the chart.
    exact Function.LeftInverse.injective fun v ↦
      congrArg (fun L ↦ L v) (hψ.symm_comp_deriv (ψ.map_target (hct σ)))
  · rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, comp_apply, hX,
      NormedSpace.fromTangentSpace_symm_apply, ψ.right_inv (hct σ)]
  · have hψc : ψ ∘ ψ.symm ∘ c = c := funext fun σ ↦ ψ.right_inv (hct σ)
    rw [hψc]
    exact isMIntegralCurve_iff_isIntegralCurve.2 hc

end Chart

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
  obtain ⟨hgd, hgrad, p, q, hp, hq, hset, -, -, henergy, γ, hγ, hmem, hbot, htop, huniq⟩ :=
    hev hneg
  simp only [EqOn, comp_apply] at hfUs
  set e := ψ s
  set G := separatedSum (g s) Q with hG
  set c₀ := WithLp.toLp 2 (x, b) with hc₀
  have hεI {a : ℝ} (ha : a ∈ Ioo (x - ε) (x + ε)) : dist (WithLp.toLp 2 (a, b)) c₀ < ε := by
    rw [(WithLp.isometry_toLp_prodMk_right 2 b).dist_eq a x, Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, ha.2]
  have hpI : p ∈ Ioo (x - ε) (x + ε) := ⟨hp.1, by linarith [hp.2]⟩
  have hqI : q ∈ Ioo (x - ε) (x + ε) := ⟨by linarith [hq.1], hq.2⟩
  have hγI (σ : ℝ) : γ σ ∈ Ioo (x - ε) (x + ε) := ⟨hp.1.trans (hmem σ).1, (hmem σ).2.trans hq.2⟩
  have hεU {y} (hy : dist y c₀ < ε) : y ∈ U := hRU (Metric.mem_ball.2 (by linarith))
  have hγd (σ : ℝ) : DifferentiableAt ℝ (g s) (γ σ) := hgd _ (by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [(hγI σ).1, (hγI σ).2])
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
        (fun σ ↦ hUt (hεU (hεI (hγI σ)))) fun σ ↦ hXUs _ (hεU (hεI (hγI σ)))
  · -- Every integral curve of `X s` between the newborn pair stays in the chart, near `(x, b)`.
    have hpt : WithLp.toLp 2 (p, b) ∈ e.target := hUt (hεU (hεI hpI))
    have hqt : WithLp.toLp 2 (q, b) ∈ e.target := hUt (hεU (hεI hqI))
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
      (hfd _).continuousAt hzp hzq (e.map_target hpt) (by rw [e.right_inv hpt]; linarith [hεI hpI])
      (by simpa [hfUs (hεU (hεI hpI)), hfUs (hεU (hεI hqI)), hG, separatedSum_apply] using henergy)
    obtain ⟨τ, hτ⟩ := IsIntegralCurve.exists_eq_toLp_comp_add_of_separatedSum hQ hγd huniq
      (fun σ ↦ hread hz (hconf σ).1 ((hconf σ).2.trans_lt hrR)) (hlim hpt hzp) (hlim hqt hzq)
    exact ⟨τ, funext fun σ ↦ by rw [← congrFun hτ σ, comp_apply, e.left_inv (hconf σ).1]⟩

end Birth

end TauCeti
