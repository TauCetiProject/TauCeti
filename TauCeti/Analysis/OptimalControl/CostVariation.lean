/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.OptimalControl.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.CompactControl
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# The first-order change of the cost under a needle-shaped perturbation

Let `(α, y)` be an admissible pair from `(t, x)` and let `(β, z)` be an admissible pair from the
same initial data whose control equals a fixed value `u` on a short interval `(s - ε, s]` and `α`
elsewhere, as for a needle variation of `α`. This file computes the change of the cost to first
order in `ε`. Suppose that `z = y` up to `s - ε`, that `z` stays near `y s` on `(s - ε, s]`, and
that `z τ = y τ + ε ξ τ + o(ε)` uniformly for `τ ∈ [s, T]`. Then `cost(β, z) - cost(α, y)` is

`ε (Dg(y T) ξ(T) + ∫ r in s..T, ∂ₓL(y r, α r) ξ(r) + L(y s, u) - L(y s, α s)) + o(ε)`,

provided `s` is a Lebesgue point of the running cost `r ↦ L(y r, α r)` from the left, which holds at
almost every `s`. This is the expansion of the cost that, combined with the first-order expansion
of the trajectory of a needle variation and the adjoint equation, gives Pontryagin's maximum
principle.

The change splits into two parts. On the needle `(s - ε, s]` the running cost changes by
`ε (L(y s, u) - L(y s, α s)) + o(ε)`, by the Lebesgue point condition and the continuity of
`L(·, u)`. After `s` both pairs follow the control `α`, and the cost from `s` is differentiable in
the trajectory, with respect to uniform convergence on `[s, T]`, with derivative
`w ↦ ∫ r in s..T, ∂ₓL(y r, α r) (w r) + Dg(y T) (w T)`.

The running cost is assumed differentiable in the state, with derivative `∂ₓL` continuous on
`ℝⁿ × U` for a compact `U`, and the terminal cost differentiable at `y T`. No Lipschitz bound or
growth condition on the dynamics is used.

## Main results

* `TauCeti.ControlProblem.IsAdmissiblePair.ae_hasDerivAt_integral_L`: almost every time is a
  Lebesgue point of the running cost.
* `TauCeti.ControlProblem.IsAdmissiblePair.exists_pos_abs_cost_sub_cost_sub_le`: the cost from `τ`
  is differentiable in the trajectory with respect to uniform convergence on `[τ, T]`.
* `TauCeti.ControlProblem.IsAdmissiblePair.exists_pos_abs_integral_sub_integral_sub_mul_le`: the
  change of the running cost on the needle.
* `TauCeti.ControlProblem.IsAdmissiblePair.exists_pos_abs_cost_sub_cost_sub_mul_le`: the
  first-order change of the cost under a needle-shaped perturbation.

## References

* L. C. Evans, *An Introduction to Mathematical Optimal Control Theory*, lecture notes, Appendix,
  §§A.3–A.4 (where the running cost is absorbed into an extra state variable).
* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §4.2.
-/

public section

open MeasureTheory Set Function Metric Filter

namespace TauCeti.ControlProblem

variable {n m : ℕ} {P : ControlProblem n m} {t s τ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
  {DL : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {Dg : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

namespace IsAdmissiblePair

/-- Almost every time `s ∈ (t, T)` is a Lebesgue point of the running cost along an admissible
pair: the running cost accumulated since `t` has the derivative `L(y s, α s)` at `s`. -/
theorem ae_hasDerivAt_integral_L (h : P.IsAdmissiblePair t x α y) :
    ∀ᵐ s, s ∈ Ioo t P.T →
      HasDerivAt (fun r ↦ ∫ q in t..r, P.L (y q) (α q)) (P.L (y s) (α s)) s := by
  rcases le_or_gt t P.T with ht | ht
  · filter_upwards [(h.intervalIntegrable_L ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩).ae_hasDerivAt_integral]
      with s hs hsI
    rw [uIcc_of_le ht] at hs
    exact hs (Ioo_subset_Icc_self hsI) t (by simp [ht])
  · exact ae_of_all _ fun s hs ↦ absurd (hs.1.trans hs.2) ht.not_gt

/-- Along an admissible pair, `r ↦ ∂ₓL(y r, α r) (w r)` is integrable on every interval `[a, b]`
on which `y` and `w` are continuous, when `∂ₓL` is continuous on `ℝⁿ × U` with `U` compact. -/
private theorem integrableOn_apply (hU : IsCompact P.U)
    (hDL : ContinuousOn (uncurry DL) (univ ×ˢ P.U)) (hα : Measurable α) (hαU : ∀ r, α r ∈ P.U)
    {a b : ℝ} (hy : ContinuousOn y (Icc a b)) {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hw : ContinuousOn w (Icc a b)) :
    IntegrableOn (fun r ↦ DL (y r) (α r) (w r)) (Icc a b) := by
  have hG : ContinuousOn (uncurry fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (u : EuclideanSpace ℝ (Fin m)) ↦ DL p.1 u p.2) (univ ×ˢ P.U) :=
    (hDL.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
      fun _ hq ↦ ⟨mem_univ _, (mem_prod.1 hq).2⟩).clm_apply continuous_fst.snd.continuousOn
  exact integrableOn_Icc_apply_apply hU hG hα hαU (hy.prodMk hw)

/-- **The cost is differentiable in the trajectory.** Let `U` be compact, let `L(·, u)` have the
derivative `∂ₓL(x, u)` at every `x` for `u ∈ U`, with `∂ₓL` continuous on `ℝⁿ × U`, and let `g` have
the derivative `Dg` at `y T`. Let `(α, y)` be admissible from `(τ, x)` with `τ ≤ T`. Then for every
`η > 0` there is `δ > 0` such that, for every curve `z` continuous on `[τ, T]` along which the
running cost `L(z r, α r)` is integrable and every `d < δ` with `‖z r - y r‖ ≤ d` on `[τ, T]`,

`|cost(α, z) - cost(α, y) - (∫ r in τ..T, ∂ₓL(y r, α r) (z r - y r) + Dg (z T - y T))| ≤ η d`,

where both costs are taken from `τ`. -/
theorem exists_pos_abs_cost_sub_cost_sub_le (hU : IsCompact P.U)
    (hLD : ∀ u ∈ P.U, ∀ x, HasFDerivAt (fun x ↦ P.L x u) (DL x u) x)
    (hDL : ContinuousOn (uncurry DL) (univ ×ˢ P.U)) (hg : HasFDerivAt P.g Dg (y P.T))
    (h : P.IsAdmissiblePair τ x α y) (hτ : τ ≤ P.T) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ z : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn z (Icc τ P.T) →
      IntegrableOn (fun r ↦ P.L (z r) (α r)) (Icc τ P.T) → ∀ d < δ,
      (∀ r ∈ Icc τ P.T, ‖z r - y r‖ ≤ d) →
      |P.cost τ α z - P.cost τ α y -
        ((∫ r in τ..P.T, DL (y r) (α r) (z r - y r)) + Dg (z P.T - y P.T))| ≤ η * d := by
  set c := η / (P.T - τ + 1)
  have hc : 0 < c := div_pos hη (by linarith)
  -- The running cost has a first-order remainder at most `c` times the increment, uniformly
  -- for base points on the trajectory and control values in `U`: the derivatives `∂ₓL(·, u)`,
  -- `u ∈ U`, are uniformly equicontinuous on the compact set `cthickening 1 (y '' [τ, T])`.
  set K := cthickening 1 (y '' Icc τ P.T)
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn h.continuousOn).cthickening
  have hequi : UniformEquicontinuousOn (fun u : P.U ↦ (DL · u)) K := by
    refine Metric.uniformEquicontinuousOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨ρ, hρ, hρDL⟩ := Metric.uniformContinuousOn_iff.1
      ((hK.prod hU).uniformContinuousOn_of_continuous
        (hDL.mono (prod_mono (subset_univ _) subset_rfl))) ε hε
    exact ⟨ρ, hρ, fun x hx x' hx' hxx' u ↦ hρDL (x, u) ⟨hx, u.property⟩ (x', u) ⟨hx', u.property⟩
      (by simpa [Prod.dist_eq] using hxx')⟩
  obtain ⟨ρ, hρ, hLρ⟩ := UniformEquicontinuousOn.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt
    (G := fun (u : P.U) x ↦ P.L x u) hequi (fun u x _ ↦ hLD u u.property x) hc
  -- The terminal cost has a first-order remainder at most `c` times the increment near `y T`.
  obtain ⟨ρg, hρg, hgρ⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hc)
  refine ⟨min (min ρ 1) ρg, by positivity, fun z hz hzL d hd hzy ↦ ?_⟩
  simp only [lt_min_iff] at hd
  obtain ⟨⟨hdρ, hd1⟩, hdg⟩ := hd
  have hrem : ∀ r ∈ Icc τ P.T, ‖P.L (z r) (α r) - P.L (y r) (α r) -
      DL (y r) (α r) (z r - y r)‖ ≤ c * d := fun r hr ↦ by
    have hball : ball (y r) (min ρ 1) ⊆ K := fun w hw ↦
      mem_cthickening_of_dist_le w (y r) 1 _ (mem_image_of_mem y hr)
        ((mem_ball.1 hw).le.trans (min_le_right _ _))
    have hzr : z r ∈ ball (y r) (min ρ 1) := by
      rw [mem_ball, dist_eq_norm]; exact (hzy r hr).trans_lt (lt_min hdρ hd1)
    exact (hLρ ⟨α r, h.mem r⟩ (y r) (min ρ 1) (min_le_left _ _) hball (z r) hzr (y r)
      (mem_ball_self (by positivity))).trans (mul_le_mul_of_nonneg_left (hzy r hr) hc.le)
  have hT : P.T ∈ Icc τ P.T := ⟨hτ, le_rfl⟩
  have hgT : |P.g (z P.T) - P.g (y P.T) - Dg (z P.T - y P.T)| ≤ c * d :=
    (hgρ (by rw [dist_eq_norm]; exact (hzy _ hT).trans_lt hdg)).trans
      (mul_le_mul_of_nonneg_left (hzy _ hT) hc.le)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := P.T) fun r hr ↦
    hrem r (by rw [uIoc_of_le hτ] at hr; exact Ioc_subset_Icc_self hr)
  have hiz := (hzL.mono_set (uIcc_subset_Icc ⟨le_rfl, hτ⟩ hT)).intervalIntegrable (μ := volume)
  have hiD := ((integrableOn_apply hU hDL h.measurable h.mem h.continuousOn
    (w := fun r ↦ z r - y r) (hz.sub h.continuousOn)).mono_set
      (uIcc_subset_Icc ⟨le_rfl, hτ⟩ hT)).intervalIntegrable (μ := volume)
  rw [intervalIntegral.integral_sub (hiz.sub (h.intervalIntegrable_L ⟨le_rfl, hτ⟩ hT)) hiD,
    intervalIntegral.integral_sub hiz (h.intervalIntegrable_L ⟨le_rfl, hτ⟩ hT),
    abs_of_nonneg (sub_nonneg.2 hτ)] at hI
  rw [cost_def, cost_def]
  calc _ = |((∫ r in τ..P.T, P.L (z r) (α r)) - (∫ r in τ..P.T, P.L (y r) (α r)) -
          ∫ r in τ..P.T, DL (y r) (α r) (z r - y r)) +
        (P.g (z P.T) - P.g (y P.T) - Dg (z P.T - y P.T))| := by ring_nf
    _ ≤ c * d * (P.T - τ) + c * d := (abs_add_le _ _).trans (add_le_add hI hgT)
    _ = η * d := by
        simp only [c]; field_simp

/-- **The running cost on the needle.** Let `(α, y)` be admissible from `(t, x)`, let
`t < s ≤ T` be a Lebesgue point of the running cost from the left, and let `L(·, u)` be continuous
at `y s`. Then for every `η > 0` there is `δ > 0` such that, for every `ε ∈ (0, δ)` and every curve
`z` within `δ` of `y s` on `(s - ε, s]` along which `L(z r, u)` is integrable, the difference
`∫ r in s - ε..s, L(z r, u) - ∫ r in s - ε..s, L(y r, α r)` is within `η ε` of
`ε (L(y s, u) - L(y s, α s))`. -/
theorem exists_pos_abs_integral_sub_integral_sub_mul_le (h : P.IsAdmissiblePair t x α y)
    (hts : t < s) (hsT : s ≤ P.T)
    (hLs : HasDerivWithinAt (fun r ↦ ∫ q in t..r, P.L (y q) (α q)) (P.L (y s) (α s)) (Iic s) s)
    {u : EuclideanSpace ℝ (Fin m)} (hu : ContinuousAt (fun x ↦ P.L x u) (y s)) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ z : ℝ → EuclideanSpace ℝ (Fin n),
      IntervalIntegrable (fun r ↦ P.L (z r) u) volume (s - ε) s →
      (∀ r ∈ Ioc (s - ε) s, ‖z r - y s‖ < δ) →
      |(∫ r in (s - ε)..s, P.L (z r) u) - (∫ r in (s - ε)..s, P.L (y r) (α r)) -
        ε * (P.L (y s) u - P.L (y s) (α s))| ≤ η * ε := by
  obtain ⟨δ₀, hδ₀, hd⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivWithinAt_iff_isLittleO.1 hLs).def (half_pos hη))
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.1 hu (η / 2) (half_pos hη)
  refine ⟨min (min δ₀ (s - t)) δ₁, by simp [hδ₀, hts, hδ₁], fun ε hε z hz hzy ↦ ?_⟩
  obtain ⟨hε0, hεδ⟩ := hε
  simp only [lt_min_iff] at hεδ
  obtain ⟨⟨hεδ₀, hεs⟩, -⟩ := hεδ
  -- The running cost of `y` on the needle, from its Lebesgue point at `s`.
  have hY : |(∫ q in t..s - ε, P.L (y q) (α q)) - (∫ q in t..s, P.L (y q) (α q)) -
      (s - ε - s) • P.L (y s) (α s)| ≤ η / 2 * ‖s - ε - s‖ :=
    hd ⟨by simpa [Real.dist_eq, abs_of_pos hε0] using hεδ₀, by simp [hε0.le]⟩
  rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg hε0.le, smul_eq_mul] at hY
  have hsplit := intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable_L ⟨le_rfl, hts.le.trans hsT⟩ ⟨hts.le, hsT⟩)
    (h.intervalIntegrable_L (b := s - ε) ⟨le_rfl, hts.le.trans hsT⟩ ⟨by linarith, by linarith⟩)
  -- The running cost of `z` on the needle, from the continuity of `L(·, u)` at `y s`.
  have hZ := intervalIntegral.norm_integral_le_of_norm_le_const (a := s - ε) (b := s)
    (f := fun r ↦ P.L (z r) u - P.L (y s) u) (C := η / 2) fun r hr ↦ by
      rw [uIoc_of_le (by linarith)] at hr
      exact (hc (by rw [dist_eq_norm]; exact (hzy r hr).trans_le (min_le_right _ _))).le
  rw [intervalIntegral.integral_sub hz intervalIntegrable_const, intervalIntegral.integral_const,
    sub_sub_cancel, abs_of_nonneg hε0.le, smul_eq_mul, Real.norm_eq_abs] at hZ
  rw [abs_le] at hY hZ ⊢
  constructor <;> linarith [hY.1, hY.2, hZ.1, hZ.2]

/-- The cost of a needle-shaped perturbation `(β, z)` of `(α, y)`, whose control is `u` on
`(s - ε, s]` and `α` elsewhere and whose trajectory is `y` up to `s - ε`, differs from the cost
of `(α, y)` by the change of the running cost on the needle plus the change of the cost from `s`
along the control `α`. -/
private theorem cost_sub_cost_eq {β : ℝ → EuclideanSpace ℝ (Fin m)}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (h : P.IsAdmissiblePair t x α y) (hz : P.IsAdmissiblePair t x β z) (hts : t ≤ s - ε)
    (hε : 0 ≤ ε) (hsT : s ≤ P.T) (hβu : ∀ r ∈ Ioc (s - ε) s, β r = u)
    (hβα : ∀ r ∉ Ioc (s - ε) s, β r = α r) (hzy : EqOn z y (Icc t (s - ε))) :
    P.cost t β z - P.cost t α y =
      ((∫ r in (s - ε)..s, P.L (z r) u) - ∫ r in (s - ε)..s, P.L (y r) (α r)) +
        (P.cost s α z - P.cost s α y) := by
  have hsε : s - ε ≤ P.T := by linarith
  have e₁ : ∫ r in t..(s - ε), P.L (z r) (β r) = ∫ r in t..(s - ε), P.L (y r) (α r) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hts] at hr
      simp only [hzy hr, hβα r fun h' ↦ hr.2.not_gt h'.1]
  have e₂ : ∫ r in (s - ε)..s, P.L (z r) (β r) = ∫ r in (s - ε)..s, P.L (z r) u :=
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun r hr ↦ by
      simp only [hβu r (Ioo_subset_Ioc_self hr)]
  have e₃ : P.cost s β z = P.cost s α z := by
    rw [cost_def, cost_def]
    congr 1
    exact intervalIntegral.integral_congr_Ioo_of_le hsT fun r hr ↦ by
      simp only [hβα r fun h' ↦ hr.1.not_ge h'.2]
  rw [hz.cost_eq_integral_add_cost hts hsε, (hz.restrict hts).cost_eq_integral_add_cost
    (by linarith) hsT, h.cost_eq_integral_add_cost hts hsε,
    (h.restrict hts).cost_eq_integral_add_cost (by linarith) hsT, e₁, e₂, e₃]
  ring

/-- Along a needle-shaped perturbation `(β, z)`, whose control is `u` on `(s - ε, s]` and `α`
elsewhere, the running cost `L(z r, u)` is integrable on the needle, and `L(z r, α r)` is
integrable on `[s, T]`. -/
private theorem integrable_L_of_needle {β : ℝ → EuclideanSpace ℝ (Fin m)}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hz : P.IsAdmissiblePair t x β z) (hts : t ≤ s - ε) (hε : 0 ≤ ε) (hsT : s ≤ P.T)
    (hβu : ∀ r ∈ Ioc (s - ε) s, β r = u) (hβα : ∀ r ∉ Ioc (s - ε) s, β r = α r) :
    IntervalIntegrable (fun r ↦ P.L (z r) u) volume (s - ε) s ∧
      IntegrableOn (fun r ↦ P.L (z r) (α r)) (Icc s P.T) := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
      (hz.intervalIntegrable_L ⟨hts, by linarith⟩ ⟨by linarith, hsT⟩))).congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioc
    simp only [hβu r hr]
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    refine (hz.integrableOn_L.mono_set (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_left (by linarith)))).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
    simp only [hβα r fun h' ↦ hr.1.not_ge h'.2]

/-- The linear part of the change of the cost: if `‖∂ₓL(y r, α r)‖ ≤ C` on `[s, T]` and
`z τ - y τ - ε ξ τ` has norm at most `b` there, then the derivative of the cost from `s`, applied
to `z - y`, is within `(C (T - s) + ‖Dg‖) b` of `ε` times its value at `ξ`. -/
private theorem abs_integral_add_sub_mul_le (hU : IsCompact P.U)
    (hDL : ContinuousOn (uncurry DL) (univ ×ˢ P.U)) (h : P.IsAdmissiblePair s x α y)
    (hsT : s ≤ P.T) {C : ℝ} (hC : ∀ r ∈ Icc s P.T, ‖DL (y r) (α r)‖ ≤ C)
    {z ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hz : ContinuousOn z (Icc s P.T))
    (hξ : ContinuousOn ξ (Icc s P.T)) {ε b : ℝ}
    (hzξ : ∀ τ ∈ Icc s P.T, ‖z τ - y τ - ε • ξ τ‖ ≤ b) :
    |(∫ r in s..P.T, DL (y r) (α r) (z r - y r)) + Dg (z P.T - y P.T) -
      ε * (Dg (ξ P.T) + ∫ r in s..P.T, DL (y r) (α r) (ξ r))| ≤ (C * (P.T - s) + ‖Dg‖) * b := by
  have hT : P.T ∈ Icc s P.T := ⟨hsT, le_rfl⟩
  have hi {w : ℝ → EuclideanSpace ℝ (Fin n)} (hw : ContinuousOn w (Icc s P.T)) :=
    ((integrableOn_apply hU hDL h.measurable h.mem h.continuousOn hw).mono_set
      (uIcc_subset_Icc ⟨le_rfl, hsT⟩ hT)).intervalIntegrable (μ := volume)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := P.T)
    (f := fun r ↦ DL (y r) (α r) (z r - y r - ε • ξ r)) (C := C * b) fun r hr ↦ by
      rw [uIoc_of_le hsT] at hr
      have hr' := Ioc_subset_Icc_self hr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hC r hr') (hzξ r hr')
        (norm_nonneg _) ((norm_nonneg _).trans (hC r hr')))
  have hfun : (fun r ↦ DL (y r) (α r) (z r - y r - ε • ξ r)) =
      fun r ↦ DL (y r) (α r) (z r - y r) - ε * DL (y r) (α r) (ξ r) := by
    funext r; rw [map_sub, map_smul, smul_eq_mul]
  rw [hfun] at hI
  rw [intervalIntegral.integral_sub (hi (w := fun r ↦ z r - y r) (hz.sub h.continuousOn))
    ((hi hξ).const_mul ε), intervalIntegral.integral_const_mul,
    abs_of_nonneg (sub_nonneg.2 hsT), Real.norm_eq_abs] at hI
  have hg : |Dg (z P.T - y P.T - ε • ξ P.T)| ≤ ‖Dg‖ * b :=
    (Dg.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hzξ _ hT) (norm_nonneg _))
  rw [map_sub Dg (z P.T - y P.T), map_smul, smul_eq_mul] at hg
  calc _ = |((∫ r in s..P.T, DL (y r) (α r) (z r - y r)) -
        ε * ∫ r in s..P.T, DL (y r) (α r) (ξ r)) + (Dg (z P.T - y P.T) - ε * Dg (ξ P.T))| := by
        ring_nf
    _ ≤ C * b * (P.T - s) + ‖Dg‖ * b := (abs_add_le _ _).trans (add_le_add hI hg)
    _ = (C * (P.T - s) + ‖Dg‖) * b := by ring

/-- **The first-order change of the cost under a needle-shaped perturbation.** Let `U` be
compact, let `L(·, u)` have the derivative `∂ₓL(x, u)` at every `x` for `u ∈ U`, with `∂ₓL`
continuous on `ℝⁿ × U`, and let `g` have the derivative `Dg` at `y T`. Let `(α, y)` be admissible
from `(t, x)`, let `t < s ≤ T` be a Lebesgue point of the running cost from the left, let `u ∈ U`
and let `ξ` be continuous on `[s, T]`. Then for every `η > 0` there is `δ > 0` such that, for every
`ε ∈ (0, δ)` and every admissible pair `(β, z)` from `(t, x)` with
* `β = u` on `(s - ε, s]` and `β = α` elsewhere,
* `z = y` on `[t, s - ε]` and `‖z r - y s‖ ≤ δ` on `(s - ε, s]`,
* `‖z τ - y τ - ε ξ τ‖ ≤ δ ε` for `τ ∈ [s, T]`,

the cost of `(β, z)` is within `η ε` of
`cost(α, y) + ε (Dg ξ(T) + ∫ r in s..T, ∂ₓL(y r, α r) ξ(r) + L(y s, u) - L(y s, α s))`.

In other words, if `z = y + ε ξ + o(ε)` uniformly on `[s, T]`, then the cost changes by
`ε (Dg ξ(T) + ∫ r in s..T, ∂ₓL(y r, α r) ξ(r) + L(y s, u) - L(y s, α s)) + o(ε)`. -/
theorem exists_pos_abs_cost_sub_cost_sub_mul_le (hU : IsCompact P.U)
    (hLD : ∀ u ∈ P.U, ∀ x, HasFDerivAt (fun x ↦ P.L x u) (DL x u) x)
    (hDL : ContinuousOn (uncurry DL) (univ ×ˢ P.U)) (hg : HasFDerivAt P.g Dg (y P.T))
    (h : P.IsAdmissiblePair t x α y) (hts : t < s) (hsT : s ≤ P.T)
    (hLs : HasDerivWithinAt (fun r ↦ ∫ q in t..r, P.L (y q) (α q)) (P.L (y s) (α s)) (Iic s) s)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ P.U) {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : ContinuousOn ξ (Icc s P.T)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ (β : ℝ → EuclideanSpace ℝ (Fin m))
      (z : ℝ → EuclideanSpace ℝ (Fin n)), P.IsAdmissiblePair t x β z →
      (∀ r ∈ Ioc (s - ε) s, β r = u) → (∀ r ∉ Ioc (s - ε) s, β r = α r) →
      EqOn z y (Icc t (s - ε)) → (∀ r ∈ Ioc (s - ε) s, ‖z r - y s‖ ≤ δ) →
      (∀ τ ∈ Icc s P.T, ‖z τ - y τ - ε • ξ τ‖ ≤ δ * ε) →
      |P.cost t β z - P.cost t α y - ε * (Dg (ξ P.T) +
        (∫ r in s..P.T, DL (y r) (α r) (ξ r)) + (P.L (y s) u - P.L (y s) (α s)))| ≤ η * ε := by
  have hsI : s ∈ Icc s P.T := ⟨le_rfl, hsT⟩
  obtain ⟨Cξ, hCξ⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ
  obtain ⟨CD, hCD⟩ := ((isCompact_Icc.image_of_continuousOn
    (h.continuousOn.mono (Icc_subset_Icc_left hts.le))).prod hU).exists_bound_of_continuousOn
      (hDL.mono (prod_mono (subset_univ _) subset_rfl))
  have hCξ0 : 0 ≤ Cξ := (norm_nonneg _).trans (hCξ s hsI)
  have hCD0 : 0 ≤ CD := (norm_nonneg _).trans (hCD (y s, α s) ⟨mem_image_of_mem y hsI, h.mem s⟩)
  -- The change of the running cost on the needle, and the derivative of the cost from `s`.
  obtain ⟨δA, hδA, hA⟩ := h.exists_pos_abs_integral_sub_integral_sub_mul_le hts hsT hLs
    (hLD u hu (y s)).continuousAt (η := η / 3) (by positivity)
  obtain ⟨δB, hδB, hB⟩ := (h.restrict hts.le).exists_pos_abs_cost_sub_cost_sub_le hU hLD hDL hg
    hsT (η := η / (3 * (Cξ + 1))) (by positivity)
  set C := CD * (P.T - s) + ‖Dg‖
  set δ := min (min (δA / 2) 1) (min (s - t) (min (δB / (Cξ + 1)) (η / (3 * (C + 1)))))
  have hδ : 0 < δ := by simp only [δ, lt_min_iff, sub_pos]; exact ⟨⟨by positivity, one_pos⟩,
    hts, by positivity, by positivity⟩
  refine ⟨δ, hδ, fun ε hε β z hz hβu hβα hzy hzs hzξ ↦ ?_⟩
  obtain ⟨hε0, hεδ⟩ := hε
  have hδA' : δ ≤ δA / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδs : δ ≤ s - t := (min_le_right _ _).trans (min_le_left _ _)
  have hδB : δ ≤ δB / (Cξ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδC : δ ≤ η / (3 * (C + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hts' : t ≤ s - ε := by linarith
  obtain ⟨hzu, hzα⟩ := integrable_L_of_needle hz hts' hε0.le hsT hβu hβα
  -- On the needle.
  have hA' := hA ε ⟨hε0, by linarith⟩ z hzu fun r hr ↦ (hzs r hr).trans_lt (by linarith)
  -- After the needle.
  have hzc : ContinuousOn z (Icc s P.T) := hz.continuousOn.mono (Icc_subset_Icc_left hts.le)
  have hd : ∀ r ∈ Icc s P.T, ‖z r - y r‖ ≤ (Cξ + 1) * ε := fun r hr ↦ by
    have h2 : ‖ε • ξ r‖ ≤ ε * Cξ := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]; exact mul_le_mul_of_nonneg_left (hCξ r hr) hε0.le
    linarith [norm_le_norm_sub_add (z r - y r) (ε • ξ r), hzξ r hr,
      mul_le_of_le_one_left hε0.le hδ1]
  have hB' := hB z hzc hzα ((Cξ + 1) * ε)
    ((lt_div_iff₀' (by positivity)).1 (hεδ.trans_le hδB)) hd
  have hlin := abs_integral_add_sub_mul_le (Dg := Dg) hU hDL (h.restrict hts.le) hsT
    (fun r hr ↦ hCD (y r, α r) ⟨mem_image_of_mem y hr, h.mem r⟩) hzc hξ hzξ
  rw [cost_sub_cost_eq h hz hts' hε0.le hsT hβu hβα hzy]
  have hCδ : C * (δ * ε) ≤ η / 3 * ε := by
    rw [le_div_iff₀ (by positivity)] at hδC
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε0.le
  have hηB : η / (3 * (Cξ + 1)) * ((Cξ + 1) * ε) = η / 3 * ε := by field_simp
  rw [hηB] at hB'
  rw [abs_le] at hA' hB' hlin ⊢
  constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2, hlin.1, hlin.2]

end IsAdmissiblePair

end TauCeti.ControlProblem
