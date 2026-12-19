/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Near a broken pair of pants, the orthonormal jets of `w_k - w_{R_k}` tend to zero

Let `u` be a map on the pair of pants `S = ℂ ∖ {0, 1}` whose end `q`, read in its positive end
chart `φ'_q`, converges to a loop `x`, and let `v` be a map of the cylinder converging to `x` as
`s → -∞` and to a loop `x₊` as `s → ∞`, all exponentially in `C¹`. Their pre-glued pair of pants
with gluing parameter `R` is `w_R = TauCeti.Floer.preglueEnd q x u v R`: it is `u` away from the
end `q` and up to the height `R - 1` on it, and `v(s - 2R, t)` beyond the height `R + 1`, read in
`φ'_q`. The gluing theorem for pairs of pants describes the solutions of the Floer equation within
an `R`-independent distance of `w_R` in `W^{1,p}_0(S)`, the Sobolev space of the cylindrical metric
`ρ (ds² + dt²)` normed by the `Lᵖ(S, ρ ds dt)` norm of the orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)`, as glued solutions. To apply it to a sequence of pairs of pants
converging to the broken configuration, one needs an a priori estimate placing them within that
distance of `w_R` for suitable `R`. This file proves the analytic core of that estimate, the
counterpart for pairs of pants of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue` for Floer cylinders.

Let `w_k` be maps `C¹` on `S` and `R_k → ∞` gluing parameters such that `w_k → u` in `C¹` locally
uniformly on `S`, the translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally
uniformly, and, with constants independent of `k`, `w_k` is exponentially close to the stationary
cylinders over `x` on the neck, over `x₊` far out on the glued end, and over the end loops of `u`
on the other two ends. Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}` eventually lie
in `Lᵖ(S, ρ ds dt)`, and their `Lᵖ` norms tend to zero
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`).

The proof splits `S` into the compact truncation `S₁` and the parts of the three ends beyond the
height `1`.

* **The core.** On `S₁` the pre-glued pair of pants is `u` once `R_k > 2`, the convergence
  `w_k → u` is uniform in `C¹`, the weight `ρ` is bounded below and the area is finite, so the
  `Lᵖ` norms over `S₁` tend to zero.
* **The ends.** Beyond the height `1` of an end, the `Lᵖ(S)` norm of an orthonormal jet is bounded
  by the `Lᵖ` norm on the strip of the jet read in the end chart
  (`TauCeti.Floer.eLpNorm_indicator_orthonormalJet_le`). On the two ends other than `q` the
  pre-glued pair of pants is `u`, and both `w_k` and `u` are exponentially close to the end loop
  of `u`. On the glued end the pre-glued pair of pants read in `φ'_q` is the pre-glued cylinder
  `TauCeti.Floer.preglue x (u ∘ φ'_q) v R_k` translated by `R_k`, and the pointwise bounds of the
  cylinder case (`TauCeti.Floer.norm_jet_sub_preglue_le_of_neck` and its companions) bound the jet
  of the difference at `(s, t)` by `δ (e^{-κ |s| / 2} + e^{-κ |s - 2R_k| / 2})` for large `k`. The
  `Lᵖ` norm of these bumps on the strip does not depend on `R_k`
  (`TauCeti.StripSobolev.eventually_memLp_and_tendsto_eLpNorm_of_le`). These estimates on an end
  are `TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue` and
  `TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub`.

The exponential bounds are assumed here; for Floer solutions they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. The target is a normed space `V`.

## Main results

* `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`: the
  orthonormal jets of `w_k - w_{R_k}` eventually lie in `Lᵖ(S, ρ ds dt)`, and their norms tend to
  zero.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
-/
public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.StripSobolev
open TauCeti.ConformalSobolev (orthonormalJet orthonormalJet_apply areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Convergence in the charts and on the core -/

section Core

/-- **On the compact core, the orthonormal jets of `w_k - w_{R_k}` tend to zero.** If `w_k → u`
in `C¹` locally uniformly on `S` and `R_k → ∞`, then on the truncation `S_{T₀}` the pre-glued
pair of pants is eventually `u`, and the `Lᵖ(S, ρ ds dt)` norms of the orthonormal jets of
`w_k - w_{R_k}` over `S_{T₀}` tend to zero. -/
private theorem tendsto_eLpNorm_indicator_truncation_orthonormalJet {ι : Type*} {l : Filter ι}
    {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (T₀ : ℝ)
    (p : ℝ≥0∞) (hR : Tendsto R l atTop) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hm : ∀ᶠ k in l, AEStronglyMeasurable
      (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)))
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal) :
    Tendsto (fun k ↦ eLpNorm ((Complex.equivRealProdCLM.symm ⁻¹' truncation T₀).indicator
      (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k)))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  refine isWeight_cylindricalWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub
    (isCompact_preimage_truncation T₀) (preimage_truncation_subset_thricePuncturedSphereReal T₀) p
    hu hw hm hwu hdwu ?_
  -- On `S_{T₀}`, every height is at most `T₀ < R_k - 1`, so the pre-glued pair of pants is `u`.
  filter_upwards [hR.eventually (eventually_gt_atTop (T₀ + 1))] with k hRk z hz
  have hzq : (positiveEndCoord q z).1 < R k - 1 := by
    have := (mem_truncation.1 hz).2.2 q
    rw [fst_positiveEndCoord]
    linarith
  exact preglueEnd_eventuallyEq_of_lt
    (ne_endCenter (preimage_truncation_subset_thricePuncturedSphereReal T₀ hz) q) hzq

end Core

/-! ### The orthonormal jets near a broken pair of pants -/

/-- **On every end, the jets of `w_k - w_{R_k}` beyond the height `1` tend to zero in `Lᵖ` of
the strip**, under the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`: on the glued
end by `tendsto_eLpNorm_indicator_jet_sub_preglue`, and on the other ends, where the pre-glued pair
of pants is `u`, by `tendsto_eLpNorm_indicator_jet_sub`. -/
private theorem tendsto_eLpNorm_indicator_jet_comp_positiveEndChart (r : Puncture) {ι : Type*}
    {l : Filter ι} {q : Puncture} {x xp : ℝ → V} {y : Puncture → ℝ → V} {u v : ℝ × ℝ → V}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} (p : ℝ≥0∞) (hp : p ≠ 0)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ r ≠ q, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueEnd q x u v (R k)) ∘ positiveEndChart r))) p stripMeasure) l (𝓝 0) := by
  have hR1 : ∀ᶠ k in l, 1 ≤ R k := hR.eventually (eventually_ge_atTop 1)
  have hdφ {g : ℝ × ℝ → V} (hg : ContDiffOn ℝ 1 g thricePuncturedSphereReal) (ζ : ℝ × ℝ)
      (hζ : 1 < ζ.1) : DifferentiableAt ℝ (g ∘ positiveEndChart r) ζ :=
    ((contDiffAt_positiveEndChart_of_contDiffOn hg (one_pos.trans hζ)).differentiableAt
      one_ne_zero).comp ζ ((contDiff_positiveEndChart r 1).differentiable one_ne_zero ζ)
  -- Read in the end chart, the differences are `C¹` beyond the height `1`.
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueEnd q x u v (R k)) ∘ positiveEndChart r))) stripMeasure :=
    hR1.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (((hw k).sub (contDiffOn_preglueEnd hx hxp hu hv hvp hk)).comp
        (contDiff_positiveEndChart r 1).contDiffOn
        fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (one_pos.trans hζ))
  have hWU (T : ℝ) (ε : ℝ) (hε : 0 < ε) :=
    eventually_forall_norm_comp_positiveEndChart_sub_add_norm_sub_le r hu hw hwu hdwu one_pos T hε
  by_cases hrq : r = q
  · subst hrq
    -- On the glued end the differences are `w_k` minus the translated pre-glued cylinders.
    have he : ∀ᶠ k in l, (w k - preglueEnd r x u v (R k)) ∘ positiveEndChart r =
        (w k ∘ positiveEndChart r) -
          fun z ↦ preglue x (u ∘ positiveEndChart r) v (R k) (z - (R k, 0)) :=
      hR1.mono fun k hk ↦ by
        funext ζ
        simp only [comp_apply, Pi.sub_apply, ← preglueEnd_comp_positiveEndChart hxp hvp hk]
    refine (tendsto_eLpNorm_indicator_jet_sub_preglue p hp hκ zero_le_one hR
      (hx.differentiable one_ne_zero) (fun ζ hζ ↦ hdφ hu ζ hζ)
      (hv.differentiable one_ne_zero) (fun k ζ hζ ↦ hdφ (hw k) ζ hζ)
      (hfφ.congr (he.mono fun k hk ↦ by rw [hk])) hWU hwv hdwv hux hvx hvxp hwx
      hwxp).congr' (he.mono fun k hk ↦ by simp only [hk])
  · -- On the other ends the pre-glued pair of pants is `u`.
    have he : ∀ᶠ k in l, {ζ : ℝ × ℝ | 1 < ζ.1}.indicator
          (jet ((w k - preglueEnd q x u v (R k)) ∘ positiveEndChart r)) =
        {ζ : ℝ × ℝ | 1 < ζ.1}.indicator
          (jet ((w k ∘ positiveEndChart r) - u ∘ positiveEndChart r)) := by
      filter_upwards [hR.eventually (eventually_gt_atTop 1)] with k hk
      refine indicator_congr fun ζ hζ ↦ ?_
      have h : (w k - preglueEnd q x u v (R k)) ∘ positiveEndChart r =ᶠ[𝓝 ζ]
          (w k ∘ positiveEndChart r) - u ∘ positiveEndChart r :=
        (EventuallyEq.refl (𝓝 ζ) (w k ∘ positiveEndChart r)).sub
          (preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne (x := x) (u := u) (v := v) hrq
            (one_pos.trans hζ) hk)
      rw [jet_apply, jet_apply, h.eq_of_nhds, h.fderiv_eq]
    refine (tendsto_eLpNorm_indicator_jet_sub p hp hκ zero_le_one
      (fun ζ hζ ↦ hdφ hu ζ hζ) (fun k ζ hζ ↦ hdφ (hw k) ζ hζ)
      (hfφ.congr (he.mono fun k hk ↦ by rw [hk])) hWU (huy r hrq)
      (hwy r hrq)).congr' (he.mono fun k hk ↦ by simp only [hk])

/-- **Near a broken pair of pants, the orthonormal jets of `w_k - w_{R_k}` tend to zero in
`Lᵖ(S, ρ ds dt)`.** Let `u` be a map `C¹` on the pair of pants `S = ℂ ∖ {0, 1}`, converging
exponentially in `C¹` along the end `q`, read in its positive end chart `φ'_q`, to the loop `x`,
and along every other end `r` to a loop `y r`. Let `v` be a `C¹` cylinder of period one in `t`,
converging exponentially to `x` as `s → -∞` and to a loop `x₊` as `s → ∞`. Let `w_k` be maps
`C¹` on `S` and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on `S`, and read in `φ'_q`, the
  translates `w_k(φ'_q(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `φ'_q`, `w_k` is within
  `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `φ'_q`, `w_k` is within `C e^{-κ (s - 2R_k)}` of
  the stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in `φ'_r` for every other end
  `r`, within `C e^{-κ s}` of that over `y r` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the pre-glued pairs of pants `w_{R_k} = preglueEnd q x u v R_k`, eventually
lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`, and their `Lᵖ` norms tend to zero. All
bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd {ι : Type*}
    {l : Filter ι} {q : Puncture} {x xp : ℝ → V} {y : Puncture → ℝ → V} {u v : ℝ × ℝ → V}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) thricePuncturedSphereReal)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart q) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ r ≠ q, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y r) t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  set μ := areaMeasure thricePuncturedSphereReal cylindricalWeight
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set F : ι → ℝ × ℝ → V × V × V :=
    fun k ↦ orthonormalJet cylindricalWeight (w k - preglueEnd q x u v (R k))
  -- Once `R_k ≥ 1`, the differences are `C¹` on `S`, so their orthonormal jets are measurable.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueEnd q x u v (R k))
      thricePuncturedSphereReal := (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
    (hw k).sub (contDiffOn_preglueEnd hx hxp hu hv hvp hk)
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ := hfc.mono fun k hk ↦
    ((ConformalSobolev.continuousOn_orthonormalJet isWeight_cylindricalWeight
      hk).aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      ConformalSobolev.areaMeasure_absolutelyContinuous
  -- On each end the `Lᵖ(S)` norms tend to zero, by the transfer along the end chart.
  have hend (r : Puncture) : Tendsto (fun k ↦
      eLpNorm ({z | 1 < (positiveEndCoord r z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    have hc := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_indicator_jet_comp_positiveEndChart r
      p hp₀ hκ hR hx hxp hu hv hvp hw hwu hdwu hwv hdwv hux huy hvx hvxp hwx hwxp hwy)
      (Or.inr (ENNReal.ofReal_ne_top (r := 5 * π * (5 * π + 2))))
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hfc, hFm] with k hk hkm
    exact eLpNorm_indicator_orthonormalJet_le r hp zero_le_one hkm fun ζ hζ ↦
      (contDiffAt_positiveEndChart_of_contDiffOn hk (one_pos.trans hζ)).differentiableAt
        one_ne_zero
  -- On the core they tend to zero by uniform convergence; the core and the ends cover `S`.
  have hsum : Tendsto (fun k ↦ eLpNorm
      ((Complex.equivRealProdCLM.symm ⁻¹' truncation 1).indicator (F k)) p μ +
        ∑ r, eLpNorm ({z | 1 < (positiveEndCoord r z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    simpa using (tendsto_eLpNorm_indicator_truncation_orthonormalJet 1 p hR hu hw hFm hwu
      hdwu).add (tendsto_finsetSum Finset.univ fun r _ ↦ hend r)
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le)
      (.of_forall fun k ↦ eLpNorm_le_indicator_truncation_add_sum (F k) 1)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end TauCeti.Floer
