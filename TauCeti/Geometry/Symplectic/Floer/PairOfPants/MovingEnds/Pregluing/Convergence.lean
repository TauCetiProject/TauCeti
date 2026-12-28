/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence.BandChart

/-!
# Orthonormal jets near a sphere with moving input ends broken at an end

A sphere with moving input ends has input ends at the centers `c i`, of nonzero scales `a i`,
and an output end at `∞`. In real coordinates it is the plane minus the centers,
`U = TauCeti.Floer.movingEndsDomain c`, with the cylindrical weight
`ρ = TauCeti.Floer.movingEndsWeight c`; the members of the associativity family of the
pair-of-pants product live on such spheres. Its one-dimensional moduli spaces break off Floer
cylinders at the ends. Let `u` be a map on `U` converging along the ends to loops, `v` a cylinder
breaking off at one end along the loop `x`, and `w_R` the map pre-glued at that end:

* at the output end, `w_R = preglueEnd ∞ x u v R` (`TauCeti.Floer.preglueEnd`), read in the
  output end chart `φ'_∞`;
* at the input end `i`, `w_R = preglueAffineEnd c_i a_i 0 x u v R`
  (`TauCeti.Floer.preglueAffineEnd`), read in the chart `ψ_i = A_i ∘ φ'_0` of the input end,
  `A_i(w) = c_i + a_i w` (`TauCeti.Floer.movingEndChart c a (some i)`).

The surjectivity of gluing at these ends takes as a hypothesis that, for a sequence of solutions
`w_k` and gluing parameters `R_k → ∞`, the orthonormal jets of `w_k - w_{R_k}` lie in
`Lᵖ(U, ρ ds dt)` with norms tending to zero. This file derives that hypothesis from convergence to
the broken configuration and exponential bounds on the necks and ends, at the output end
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`)
and at each input end (`TauCeti.Floer.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds`). They
are the counterparts on a sphere with moving input ends of the statement for the pair of pants,
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`, and the inputs
of the surjectivity of gluing along the associativity family,
`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd_of_associativity`
and its counterpart at the input ends: the configurations of that family have nonzero scales,
disjoint input discs and centers in the disc `|w| ≤ 2 exp (2π)`
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`).

The proof splits `U` into the compact truncation `Σ₂` (`TauCeti.ThricePuncturedSphere.`
`puncturedSphereTruncation`) and the parts of the ends beyond the height `2`
(`TauCeti.Floer.eLpNorm_le_indicator_puncturedSphereTruncation_add_sum`).

* **The core.** On `Σ₂` every longitudinal coordinate is at most `2`, so once `R_k > 3` the
  pre-glued map is `u` there, and the `Lᵖ` norms over `Σ₂` tend to zero by uniform convergence
  (`TauCeti.ConformalSobolev.IsWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub`).
* **The ends.** Each end is a conformal band chart of `U` (`TauCeti.Floer.movingEndBandChart`),
  in which beyond the height `2` the conformal factor `r √ρ` lies between `1`
  (`TauCeti.Floer.one_le_movingEndBandChart_scale_mul_sqrt`) and a constant, for disjoint input
  discs with centers in the disc `|w| ≤ 2 exp (2π)`
  (`TauCeti.Floer.exists_forall_movingEndBandChart_scale_mul_sqrt_le`). The
  ends are disjoint beyond the height `1` (`TauCeti.Floer.movingEndCoord_le_one_of_ne`), so on the
  ends that do not break the pre-glued map is `u`, and the orthonormal jets tend to zero
  (`TauCeti.Floer.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_movingEndChart`,
  from `TauCeti.ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq`).
  On the glued end the pre-glued map read in the chart is the pre-glued cylinder translated by
  `R_k`, and they tend to zero by `TauCeti.ConformalBandChart.`
  `tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_chart_eq_preglue`.

The exponential bounds are assumed here; for Floer solutions they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. For Floer solutions converging to the
broken configuration they are derived in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.ThinNeck`, and combined with
this file in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Limit`. The target
is a normed space `V`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
  {c a : ι → ℂ}

/-! ### The ends as conformal band charts -/

section Geometry

variable (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
  (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * exp (2 * π))
include ha hsep hout

/-- Beyond the height `2`, the chart of each end lands in `U`, and the conformal factor `r √ρ`
read in it lies between `1` and a constant: the hypotheses of the band-chart end steps, collected
from `TauCeti.Floer.movingEndChart_mem_of_one_lt`,
`TauCeti.Floer.one_le_movingEndBandChart_scale_mul_sqrt` and
`TauCeti.Floer.exists_forall_movingEndBandChart_scale_mul_sqrt_le`. -/
private theorem movingEndBandChart_mem_and_exists_bound (e : Option ι) :
    (∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 →
      (movingEndBandChart c a e fun i _ ↦ ha i).chart ζ ∈ movingEndsDomain c) ∧
      ∃ M, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
        1 ≤ (movingEndBandChart c a e fun i _ ↦ ha i).scale ζ *
            √(movingEndsWeight c ((movingEndBandChart c a e fun i _ ↦ ha i).chart ζ)) ∧
          (movingEndBandChart c a e fun i _ ↦ ha i).scale ζ *
            √(movingEndsWeight c ((movingEndBandChart c a e fun i _ ↦ ha i).chart ζ)) ≤ M := by
  obtain ⟨M, hM⟩ := exists_forall_movingEndBandChart_scale_mul_sqrt_le ha hsep hout e
  rw [movingEndBandChart_chart]
  exact ⟨fun ζ hζ ↦ movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout (by linarith),
    M, fun ζ hζ ↦ ⟨one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith), hM ζ hζ⟩⟩

/-- **On an end where the maps agree with `u`, the orthonormal jets of `w_k - g_k` tend to zero.**
Let the discs `|w - c i| < |a i| / 2` of the input ends, of nonzero scales, be pairwise disjoint and
lie in the disc `|w| ≤ 2 exp (2π)`. Let `w_k → u` in `C¹` locally uniformly on `U`, and let `e` be
an end along which, read in its chart, both `u` and, beyond the height `T₁` and with constants
independent of `k`, the maps `w_k` converge exponentially in `C¹` to a loop `y`. If eventually every
`g_k` agrees with `u` near every point of `U` beyond the height `T₀ ≥ 2` of `e`, such as the
pre-glued maps on an end other than the glued one, and the differences `w_k - g_k` are `C¹` on
`U`, then for `1 ≤ p < ∞` the `Lᵖ(U, ρ ds dt)` norms beyond that height of the orthonormal jets of
`w_k - g_k` tend to zero: the end is the band chart `TauCeti.Floer.movingEndBandChart`, so this is
`TauCeti.ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq`. -/
theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_movingEndChart
    (e : Option ι) {β : Type*} {l : Filter β} {y : ℝ → V} {u : ℝ × ℝ → V}
    {w g : β → ℝ × ℝ → V} {C κ T₀ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ)
    (hT₀ : 2 ≤ T₀) (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) (movingEndsDomain c))
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - g k) (movingEndsDomain c))
    (hg : ∀ᶠ k in l, ∀ z ∈ movingEndsDomain c, T₀ < movingEndCoord c a e z → g k =ᶠ[𝓝 z] u)
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ movingEndChart c a e) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
        C * exp (-(κ * s)))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a e) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({z | T₀ < movingEndCoord c a e z}.indicator
      (orthonormalJet (movingEndsWeight c) (w k - g k))) p
      (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  obtain ⟨hΦU, M, hM⟩ := movingEndBandChart_mem_and_exists_bound ha hsep hout e
  have hΦ := movingEndBandChart_chart (c := c) e fun i _ ↦ ha i
  refine ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq
    (movingEndBandChart c a e fun i _ ↦ ha i) (isWeight_movingEndsWeight c) hp
    (measurableSet_lt measurable_const (measurable_movingEndCoord c a e)) (by linarith)
    (fun ζ ↦ by rw [hΦ, mem_ofPred_eq, movingEndCoord_movingEndChart fun i _ ↦ ha i])
    (fun ζ hζ ↦ hΦU ζ (by linarith)) (fun ζ hζ ↦ hM ζ (by linarith)) hκ hu hw hfc ?_ hwu hdwu
    (by rwa [hΦ]) (by rwa [hΦ])
  filter_upwards [hg] with k hk ζ hζ
  exact hk _ (hΦU ζ (by linarith))
    (by rwa [hΦ, movingEndCoord_movingEndChart fun i _ ↦ ha i])

/-! ### The orthonormal jets near a broken configuration -/

/-- **Near a configuration broken at the end `e₀`, the orthonormal jets of `w_k - g_k` tend to
zero**, given that they do on the end `e₀` beyond the height `2`, that `g_k` agrees with `u` near
every point of `U` at height at most `2` on `e₀`, and that `w_k` and `u` converge exponentially to
the same loop along every other end. -/
private theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_movingEnds
    (e₀ : Option ι) {ι' : Type*} {l : Filter ι'} {u : ℝ × ℝ → V} {w g : ι' → ℝ × ℝ → V}
    {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ)
    (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) (movingEndsDomain c))
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - g k) (movingEndsDomain c))
    (hg : ∀ᶠ k in l, ∀ z ∈ movingEndsDomain c, movingEndCoord c a e₀ z ≤ 2 → g k =ᶠ[𝓝 z] u)
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hglued : Tendsto (fun k ↦ eLpNorm ({z | 2 < movingEndCoord c a e₀ z}.indicator
      (orthonormalJet (movingEndsWeight c) (w k - g k))) p
      (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0))
    (hy : ∀ e ≠ e₀, ∃ y : ℝ → V,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ movingEndChart c a e) (s, t) - y t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
          C * exp (-(κ * s))) ∧
      ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ movingEndChart c a e) (s, t) - y t‖ +
          ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤
            C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet (movingEndsWeight c) (w k - g k)) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet (movingEndsWeight c) (w k - g k)) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  set μ := areaMeasure (movingEndsDomain c) (movingEndsWeight c)
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hρ := isWeight_movingEndsWeight c
  set F : ι' → ℝ × ℝ → V × V × V := fun k ↦ orthonormalJet (movingEndsWeight c) (w k - g k)
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ :=
    hfc.mono fun k hk ↦ ConformalSobolev.aestronglyMeasurable_orthonormalJet hρ hk
  -- On the core `Σ₂` every longitudinal coordinate is at most `2`, so `g_k` is `u` there.
  set K := Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a 2
  have hcore : Tendsto (fun k ↦ eLpNorm (K.indicator (F k)) p μ) l (𝓝 0) :=
    hρ.tendsto_eLpNorm_indicator_orthonormalJet_sub
      (isCompact_preimage_puncturedSphereTruncation c a 2)
      (preimage_puncturedSphereTruncation_subset ha 2) p hu hw hFm hwu hdwu
      (hg.mono fun k hk z hz ↦
        have hz' := (mem_preimage_puncturedSphereTruncation_iff ha zero_le_two).1 hz
        hk z hz'.1 (hz'.2 e₀))
  -- On every other end the maps `g_k` are `u` beyond the height `2`.
  have hend (e : Option ι) : Tendsto (fun k ↦
      eLpNorm ({z | 2 < movingEndCoord c a e z}.indicator (F k)) p μ) l (𝓝 0) := by
    by_cases he : e = e₀
    · subst he
      exact hglued
    obtain ⟨y, huy, hwy⟩ := hy e he
    refine tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_movingEndChart ha hsep hout
      e hp hκ le_rfl hu hw hfc ?_ hwu hdwu huy hwy
    -- A point beyond the height `2` of `e` is at height at most `1` on `e₀`.
    filter_upwards [hg] with k hk z hz hz₂
    exact hk z hz ((movingEndCoord_le_one_of_ne hsep hout he (by linarith)).trans one_le_two)
  -- The core and the ends cover `U`.
  have hsum : Tendsto (fun k ↦ eLpNorm (K.indicator (F k)) p μ +
      ∑ e, eLpNorm ({z | 2 < movingEndCoord c a e z}.indicator (F k)) p μ) l (𝓝 0) := by
    simpa using hcore.add (tendsto_finsetSum Finset.univ fun e _ ↦ hend e)
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le)
      (.of_forall fun k ↦
        eLpNorm_le_indicator_puncturedSphereTruncation_add_sum ha _ (F k) zero_le_two)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

/-- **Near a sphere with moving input ends broken at its output end, the orthonormal jets of
`w_k - w_{R_k}` tend to zero in `Lᵖ(U, ρ ds dt)`.** Consider a sphere with moving input ends with
nonzero scales `a i`, pairwise disjoint input discs `|w - c i| < |a i| / 2` and
`|c i| + |a i| / 2 ≤ 2 exp (2π)`, on the plane `U` minus the centers with the cylindrical weight
`ρ`. Let `u` be a map `C¹` on `U`, converging exponentially in `C¹`, read in the output end chart
`φ'_∞`, to the loop `x`, and read in the chart `ψ_i` of every input end `i`, to a loop `y i`. Let
`v` be a `C¹` cylinder of period one in `t`, converging exponentially to `x` as `s → -∞` and to a
loop `x₊` as `s → ∞`. Let `w_k` be maps `C¹` on `U` and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on `U`, and read in `φ'_∞`, the
  translates `w_k(φ'_∞(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `φ'_∞`, `w_k` is within
  `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `φ'_∞`, `w_k` is within `C e^{-κ (s - 2R_k)}` of
  the stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in `ψ_i` for every input end `i`,
  within `C e^{-κ s}` of that over `y i` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the maps `w_{R_k} = preglueEnd ∞ x u v R_k` pre-glued at the output end,
eventually lie in `Lᵖ(U, ρ ds dt)`, and their `Lᵖ` norms tend to zero. All bounds are only
required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds
    {ι' : Type*} {l : Filter ι'} {x xp : ℝ → V} {y : ι → ℝ → V} {u v : ℝ × ℝ → V}
    {w : ι' → ℝ × ℝ → V} {R : ι' → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u (movingEndsDomain c)) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) (movingEndsDomain c))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ positiveEndChart inf) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ positiveEndChart inf) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart c a (some i)) (s, t) - y i t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (y i) t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart inf) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart inf) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ i, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a (some i)) (s, t) - y i t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a (some i)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (y i) t)‖ ≤ C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet (movingEndsWeight c) (w k - preglueEnd inf x u v (R k))) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet (movingEndsWeight c) (w k - preglueEnd inf x u v (R k))) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  have hρ := isWeight_movingEndsWeight c
  -- Once `R_k ≥ 1`, the differences are `C¹` on `U`.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueEnd inf x u v (R k)) (movingEndsDomain c) :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ (hw k).sub
      (contDiffOn_preglueEnd_inf hx hxp hv hvp hk (isOpen_movingEndsDomain c) hu)
  obtain ⟨hΦU, M, hM⟩ := movingEndBandChart_mem_and_exists_bound ha hsep hout none
  have hΦ := movingEndBandChart_chart (c := c) none fun i _ ↦ ha i
  rw [movingEndChart_none] at hΦ
  refine eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_movingEnds ha hsep hout none
    (C := C) (T₁ := T₁) hp hκ hu hw hfc ?_ hwu hdwu ?_ fun e he ↦ ?_
  · -- Below the height `R_k - 1` of the output end, the pre-glued map is `u`.
    filter_upwards [hR.eventually (eventually_gt_atTop 3)] with k hk z _ hz
    rw [movingEndCoord_none] at hz
    exact preglueEnd_inf_eventuallyEq_of_lt (by linarith) (by linarith)
  · rw [← hΦ] at hwv hdwv hux hwx hwxp
    exact ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_chart_eq_preglue
      (movingEndBandChart c a none fun i _ ↦ ha i) hρ hp
      (measurableSet_lt measurable_const (measurable_movingEndCoord c a none)) zero_le_two
      (fun ζ ↦ by
        rw [hΦ, mem_ofPred_eq, movingEndCoord_none, fst_positiveEndCoord_positiveEndChart])
      hΦU hM hκ hR (hx.differentiable one_ne_zero) hu (hv.differentiable one_ne_zero) hw hfc
      ((hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ by
        rw [hΦ]; exact preglueEnd_comp_positiveEndChart hxp hvp hk)
      hwu hdwu hwv hdwv hux hvx hvxp hwx hwxp
  · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 he
    exact ⟨y i, huy i, hwy i⟩

/-- **Near a sphere with moving input ends broken at an input end, the orthonormal jets of
`w_k - w_{R_k}` tend to zero in `Lᵖ(U, ρ ds dt)`.** Consider a sphere with moving input ends with
nonzero scales `a j`, pairwise disjoint input discs `|w - c j| < |a j| / 2` and
`|c j| + |a j| / 2 ≤ 2 exp (2π)`, on the plane `U` minus the centers with the cylindrical weight
`ρ`, and an input end `i`, read in its chart `ψ_i = A_i ∘ φ'_0`, `A_i(w) = c i + a i w`. Let `u` be
a map `C¹` on `U`, converging exponentially in `C¹`, read in `ψ_i`, to the loop `x`, and read in
the chart of every other end `e` (the output end chart `φ'_∞` for `e = none`), to a loop `y e`.
Let `v` be a `C¹` cylinder of period one in `t`, converging exponentially to `x` as `s → -∞` and to
a loop `x₊` as `s → ∞`. Let `w_k` be maps `C¹` on `U` and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on `U`, and read in `ψ_i`, the
  translates `w_k(ψ_i(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `ψ_i`, `w_k` is within
  `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `ψ_i`, `w_k` is within `C e^{-κ (s - 2R_k)}` of
  the stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in the chart of every other end
  `e`, within `C e^{-κ s}` of that over `y e` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the maps `w_{R_k} = preglueAffineEnd (c i) (a i) 0 x u v R_k` pre-glued at the
input end `i`, eventually lie in `Lᵖ(U, ρ ds dt)`, and their `Lᵖ` norms tend to zero. All bounds
are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds
    (i : ι) {ι' : Type*} {l : Filter ι'} {x xp : ℝ → V} {y : Option ι → ℝ → V} {u v : ℝ × ℝ → V}
    {w : ι' → ℝ × ℝ → V} {R : ι' → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u (movingEndsDomain c)) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) (movingEndsDomain c))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ movingEndChart c a (some i)) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ movingEndChart c a (some i)) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ movingEndChart c a (some i)) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ e ≠ some i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart c a e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a (some i)) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a (some i)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a (some i)) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a (some i)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ e ≠ some i, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a e) (s, t) - y e t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet (movingEndsWeight c) (w k - preglueAffineEnd (c i) (a i) zero x u v (R k)))
        p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet (movingEndsWeight c) (w k - preglueAffineEnd (c i) (a i) zero x u v (R k)))
        p (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  have hρ := isWeight_movingEndsWeight c
  -- The moved centre of the input end `i` is its center `c i`, which `U` avoids.
  have hUc : ∀ z ∈ movingEndsDomain c,
      Complex.equivRealProdCLM.symm z ≠ c i + a i * zero.endCenter :=
    fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i
  -- Once `R_k ≥ 1`, the differences are `C¹` on `U`.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueAffineEnd (c i) (a i) zero x u v (R k))
      (movingEndsDomain c) :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ (hw k).sub
      (contDiffOn_preglueAffineEnd (ha i) hx hxp hv hvp hk (isOpen_movingEndsDomain c) hUc hu)
  obtain ⟨hΦU, M, hM⟩ := movingEndBandChart_mem_and_exists_bound ha hsep hout (some i)
  have hΦ := movingEndBandChart_chart (c := c) (some i) fun j _ ↦ ha j
  refine eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_movingEnds ha hsep hout
    (some i) hp hκ hu hw hfc ?_ hwu hdwu ?_ fun e he ↦ ⟨y e, huy e he, hwy e he⟩
  · -- Below the height `R_k - 1` of the input end `i`, the pre-glued map is `u`.
    filter_upwards [hR.eventually (eventually_gt_atTop 3)] with k hk z hz hz₂
    rw [movingEndCoord_some_eq_fst_positiveEndCoord] at hz₂
    exact preglueAffineEnd_eventuallyEq_of_lt (ha i) (hUc z hz) (by linarith)
  · rw [← hΦ] at hwv hdwv hux hwx hwxp
    exact ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_chart_eq_preglue
      (movingEndBandChart c a (some i) fun j _ ↦ ha j) hρ hp
      (measurableSet_lt measurable_const (measurable_movingEndCoord c a (some i))) zero_le_two
      (fun ζ ↦ by rw [hΦ, mem_ofPred_eq, movingEndCoord_movingEndChart fun j _ ↦ ha j])
      hΦU hM hκ hR (hx.differentiable one_ne_zero) hu (hv.differentiable one_ne_zero) hw hfc
      ((hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ by
        -- The chart of the input end `i` is the end chart at `0` moved by `A_i`.
        rw [hΦ, movingEndChart_some, ← realChart_add_mul_comp_positiveEndChart_zero]
        exact preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart (ha i) hxp hvp hk)
      hwu hdwu hwv hdwv hux hvx hvxp hwx hwxp

end Geometry

end TauCeti.Floer
