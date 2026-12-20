/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Orthonormal jets near a broken sphere with moving input ends

The associativity of the pair-of-pants product counts the members of a family of spheres with
moving input ends: the plane `U` minus the centers `c i` of the input ends, of scales `a i`, with an
output end at `∞`, and the cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c`. Its
one-dimensional moduli spaces break off Floer cylinders at the output end and at the input ends.
Let `u` be a map on `U` and `v` a cylinder breaking off at one of these ends along a loop `x`, with
far loop `x₊`, and let `w_R` be the map pre-glued at that end:

* at the output end, `w_R = preglueEnd ∞ x u v R` (`TauCeti.Floer.preglueEnd`);
* at the input end `i`, `w_R = preglueAffineEnd (c i) (a i) 0 x u v R`
  (`TauCeti.Floer.preglueAffineEnd`).

Surjectivity of gluing for such a family takes as a hypothesis that the orthonormal jets of the
differences `w_k - w_{R_k}` lie in `Lᵖ(U, ρ ds dt)`, with norms tending to zero. This file derives
that hypothesis from convergence to the broken configuration and exponential bounds: the
counterpart on spheres with moving input ends of the statement for pairs of pants,
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`.

Let `w_k` be maps `C¹` on `U` and `R_k → ∞` gluing parameters such that `w_k → u` in `C¹` locally
uniformly on `U`, the translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly
in the chart `φ` of the glued end, and, with constants independent of `k`, `w_k` is exponentially
close to the stationary cylinders over `x` on the neck, over `x₊` far out on the glued end, and
over the end loops of `u` on the other ends, read in their charts
`TauCeti.Floer.movingEndChart c a e`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}` eventually lie in `Lᵖ(U, ρ ds dt)`, and their norms tend to zero (in the namespace
`TauCeti.Floer`, `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
at the output end and
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds` at an
input end). The discs `|w - c i| < |a i| / 2` are assumed pairwise disjoint and contained in the
disc `|w| ≤ 2 exp (2π)`, as for the members of the associativity family
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`).

The proof splits `U` into the compact truncation `Σ₂`
(`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`) and the parts of the ends beyond the
height `2` (`TauCeti.Floer.eLpNorm_le_indicator_puncturedSphereTruncation_add_sum`).

* **The core.** On `Σ₂` the pre-glued map is eventually `u`, so the `Lᵖ` norms over `Σ₂` tend to
  zero by uniform convergence
  (`TauCeti.ConformalSobolev.IsWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub`).
* **The ends.** Beyond the height `2` of an end, the conformal factor `r √ρ` of the cylindrical
  metric read in the band chart of the end is bounded above and below, so the `Lᵖ(U)` norm of an
  orthonormal jet is bounded by the `Lᵖ` norm on the strip of the jet read in the end chart
  (`TauCeti.Floer.exists_forall_eLpNorm_indicator_orthonormalJet_le_movingEndChart`). The ends are
  disjoint beyond the height `1`, so on the ends other than the glued one the pre-glued map is `u`,
  and both `w_k` and `u` are exponentially close to the end loop of `u`
  (`TauCeti.Floer.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_movingEndChart`).
  On the glued end the pre-glued map read in the end chart is the pre-glued cylinder
  `TauCeti.Floer.preglue x (u ∘ φ) v R_k` translated by `R_k`, and the jets of the differences
  tend to zero in `Lᵖ` of the strip (`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue`).

The exponential bounds are assumed here; for Floer solutions they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. The target is a normed space `V`.

## Main results

In the namespace `TauCeti.Floer`:

* `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`,
  `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds`: the
  orthonormal jets of `w_k - w_{R_k}`, pre-glued at the output end or at an input end, eventually
  lie in `Lᵖ(U, ρ ds dt)`, and their norms tend to zero.
* `tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_movingEndChart`: far out on an
  end where the maps agree with `u`, the orthonormal jets tend to zero.
* `exists_forall_eLpNorm_indicator_orthonormalJet_le_movingEndChart`: `Lᵖ` norms of orthonormal
  jets far out on an end, from the strip.
* `eLpNorm_le_indicator_puncturedSphereTruncation_add_sum`: the truncation and the ends cover the
  sphere with moving input ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through families of
  four-punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture TauCeti.StripSobolev
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure)
open TauCeti.Complex (realChart)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {c a : ι → ℂ}

/-! ### The truncation and the ends -/

/-- The longitudinal coordinate of an end of a sphere with moving input ends is measurable. -/
theorem measurable_movingEndCoord (c a : ι → ℂ) (e : Option ι) :
    Measurable (movingEndCoord c a e) := by
  cases e with
  | none =>
    rw [funext (movingEndCoord_none c a)]
    exact (measurable_positiveEndCoord inf).fst
  | some i =>
    rw [funext (movingEndCoord_some_eq_fst_positiveEndCoord c a i)]
    exact (measurable_positiveEndCoord zero).fst.comp
      (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous.measurable

/-- **The truncation and the ends cover the sphere with moving input ends**: for a function `F`,
nonzero scales and `T ≥ 0`, the `Lᵖ(U, ρ ds dt)` norm of `F` is at most the sum of its norms on the
truncation `Σ_T` and beyond the height `T` on each end, for `1 ≤ p`. -/
theorem eLpNorm_le_indicator_puncturedSphereTruncation_add_sum [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] (ha : ∀ i, a i ≠ 0) (F : ℝ × ℝ → E) {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    (hT : 0 ≤ T) :
    eLpNorm F p (areaMeasure (movingEndsDomain c) (movingEndsWeight c)) ≤
      eLpNorm ((Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T).indicator F) p
          (areaMeasure (movingEndsDomain c) (movingEndsWeight c)) +
        ∑ e, eLpNorm ({z | T < movingEndCoord c a e z}.indicator F) p
          (areaMeasure (movingEndsDomain c) (movingEndsWeight c)) := by
  set μ := areaMeasure (movingEndsDomain c) (movingEndsWeight c)
  set K := Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T
  set D : Option ι → Set (ℝ × ℝ) := fun e ↦ {z | T < movingEndCoord c a e z}
  have hKm : MeasurableSet K :=
    (isCompact_preimage_puncturedSphereTruncation c a T).isClosed.measurableSet
  have hDm (e : Option ι) : MeasurableSet (D e) :=
    measurableSet_lt measurable_const (measurable_movingEndCoord c a e)
  -- A point of `U` off `Σ_T` lies beyond the height `T` on some end.
  have hcover : movingEndsDomain c ⊆ ⋃ o : Option (Option ι), o.elim K D := fun z hz ↦ by
    by_cases hzK : z ∈ K
    · exact mem_iUnion.2 ⟨none, hzK⟩
    · obtain ⟨e, he⟩ : ∃ e, T < movingEndCoord c a e z := by
        by_contra! h
        exact hzK ((mem_preimage_puncturedSphereTruncation_iff ha hT).2 ⟨hz, h⟩)
      exact mem_iUnion.2 ⟨some e, he⟩
  have hμ : μ.restrict (movingEndsDomain c) = μ := Measure.restrict_eq_self_of_ae_mem
    (ConformalSobolev.ae_areaMeasure_mem (isOpen_movingEndsDomain c).measurableSet)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet]
  have hD (e : Option ι) : eLpNorm ({z | T < movingEndCoord c a e z}.indicator F) p μ =
      eLpNorm F p (μ.restrict (D e)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (hDm e).nullMeasurableSet
  simp only [hD]
  simpa only [hμ, Fintype.sum_option, Option.elim_none, Option.elim_some] using
    eLpNorm_restrict_le_sum_of_subset_iUnion (μ := μ) F Fact.out hcover

/-! ### `Lᵖ` norms on the ends -/

/-- **`Lᵖ` norms on an end, from the strip.** If the discs `|w - c i| < |a i| / 2` of the input
ends, of nonzero scales, are pairwise disjoint and lie in the disc `|w| ≤ 2 exp (2π)`, then for
every end `e` there is `M` such that, far out on `e`, beyond any height `T ≥ 2`, the
`Lᵖ(U, ρ ds dt)` norm of the orthonormal jet of a map `f` is at most `M` times the `Lᵖ` norm on the
strip of the jet of `f` read in the end chart beyond the same height, for `1 ≤ p < ∞`. -/
theorem exists_forall_eLpNorm_indicator_orthonormalJet_le_movingEndChart [Fintype ι]
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ M : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ f : ℝ × ℝ → V,
      AEStronglyMeasurable (orthonormalJet (movingEndsWeight c) f)
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c)) →
      (∀ ζ : ℝ × ℝ, T < ζ.1 → DifferentiableAt ℝ f (movingEndChart c a e ζ)) →
      eLpNorm ({z | T < movingEndCoord c a e z}.indicator
          (orthonormalJet (movingEndsWeight c) f)) p
          (areaMeasure (movingEndsDomain c) (movingEndsWeight c)) ≤
        ENNReal.ofReal M *
          eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator (jet (f ∘ movingEndChart c a e))) p
            stripMeasure := by
  obtain ⟨C, hC⟩ := exists_forall_movingEndBandChart_scale_mul_sqrt_le ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hchart : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  refine ⟨max C 1 * (max C 1 + 2), fun T hT f hfm hf ↦ ?_⟩
  rw [← hchart] at hf ⊢
  -- The chart reads the part of the end beyond the height `T` as the part `s > T` of the strip,
  -- where the conformal factor `r √ρ` lies between `1` and `max C 1`.
  refine Φ.eLpNorm_indicator_orthonormalJet_le (isWeight_movingEndsWeight c) hp
    (measurableSet_lt measurable_const (measurable_movingEndCoord c a e)) (fun ζ ↦ ?_)
    (fun ζ hζ ↦ ⟨?_, ?_⟩) hfm hf
  · rw [Set.mem_ofPred_eq, hchart, movingEndCoord_movingEndChart fun i _ ↦ ha i]
  · rw [hchart]
    exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith)
  · rw [hchart]
    exact (hC ζ (by linarith)).trans (le_max_left _ _)

variable [Fintype ι]

/-- **From the strip to an end.** If the maps `f_k` are eventually `C¹` on `U` and, read in the
chart of the end `e`, their jets beyond the height `T₀ ≥ 2` tend to zero in `Lᵖ` of the strip, then
so do the `Lᵖ(U, ρ ds dt)` norms of their orthonormal jets beyond that height. -/
private theorem tendsto_eLpNorm_indicator_orthonormalJet_of_movingEndChart (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) {β : Type*}
    {l : Filter β} {f : β → ℝ × ℝ → V} {T₀ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hT₀ : 2 ≤ T₀) (hf : ∀ᶠ k in l, ContDiffOn ℝ 1 (f k) (movingEndsDomain c))
    (hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet (f k ∘ movingEndChart c a e))) p stripMeasure) l (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm ({z | T₀ < movingEndCoord c a e z}.indicator
      (orthonormalJet (movingEndsWeight c) (f k))) p
      (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  obtain ⟨M, hM⟩ :=
    exists_forall_eLpNorm_indicator_orthonormalJet_le_movingEndChart (V := V) ha hsep hout e hp
  have hM' := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top (r := M)))
  rw [mul_zero] at hM'
  refine tendsto_nhds_bot_mono hM' ?_
  filter_upwards [hf] with k hk
  refine hM T₀ hT₀ _
    (ConformalSobolev.aestronglyMeasurable_orthonormalJet (isWeight_movingEndsWeight c) hk)
    fun ζ hζ ↦ ?_
  exact (hk.contDiffAt ((isOpen_movingEndsDomain c).mem_nhds (movingEndChart_mem_of_one_lt
    (fun i _ ↦ ha i) hsep hout (by linarith)))).differentiableAt one_ne_zero

/-- **On an end where the maps agree with `u`, the orthonormal jets of `w_k - g_k` tend to zero.**
Let the discs `|w - c i| < |a i| / 2` of the input ends, of nonzero scales, be pairwise disjoint and
lie in the disc `|w| ≤ 2 exp (2π)`. Let `w_k → u` in `C¹` locally uniformly on `U`, and let `e` be
an end along which, read in its chart, both `u` and, beyond the height `T₁` and with constants
independent of `k`, the maps `w_k` converge exponentially in `C¹` to a loop `y`. If eventually every
`g_k` agrees with `u` near every point of `U` beyond the height `T₀ ≥ 2` of `e`, such as the
pre-glued maps on an end other than the glued one, and the differences `w_k - g_k` are `C¹` on
`U`, then for `1 ≤ p < ∞` the `Lᵖ(U, ρ ds dt)` norms beyond that height of the orthonormal jets of
`w_k - g_k` tend to zero. -/
theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_movingEndChart
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) {β : Type*}
    {l : Filter β} {y : ℝ → V} {u : ℝ × ℝ → V} {w g : β → ℝ × ℝ → V} {C κ T₀ T₁ : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ) (hT₀ : 2 ≤ T₀)
    (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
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
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set φ := movingEndChart c a e
  have hφd : ContDiff ℝ 1 φ := contDiff_movingEndChart c a e
  have hφU (ζ : ℝ × ℝ) (hζ : 1 < ζ.1) : φ ζ ∈ movingEndsDomain c :=
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hζ
  have hdφ {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f (movingEndsDomain c)) (ζ : ℝ × ℝ)
      (hζ : T₀ < ζ.1) : DifferentiableAt ℝ (f ∘ φ) ζ :=
    ((hf.contDiffAt ((isOpen_movingEndsDomain c).mem_nhds (hφU ζ (by linarith)))).differentiableAt
      one_ne_zero).comp ζ (hφd.differentiable one_ne_zero ζ)
  -- Read in the end chart beyond the height `T₀`, the maps `g_k` are `u`.
  have he : ∀ᶠ k in l, {ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet ((w k - g k) ∘ φ)) =
      {ζ : ℝ × ℝ | T₀ < ζ.1}.indicator (jet ((w k ∘ φ) - u ∘ φ)) := by
    filter_upwards [hg] with k hk
    refine indicator_congr fun ζ hζ ↦ ?_
    have hζ' : T₀ < ζ.1 := hζ
    have h : (w k - g k) ∘ φ =ᶠ[𝓝 ζ] (w k ∘ φ) - u ∘ φ :=
      (EventuallyEq.refl (𝓝 ζ) (w k ∘ φ)).sub
        ((hk _ (hφU ζ (by linarith))
          (by rwa [movingEndCoord_movingEndChart fun i _ ↦ ha i])).comp_tendsto
            hφd.continuous.continuousAt)
    rw [jet_apply, jet_apply, h.eq_of_nhds, h.fderiv_eq]
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet ((w k - g k) ∘ φ))) stripMeasure :=
    hfc.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (hk.comp hφd.contDiffOn fun ζ (hζ : T₀ < ζ.1) ↦ hφU ζ (by linarith))
  have hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T₀ < ζ.1}.indicator
      (jet ((w k - g k) ∘ φ))) p stripMeasure) l (𝓝 0) :=
    (tendsto_eLpNorm_indicator_jet_sub p hp₀ hκ (by linarith) (fun ζ hζ ↦ hdφ hu ζ hζ)
      (fun k ζ hζ ↦ hdφ (hw k) ζ hζ) (hfφ.congr (he.mono fun k hk ↦ by rw [hk]))
      (fun T ε hε ↦ eventually_forall_norm_comp_sub_add_norm_fderiv_comp_sub_le
        (isOpen_movingEndsDomain c) (fun k ↦ (hw k).differentiableOn one_ne_zero)
        (hu.differentiableOn one_ne_zero) hφd hwu hdwu (isCompact_Icc.prod isCompact_Icc)
        (fun ζ hζ ↦ hφU ζ (by linarith [hζ.1.1])) hε) huy hwy).congr'
      (he.mono fun k hk ↦ by simp only [hk])
  exact tendsto_eLpNorm_indicator_orthonormalJet_of_movingEndChart ha hsep hout e hp hT₀ hfc hlim

/-! ### The orthonormal jets near a broken sphere -/

/-- **On the glued end, the orthonormal jets of `w_k - g_k` beyond the height `2` tend to zero in
`Lᵖ(U)`**, for maps `g_k` which, read in the chart `φ` of the end `e`, are the pre-glued cylinders
`preglue x (u ∘ φ) v R_k` translated by `R_k`, under the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds`
on that end: read in the end chart, by `tendsto_eLpNorm_indicator_jet_sub_preglue`. -/
private theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_movingEndChart_eq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) {β : Type*}
    {l : Filter β} {x xp : ℝ → V} {u v : ℝ × ℝ → V} {w g : β → ℝ × ℝ → V} {R : β → ℝ}
    {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop)
    (hx : ContDiff ℝ 1 x) (hu : ContDiffOn ℝ 1 u (movingEndsDomain c)) (hv : ContDiff ℝ 1 v)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) (movingEndsDomain c))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - g k) (movingEndsDomain c))
    (hg : ∀ᶠ k in l, g k ∘ movingEndChart c a e =
      fun ζ ↦ preglue x (u ∘ movingEndChart c a e) v (R k) (ζ - (R k, 0)))
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ movingEndChart c a e) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ movingEndChart c a e) (z + (2 * R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ movingEndChart c a e) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a e) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a e) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
          C * exp (-(κ * (s - 2 * R k)))) :
    Tendsto (fun k ↦ eLpNorm ({z | 2 < movingEndCoord c a e z}.indicator
      (orthonormalJet (movingEndsWeight c) (w k - g k))) p
      (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set φ := movingEndChart c a e
  have hφd : ContDiff ℝ 1 φ := contDiff_movingEndChart c a e
  have hφU (ζ : ℝ × ℝ) (hζ : 1 < ζ.1) : φ ζ ∈ movingEndsDomain c :=
    movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hζ
  have hdφ {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f (movingEndsDomain c)) (ζ : ℝ × ℝ)
      (hζ : 2 < ζ.1) : DifferentiableAt ℝ (f ∘ φ) ζ :=
    ((hf.contDiffAt ((isOpen_movingEndsDomain c).mem_nhds (hφU ζ (by linarith)))).differentiableAt
      one_ne_zero).comp ζ (hφd.differentiable one_ne_zero ζ)
  -- Read in the end chart, the differences are `w_k` minus the translated pre-glued cylinders.
  have he : ∀ᶠ k in l, (w k - g k) ∘ φ =
      (w k ∘ φ) - fun ζ ↦ preglue x (u ∘ φ) v (R k) (ζ - (R k, 0)) :=
    hg.mono fun k hk ↦ by rw [Pi.sub_comp, hk]
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | 2 < ζ.1}.indicator
      (jet ((w k - g k) ∘ φ))) stripMeasure :=
    hfc.mono fun k hk ↦ aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (hk.comp hφd.contDiffOn fun ζ (hζ : 2 < ζ.1) ↦ hφU ζ (by linarith))
  have hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | 2 < ζ.1}.indicator
      (jet ((w k - g k) ∘ φ))) p stripMeasure) l (𝓝 0) :=
    (tendsto_eLpNorm_indicator_jet_sub_preglue p hp₀ hκ zero_le_two hR
      (hx.differentiable one_ne_zero) (fun ζ hζ ↦ hdφ hu ζ hζ)
      (hv.differentiable one_ne_zero) (fun k ζ hζ ↦ hdφ (hw k) ζ hζ)
      (hfφ.congr (he.mono fun k hk ↦ by rw [hk]))
      (fun T ε hε ↦ eventually_forall_norm_comp_sub_add_norm_fderiv_comp_sub_le
        (isOpen_movingEndsDomain c) (fun k ↦ (hw k).differentiableOn one_ne_zero)
        (hu.differentiableOn one_ne_zero) hφd hwu hdwu (isCompact_Icc.prod isCompact_Icc)
        (fun ζ hζ ↦ hφU ζ (by linarith [hζ.1.1])) hε)
      hwv hdwv hux hvx hvxp hwx hwxp).congr' (he.mono fun k hk ↦ by simp only [hk])
  exact tendsto_eLpNorm_indicator_orthonormalJet_of_movingEndChart ha hsep hout e hp le_rfl hfc
    hlim

/-- **The core and the ends together.** If the differences `w_k - g_k` are `C¹` on `U`, the maps
`g_k` are eventually `u` near the truncation `Σ₂`, and beyond the height `2` of every end the `Lᵖ`
norms of the orthonormal jets of `w_k - g_k` tend to zero, then these jets eventually lie in
`Lᵖ(U, ρ ds dt)` and their norms tend to zero. -/
private theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_movingEnds
    (ha : ∀ i, a i ≠ 0) {β : Type*} {l : Filter β} {u : ℝ × ℝ → V} {w g : β → ℝ × ℝ → V}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) (movingEndsDomain c))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - g k) (movingEndsDomain c))
    (hcore : ∀ᶠ k in l, ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a 2,
      g k =ᶠ[𝓝 z] u)
    (hend : ∀ e, Tendsto (fun k ↦ eLpNorm ({z | 2 < movingEndCoord c a e z}.indicator
      (orthonormalJet (movingEndsWeight c) (w k - g k))) p
      (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0)) :
    (∀ᶠ k in l, MemLp (orthonormalJet (movingEndsWeight c) (w k - g k)) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet (movingEndsWeight c) (w k - g k)) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  set μ := areaMeasure (movingEndsDomain c) (movingEndsWeight c)
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set F : β → ℝ × ℝ → V × V × V := fun k ↦ orthonormalJet (movingEndsWeight c) (w k - g k)
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ := hfc.mono fun k hk ↦
    ConformalSobolev.aestronglyMeasurable_orthonormalJet (isWeight_movingEndsWeight c) hk
  -- On the core the norms tend to zero by uniform convergence; the core and the ends cover `U`.
  have hsum : Tendsto (fun k ↦ eLpNorm
      ((Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a 2).indicator (F k)) p μ +
        ∑ e, eLpNorm ({z | 2 < movingEndCoord c a e z}.indicator (F k)) p μ) l (𝓝 0) := by
    simpa using ((isWeight_movingEndsWeight c).tendsto_eLpNorm_indicator_orthonormalJet_sub
      (isCompact_preimage_puncturedSphereTruncation c a 2)
      (preimage_puncturedSphereTruncation_subset ha 2) p hu hw hFm hwu hdwu hcore).add
      (tendsto_finsetSum Finset.univ fun e _ ↦ hend e)
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le)
      (.of_forall fun k ↦ eLpNorm_le_indicator_puncturedSphereTruncation_add_sum ha (F k)
        zero_le_two)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

/-- **Near a sphere with moving input ends broken at its output end, the orthonormal jets of
`w_k - w_{R_k}` tend to zero in `Lᵖ(U, ρ ds dt)`.** Let the discs `|w - c i| < |a i| / 2` of the
input ends, of nonzero scales, be pairwise disjoint and lie in the disc `|w| ≤ 2 exp (2π)`. Let `u`
be a map `C¹` on the plane `U` minus the centers, converging exponentially in `C¹` along the output
end, read in its chart `φ'_∞`, to the loop `x`, and read in the chart of every input end `i`, to a
loop `y i`. Let `v` be a `C¹` cylinder of period one in `t`, converging exponentially to `x` as
`s → -∞` and to a loop `x₊` as `s → ∞`. Let `w_k` be maps `C¹` on `U` and `R_k → ∞` gluing
parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on `U`, and read in `φ'_∞`, the
  translates `w_k(φ'_∞(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `φ'_∞`, `w_k` is within
  `C e^{-κ (R_k - |s - R_k|)}` of the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `φ'_∞`, `w_k` is within `C e^{-κ (s - 2R_k)}` of
  the stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in the chart of every input end
  `i`, within `C e^{-κ s}` of that over `y i` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the maps `w_{R_k} = preglueEnd ∞ x u v R_k` pre-glued at the output end,
eventually lie in `Lᵖ(U, ρ ds dt)` for the cylindrical weight `ρ` of the sphere, and their `Lᵖ`
norms tend to zero. All bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd_of_movingEnds
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {β : Type*} {l : Filter β}
    {x xp : ℝ → V} {y : ι → ℝ → V} {u v : ℝ × ℝ → V} {w : β → ℝ × ℝ → V} {R : β → ℝ}
    {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
  -- Once `R_k ≥ 1`, the differences are `C¹` on `U`.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueEnd inf x u v (R k))
      (movingEndsDomain c) := (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
    (hw k).sub (contDiffOn_preglueEnd_inf hx hxp hv hvp hk (isOpen_movingEndsDomain c) hu)
  -- Below the height `2` of the output end the pre-glued map is `u` once `R_k > 3`.
  have hbelow : ∀ᶠ k in l, ∀ z : ℝ × ℝ, movingEndCoord c a none z ≤ 2 →
      preglueEnd inf x u v (R k) =ᶠ[𝓝 z] u :=
    (hR.eventually (eventually_gt_atTop 3)).mono fun k hk z hz ↦
      preglueEnd_inf_eventuallyEq_of_lt (by linarith)
        (by rw [movingEndCoord_none] at hz; linarith)
  refine eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_movingEnds ha hu hw hwu hdwu
    hfc (hbelow.mono fun k hk z hz ↦
      hk z (((mem_preimage_puncturedSphereTruncation_iff ha zero_le_two).1 hz).2 none))
    fun e ↦ ?_
  cases e with
  | none =>
    rw [← movingEndChart_none c a] at hwv hdwv hux hwx hwxp
    refine tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_movingEndChart_eq ha hsep hout none
      hp hκ hR hx hu hv hw hwu hdwu hfc ((hR.eventually (eventually_ge_atTop 1)).mono
        fun k hk ↦ ?_) hwv hdwv hux hvx hvxp hwx hwxp
    rw [movingEndChart_none]
    exact preglueEnd_comp_positiveEndChart hxp hvp hk
  | some i =>
    -- Beyond the height `1` of an input end, the coordinate of the output end is at most `1`.
    exact tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_movingEndChart ha hsep hout
      (some i) hp hκ le_rfl hu hw hfc (hbelow.mono fun k hk z _ hz ↦ hk z
        ((movingEndCoord_le_one_of_ne hsep hout (Option.some_ne_none i) (by linarith)).trans
          one_le_two)) hwu hdwu (huy i) (hwy i)

/-- **Near a sphere with moving input ends broken at an input end, the orthonormal jets of
`w_k - w_{R_k}` tend to zero in `Lᵖ(U, ρ ds dt)`.** Let the discs `|w - c i| < |a i| / 2` of the
input ends, of nonzero scales, be pairwise disjoint and lie in the disc `|w| ≤ 2 exp (2π)`, and let
`i₀` be an input end, with chart `ψ = movingEndChart c a (some i₀)`. Let `u` be a map `C¹` on the
plane `U` minus the centers, converging exponentially in `C¹` along the end `i₀`, read in `ψ`, to
the loop `x`, and read in the chart of every other end `e`, to a loop `y e`. Let `v` be a `C¹`
cylinder of period one in `t`, converging exponentially to `x` as `s → -∞` and to a loop `x₊` as
`s → ∞`. Let `w_k` be maps `C¹` on `U` and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on `U`, and read in `ψ`, the
  translates `w_k(ψ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `ψ`, `w_k` is within `C e^{-κ (R_k - |s - R_k|)}` of
  the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the ends are exponentially thin**: read in `ψ`, `w_k` is within `C e^{-κ (s - 2R_k)}` of the
  stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`, and read in the chart of every other end `e`,
  within `C e^{-κ s}` of that over `y e` for `s ≥ T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the maps `w_{R_k} = preglueAffineEnd (c i₀) (a i₀) 0 x u v R_k` pre-glued at
the input end `i₀`, eventually lie in `Lᵖ(U, ρ ds dt)` for the cylindrical weight `ρ` of the
sphere, and their `Lᵖ` norms tend to zero. All bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (i₀ : ι) {β : Type*} {l : Filter β}
    {x xp : ℝ → V} {y : Option ι → ℝ → V} {u v : ℝ × ℝ → V} {w : β → ℝ × ℝ → V} {R : β → ℝ}
    {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k) (movingEndsDomain c))
    (hwu : TendstoLocallyUniformlyOn w u l (movingEndsDomain c))
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      (movingEndsDomain c))
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ movingEndChart c a (some i₀)) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ movingEndChart c a (some i₀)) (z + (2 * R k, 0)))
      (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart c a (some i₀)) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a (some i₀)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (huy : ∀ e ≠ some i₀, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart c a e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a (some i₀)) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a (some i₀)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a (some i₀)) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a (some i₀)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - 2 * R k))))
    (hwy : ∀ e ≠ some i₀, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ movingEndChart c a e) (s, t) - y e t‖ +
        ‖fderiv ℝ (w k ∘ movingEndChart c a e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet (movingEndsWeight c)
        (w k - preglueAffineEnd (c i₀) (a i₀) zero x u v (R k))) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet (movingEndsWeight c)
        (w k - preglueAffineEnd (c i₀) (a i₀) zero x u v (R k))) p
        (areaMeasure (movingEndsDomain c) (movingEndsWeight c))) l (𝓝 0) := by
  -- The plane minus the centers avoids the center `c i₀ = c i₀ + a i₀ e₀` of the moved end.
  have hcen (z : ℝ × ℝ) (hz : z ∈ movingEndsDomain c) :
      Complex.equivRealProdCLM.symm z ≠ c i₀ + a i₀ * zero.endCenter := by
    rw [endCenter_zero, mul_zero, add_zero]
    exact hz i₀
  -- Once `R_k ≥ 1`, the differences are `C¹` on `U`.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueAffineEnd (c i₀) (a i₀) zero x u v (R k))
      (movingEndsDomain c) := (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
    (hw k).sub (contDiffOn_preglueAffineEnd (ha i₀) hx hxp hv hvp hk (isOpen_movingEndsDomain c)
      hcen hu)
  -- Below the height `2` of the end `i₀` the pre-glued map is `u` once `R_k > 3`.
  have hbelow : ∀ᶠ k in l, ∀ z ∈ movingEndsDomain c, movingEndCoord c a (some i₀) z ≤ 2 →
      preglueAffineEnd (c i₀) (a i₀) zero x u v (R k) =ᶠ[𝓝 z] u :=
    (hR.eventually (eventually_gt_atTop 3)).mono fun k hk z hzU hz ↦
      preglueAffineEnd_eventuallyEq_of_lt (ha i₀) (hcen z hzU)
        (by rw [movingEndCoord_some_eq_fst_positiveEndCoord] at hz; linarith)
  refine eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_movingEnds ha hu hw hwu hdwu
    hfc (hbelow.mono fun k hk z hz ↦
      have hz' := (mem_preimage_puncturedSphereTruncation_iff ha zero_le_two).1 hz
      hk z hz'.1 (hz'.2 (some i₀)))
    fun e ↦ ?_
  by_cases he : e = some i₀
  · subst he
    -- Read in the chart of the end `i₀`, the pre-glued map is the translated pre-glued cylinder.
    refine tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_movingEndChart_eq ha hsep hout
      (some i₀) hp hκ hR hx hu hv hw hwu hdwu hfc ((hR.eventually (eventually_ge_atTop 1)).mono
        fun k hk ↦ ?_) hwv hdwv hux hvx hvxp hwx hwxp
    rw [movingEndChart_some, ← realChart_add_mul_comp_positiveEndChart_zero]
    exact preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart (ha i₀) hxp hvp hk
  · -- Beyond the height `1` of another end, the coordinate of the end `i₀` is at most `1`.
    exact tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq_movingEndChart ha hsep hout
      e hp hκ le_rfl hu hw hfc (hbelow.mono fun k hk z hzU hz ↦ hk z hzU
        ((movingEndCoord_le_one_of_ne hsep hout he (by linarith)).trans one_le_two)) hwu hdwu
      (huy e he) (hwy e he)

end TauCeti.Floer
