/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.BallAverage
public import Mathlib.MeasureTheory.Function.UnifTight
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# The Fréchet--Kolmogorov compactness criterion in `Lᵖ`

The **Fréchet--Kolmogorov** (or Kolmogorov--Riesz) theorem is the `Lᵖ` analogue of
Arzelà--Ascoli: it identifies the sets of `Lᵖ` functions that are relatively compact. This file
proves its sufficiency direction, for `1 ≤ p < ∞` and functions on a proper normed additive group
`E` carrying an additive Haar measure, with values in a finite-dimensional real normed space. A
family `S` of `Lᵖ` functions is totally bounded as soon as

* it is **bounded** in `Lᵖ`;
* its **translation increments are uniformly small**: for every `ε > 0` there is a `δ > 0` with
  `‖f(· + h) - f‖_p ≤ ε` for every `f ∈ S` and every `‖h‖ < δ`;
* it is **uniformly tight** in the sense of `MeasureTheory.UnifTight`.

Neither of the last two hypotheses can be dropped. On `ℝ`, the concentrating family
`n ^ (1/p) 1_{[0, 1/n]}` is bounded and tight but has translation increments of size of order one
at every scale, and the escaping family `f(· - n)` of translates of a single nonzero `f` is
bounded and has a translation-invariant modulus but is not tight; neither is totally bounded. The
`Lᵖ` bound is carried explicitly, as in the classical statements.

The tightness hypothesis is automatic for a family vanishing almost everywhere off a fixed bounded
set, which is the form
`TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl` records. This is the form
that Rellich--Kondrachov for `W^{1,p}_0(Ω)` consumes: extending by zero makes a function vanish off
`Ω`, and its translation increments are controlled by `‖h‖ ‖∇u‖_p` through
`TauCeti.W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient`. The corresponding theorem for
`W^{1,p}(Ω)` additionally needs an extension operator and boundary regularity. For `C¹`
functions the translation increments are controlled in the same way by the `Lᵖ` norm of the
derivative (`ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`), so `C¹` functions vanishing
off a fixed bounded set with uniformly bounded values and derivatives in `Lᵖ` form a totally
bounded family (`TauCeti.totallyBounded_of_contDiff_of_eLpNorm_fderiv_le`). In particular, if a
cutoff `χ` vanishing off a bounded set has `‖χ u‖_p` and `‖D(χ u)‖_p` controlled by a gauge `J u`
for every `C¹` function `u`, the cut-offs of the `u` with `J u ≤ 1` are totally bounded
(`TauCeti.totallyBounded_setOf_ae_eq_smul`); this is the interior step of Rellich's theorem.

## The proof

The two halves of the argument are already available. Smoothing is done by the **ball average**
`TauCeti.ballAverage`, whose four estimates are in
`TauCeti/MeasureTheory/Function/Lp/BallAverage.lean`: at a fixed scale `r` the ball averages of
the family are uniformly bounded (`TauCeti.enorm_ballAverage_le`), uniformly equicontinuous
(`TauCeti.enorm_ballAverage_add_sub_ballAverage_le`, packaged for a family as
`TauCeti.uniformEquicontinuous_ballAverage`) and, once `r` is smaller than the translation modulus
of the family at `ε`, uniformly within `ε` of the family itself
(`TauCeti.eLpNorm_ballAverage_sub_le`). The finite uniform approximation of that smoothed
family is supplied by `EquicontinuousOn.exists_finite_approx_of_isCompact` on a large compact
closed ball `K`.

Putting the two together, `‖f - f'‖_p` for `f'` the chosen approximant is split as the `Lᵖ`
seminorm over `K` plus the one over its complement. Off `K` tightness bounds each of `f` and `f'`
separately; on `K` the difference is compared with the difference of the two ball averages, which
is uniformly at most `η` there, and `μ K ^ (1/p) η` is made small by the choice of `η`.

## Main declarations

* `TauCeti.totallyBounded_of_comp_add_sub_of_unifTight`,
  `TauCeti.isCompact_closure_of_comp_add_sub_of_unifTight`: the Fréchet--Kolmogorov criterion, in
  totally bounded and in relatively compact form.
* `TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`,
  `TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`: the criterion for a
  family vanishing almost everywhere off a fixed bounded set, in totally bounded and in relatively
  compact form.
* `TauCeti.totallyBounded_of_contDiff_of_eLpNorm_fderiv_le`: the criterion for a family of `C¹`
  functions vanishing off a fixed bounded set, with `Lᵖ` bounds on the functions and their
  derivatives, whose translation increments are controlled by
  `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`.
* `TauCeti.totallyBounded_ballAverage_of_lintegral_le`: at a fixed scale, the ball averages of a
  family bounded in `L¹` and vanishing off a fixed bounded set are totally bounded in `L¹`.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Theorem 4.26 and Corollary 4.27; H. Hanche-Olsen, H. Holden,
*The Kolmogorov--Riesz compactness theorem*, Expo. Math. 28 (2010).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal symmDiff

section LpApproximation

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {mu : Measure α} {p : ℝ≥0∞}

/-- The comparison estimate used internally below: `f` and `f'` are approximated in `Lᵖ` by
`A` and `A'`, the approximants are uniformly close on `K`, and the original functions have small
`Lᵖ` tails off `K`. -/
private theorem eLpNorm_sub_le_of_approx_of_dist_bdd_on {K : Set α}
    (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hK : MeasurableSet K) {f f' A A' : α → F} {η : ℝ}
    (hA : AEStronglyMeasurable A mu) (hA' : AEStronglyMeasurable A' mu)
    (hη : 0 ≤ η) (hmid : ∀ x ∈ K, dist (A x) (A' x) ≤ η) :
    eLpNorm (f - f') p mu ≤
      eLpNorm (A - f) p mu +
        (ENNReal.ofReal η * mu K ^ (1 / p.toReal) + eLpNorm (A' - f') p mu) +
        (eLpNorm (Kᶜ.indicator f) p mu + eLpNorm (Kᶜ.indicator f') p mu) := by
  have hsplit : (f - f' : α → F) = K.indicator (f - f') + Kᶜ.indicator (f - f') :=
    (Set.indicator_self_add_compl K _).symm
  have htail_sub : eLpNorm (Kᶜ.indicator (f - f')) p mu ≤
      eLpNorm (Kᶜ.indicator f) p mu + eLpNorm (Kᶜ.indicator f') p mu := by
    rw [Set.indicator_sub']
    exact eLpNorm_sub_le hp
  have hnear : eLpNorm (K.indicator (f - f')) p mu ≤
      eLpNorm (A - f) p mu +
        (ENNReal.ofReal η * mu K ^ (1 / p.toReal) + eLpNorm (A' - f') p mu) := by
    have hdecomp : K.indicator (f - f' : α → F) =
        K.indicator (f - A) + (K.indicator (A - A') + K.indicator (A' - f')) := by
      rw [← Set.indicator_add', ← Set.indicator_add']
      congr 1
      abel
    rw [hdecomp]
    refine (eLpNorm_add_le hp).trans ?_
    refine add_le_add ?_ ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
    · refine (eLpNorm_indicator_le _ hK.nullMeasurableSet).trans ?_
      rw [← neg_sub A f, eLpNorm_neg]
    · exact eLpNorm_indicator_sub_le_of_dist_bdd mu hp' hK.nullMeasurableSet hη
        ((hA.sub hA').indicator hK) hmid
    · exact eLpNorm_indicator_le _ hK.nullMeasurableSet
  calc
    eLpNorm (f - f') p mu
        ≤ eLpNorm (K.indicator (f - f')) p mu + eLpNorm (Kᶜ.indicator (f - f')) p mu := by
          conv_lhs => rw [hsplit]
          exact eLpNorm_add_le hp
    _ ≤ eLpNorm (A - f) p mu +
          (ENNReal.ofReal η * mu K ^ (1 / p.toReal) + eLpNorm (A' - f') p mu) +
          (eLpNorm (Kᶜ.indicator f) p mu + eLpNorm (Kᶜ.indicator f') p mu) :=
      add_le_add hnear htail_sub

/-- A small tail off `s`, a small approximation error, and a uniformly bounded approximant give a
small tail off `K` when `s \ K` has sufficiently small measure. -/
private theorem eLpNorm_indicator_compl_le_of_approx_of_bound
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {K s : Set α} (hK : MeasurableSet K)
    (hs : MeasurableSet s) {f A : α → F} (hf : AEStronglyMeasurable f mu)
    (hA : AEStronglyMeasurable A mu) {B ε : ℝ≥0∞} (hBt : B ≠ ∞)
    (htail : eLpNorm (sᶜ.indicator f) p mu ≤ ε) (happrox : eLpNorm (A - f) p mu ≤ ε)
    (hbound : ∀ x, A x ∈ closedBall (0 : F) B.toReal)
    (hsmall : B * mu (s ∩ Kᶜ) ^ (1 / p.toReal) ≤ ε) :
    eLpNorm (Kᶜ.indicator f) p mu ≤ ε + ε + ε := by
  have hsplit : Kᶜ.indicator f =
      (Kᶜ ∩ sᶜ).indicator f + (Kᶜ ∩ s).indicator f := by
    ext x
    by_cases hxK : x ∈ K <;> by_cases hxs : x ∈ s <;> simp [hxK, hxs]
  rw [hsplit]
  refine (eLpNorm_add_le hp).trans ?_
  have hmeas : AEStronglyMeasurable ((Kᶜ ∩ sᶜ).indicator f) mu :=
    hf.indicator (hK.compl.inter hs.compl)
  have hfirst : eLpNorm ((Kᶜ ∩ sᶜ).indicator f) p mu ≤ ε :=
    (eLpNorm_mono_eNorm hmeas fun x =>
      eNorm_indicator_le_of_subset inter_subset_right _ x).trans htail
  have hsecond : eLpNorm ((Kᶜ ∩ s).indicator f) p mu ≤ ε + ε := by
    have hsplit' : (Kᶜ ∩ s).indicator f =
        (Kᶜ ∩ s).indicator (f - A) + (Kᶜ ∩ s).indicator A := by
      rw [← Set.indicator_add']
      congr 1
      abel
    rw [hsplit']
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_indicator_le _ (hK.compl.inter hs).nullMeasurableSet).trans ?_
      rw [← neg_sub A f, eLpNorm_neg]
      exact happrox
    · have hA' : eLpNorm ((Kᶜ ∩ s).indicator A) p mu ≤
          B * mu (s ∩ Kᶜ) ^ (1 / p.toReal) := by
        have hbound' := eLpNorm_indicator_sub_le_of_dist_bdd (p := p) mu hp'
          (hK.compl.inter hs).nullMeasurableSet ENNReal.toReal_nonneg
          (c := B.toReal) (f := A) (g := 0)
          (by simpa using hA.indicator (hK.compl.inter hs)) (fun x _ => by
            simpa only [mem_closedBall, Pi.zero_apply, dist_zero_right, dist_comm] using hbound x)
        simpa only [Pi.zero_apply, sub_zero, ENNReal.ofReal_toReal hBt, inter_comm] using hbound'
      exact hA'.trans hsmall
  calc
    eLpNorm ((Kᶜ ∩ sᶜ).indicator f) p mu +
        eLpNorm ((Kᶜ ∩ s).indicator f) p mu ≤ ε + (ε + ε) :=
      add_le_add hfirst hsecond
    _ = ε + ε + ε := by ac_rfl

end LpApproximation

section FrechetKolmogorov

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The tail radius in the Fréchet--Kolmogorov argument: if the family has uniformly small
smoothing error `hsmooth` at scale `r`, uniformly bounded ball averages `hgB`, and a set `s` of
finite measure carrying all but `ε₁` of each member, then outside a large enough closed ball
every member has `Lᵖ` tail at most `ε₁ + ε₁ + ε₁`. -/
private theorem exists_closedBall_tail_le (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)} {r : ℝ} {ε₁ B : ℝ≥0∞} (hε₁ : 0 < ε₁) (hB : B ≠ ∞)
    {s : Set E} (hmeasS : MeasurableSet s) (hmuS : mu s < ∞)
    (htailS : ∀ i : S, eLpNorm (sᶜ.indicator ⇑(i : Lp F p mu)) p mu ≤ ε₁)
    (hsmooth : ∀ g ∈ S, eLpNorm (ballAverage mu r ⇑g - ⇑g) p mu ≤ ε₁)
    (hgB : ∀ i : S, ∀ x : E,
      ballAverage mu r ⇑(i : Lp F p mu) x ∈ closedBall (0 : F) B.toReal) :
    ∃ R : ℝ, ∀ f ∈ S, eLpNorm ((closedBall (0 : E) R)ᶜ.indicator ⇑f) p mu ≤ ε₁ + ε₁ + ε₁ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  -- A finite-measure tightness set has arbitrarily small intersection with the complement of a
  -- sufficiently large closed ball.
  let _ : IsFiniteMeasure (mu.restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hmuS⟩
  have hmeasure :
      Tendsto (fun R : ℝ => mu (s ∩ (closedBall (0 : E) R)ᶜ)) atTop (𝓝 0) := by
    have h := tendsto_measure_compl_closedBall_of_isTightMeasureSet
      (S := {mu.restrict s}) isTightMeasureSet_singleton (0 : E)
    simpa only [iSup_singleton, Measure.restrict_apply measurableSet_closedBall.compl,
      inter_comm] using h
  have hsmall : Tendsto
      (fun R : ℝ => B * mu (s ∩ (closedBall (0 : E) R)ᶜ) ^ (1 / p.toReal))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hB (by positivity)).comp hmeasure
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hsmall).2 ε₁ hε₁).exists
  refine ⟨R, fun f hf => ?_⟩
  exact eLpNorm_indicator_compl_le_of_approx_of_bound hp hp' measurableSet_closedBall hmeasS
    (Lp.aestronglyMeasurable f)
    ((continuous_ballAverage hp hp' (Lp.memLp f)).aestronglyMeasurable) hB
    (htailS ⟨f, hf⟩) (hsmooth f hf) (hgB ⟨f, hf⟩) hR.le

omit [Fact (1 ≤ p)] in
/-- The final comparison in the Fréchet--Kolmogorov argument: two functions whose ball averages
are `η`-close on `K`, with small smoothing errors and small tails off `K`, are `ε`-close in `Lᵖ`. -/
private theorem dist_lt_of_ballAverage_close_on (hp : 1 ≤ p) (hp' : p ≠ ∞) {K : Set E}
    (hK : MeasurableSet K) {r ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    {f f' : Lp F p mu}
    (hsf : eLpNorm (ballAverage mu r ⇑f - ⇑f) p mu ≤ ENNReal.ofReal (ε / 16))
    (hsf' : eLpNorm (ballAverage mu r ⇑f' - ⇑f') p mu ≤ ENNReal.ofReal (ε / 16))
    (htf : eLpNorm (Kᶜ.indicator ⇑f) p mu ≤
      ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16))
    (htf' : eLpNorm (Kᶜ.indicator ⇑f') p mu ≤
      ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16))
    (hWη : ENNReal.ofReal η * mu K ^ (1 / p.toReal) ≤ ENNReal.ofReal (ε / 4))
    (hmid : ∀ x ∈ K, dist (ballAverage mu r ⇑f x) (ballAverage mu r ⇑f' x) ≤ η) :
    dist f f' < ε := by
  have hAm : AEStronglyMeasurable (ballAverage mu r ⇑f) mu :=
    (continuous_ballAverage hp hp' (Lp.memLp f)).aestronglyMeasurable
  have hA'm : AEStronglyMeasurable (ballAverage mu r ⇑f') mu :=
    (continuous_ballAverage hp hp' (Lp.memLp f')).aestronglyMeasurable
  have hmain : eLpNorm (⇑f - ⇑f') p mu ≤ ENNReal.ofReal (3 * ε / 4) := by
    calc eLpNorm (⇑f - ⇑f') p mu
        ≤ eLpNorm (ballAverage mu r ⇑f - ⇑f) p mu +
            (ENNReal.ofReal η * mu K ^ (1 / p.toReal) +
              eLpNorm (ballAverage mu r ⇑f' - ⇑f') p mu) +
            (eLpNorm (Kᶜ.indicator ⇑f) p mu + eLpNorm (Kᶜ.indicator ⇑f') p mu) :=
          eLpNorm_sub_le_of_approx_of_dist_bdd_on hp hp' hK hAm hA'm hη hmid
      _ ≤ ENNReal.ofReal (ε / 16) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 16)) +
            ((ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16)) +
              (ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16))) :=
          add_le_add (add_le_add hsf (add_le_add hWη hsf')) (add_le_add htf htf')
      _ = ENNReal.ofReal (3 * ε / 4) := by
          simp (disch := positivity) only [← ENNReal.ofReal_add]
          congr 1
          ring
  rw [Lp.dist_def]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  linarith

/-- **The Fréchet--Kolmogorov compactness criterion.** For `1 ≤ p < ∞`, a family `S` of `Lᵖ`
functions is totally bounded as soon as it is bounded in `Lᵖ`, its translation increments are
uniformly small in `Lᵖ`, and it is uniformly tight in the sense of `MeasureTheory.UnifTight`.

Dropping either of the last two hypotheses breaks the conclusion: on `ℝ` the concentrating family
`n ^ (1/p) 1_{[0, 1/n]}` satisfies all but the smallness of translations, and the escaping family
`f(· - n)` of translates of a single nonzero `f` satisfies all but tightness, and neither is
totally bounded. -/
theorem totallyBounded_of_comp_add_sub_of_unifTight (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)} {M : ℝ≥0∞} (hM : M ≠ ∞) (hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ M)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p mu ≤ ε)
    (htight : UnifTight (fun i : S => ⇑(i : Lp F p mu)) p mu) :
    TotallyBounded S := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hε₁ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 16) := ENNReal.ofReal_pos.2 (by linarith)
  set ε₁ : ℝ≥0∞ := ENNReal.ofReal (ε / 16)
  obtain ⟨r, hr, hrS⟩ := htrans ε₁ hε₁
  obtain ⟨s, hmeasS, hmuS, htailS⟩ := htight.exists_measurableSet_indicator hε₁.ne'
  set V : ℝ≥0∞ := mu (ball (0 : E) r)
  -- The uniform `L^∞` bound on the ball averages of the family.
  set Bₑ : ℝ≥0∞ := V ^ (-(p.toReal)⁻¹) * M
  have hV0 : V ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hBₑt : Bₑ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hV0 hVt) hM
  have hgB : ∀ i : S, ∀ x : E,
      ballAverage mu r ⇑(i : Lp F p mu) x ∈ closedBall (0 : F) Bₑ.toReal := fun i x => by
    rw [mem_closedBall, dist_zero_right]
    have h := (enorm_ballAverage_le (r := r) hp x).trans
      (mul_le_mul' le_rfl (hbdd _ i.property))
    simpa [Bₑ, V] using ENNReal.toReal_mono hBₑt h
  -- The uniform equicontinuity of the ball averages, at the fixed scale `r`.
  have hequi : UniformEquicontinuous fun i : S => ballAverage mu r ⇑(i : Lp F p mu) :=
    uniformEquicontinuous_ballAverage hp (fun i => Lp.memLp (i : Lp F p mu))
      fun c hc => by
        obtain ⟨δ, hδ, hδS⟩ := htrans c hc
        exact ⟨δ, hδ, fun i => hδS _ i.property⟩
  have hsmooth : ∀ g ∈ S, eLpNorm (ballAverage mu r ⇑g - ⇑g) p mu ≤ ε₁ := by
    intro g hg
    exact eLpNorm_ballAverage_sub_le hp hp' (Lp.memLp g) hr
      (fun e he => hrS g hg e (by simpa [dist_eq_norm] using he))
  obtain ⟨R, hRS⟩ := exists_closedBall_tail_le hp hp' hε₁ hBₑt hmeasS hmuS htailS hsmooth hgB
  set K : Set E := closedBall (0 : E) R
  -- The scale of the uniform approximation on `K`, calibrated by the measure of `K`.
  have hWt : mu K ^ (1 / p.toReal) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne).ne
  obtain ⟨η, hη, hWη⟩ : ∃ η : ℝ, 0 < η ∧
      ENNReal.ofReal η * mu K ^ (1 / p.toReal) ≤ ENNReal.ofReal (ε / 4) := by
    obtain ⟨η, hη, hmul⟩ := ENNReal.exists_nnreal_pos_mul_lt hWt
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ε / 4)).ne'
    exact ⟨η, NNReal.coe_pos.mpr hη, by rw [ENNReal.ofReal_coe_nnreal]; exact hmul.le⟩
  -- Arzelà--Ascoli supplies a finite uniform net for the restricted ball averages.
  obtain ⟨t, htfin, ht⟩ :=
    (hequi.equicontinuous.equicontinuousOn K).exists_finite_approx_of_isCompact
      (isCompact_closedBall (0 : E) R)
      (fun x _ ↦ (isCompact_closedBall (0 : F) Bₑ.toReal).totallyBounded.subset
        (range_subset_iff.mpr fun i ↦ hgB i x))
      (dist_mem_uniformity hη)
  refine ⟨Subtype.val '' t, htfin.image (fun i : S => (i : Lp F p mu)), fun f hf => ?_⟩
  obtain ⟨j, hjt, hmid⟩ := ht ⟨f, hf⟩
  refine mem_iUnion₂.2 ⟨(j : Lp F p mu), ⟨j, hjt, rfl⟩, ?_⟩
  exact dist_lt_of_ballAverage_close_on hp hp' measurableSet_closedBall hε hη.le
    (hsmooth f hf) (hsmooth _ j.property) (hRS f hf) (hRS _ j.property) hWη fun x hx ↦
        (hmid x hx).le

/-- **Relative compactness in `Lᵖ` under the Fréchet--Kolmogorov hypotheses**: the closure of an
`Lᵖ`-bounded, uniformly tight family whose translation increments are uniformly small in `Lᵖ` is
compact. This is the relative-compactness form of
`TauCeti.totallyBounded_of_comp_add_sub_of_unifTight`. -/
theorem isCompact_closure_of_comp_add_sub_of_unifTight (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)} {M : ℝ≥0∞} (hM : M ≠ ∞) (hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ M)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p mu ≤ ε)
    (htight : UnifTight (fun i : S => ⇑(i : Lp F p mu)) p mu) :
    IsCompact (closure S) :=
  ((totallyBounded_of_comp_add_sub_of_unifTight hp' hM hbdd htrans
    htight).closure).isCompact_of_isClosed isClosed_closure

/-- **The Fréchet--Kolmogorov criterion for a family vanishing almost everywhere off a fixed bounded
set**, the form that Rellich--Kondrachov for `W^{1,p}_0(Ω)` consumes. For such functions the
tightness hypothesis is automatic, so an `Lᵖ`-bounded family whose translation increments are
uniformly small in `Lᵖ` is totally bounded. -/
theorem totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)}
    {s : Set E} (hs : Bornology.IsBounded s) (hsupp : ∀ f ∈ S, ∀ᵐ x ∂mu, x ∉ s → f x = 0)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ M)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p mu ≤ ε) :
    TotallyBounded S := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine totallyBounded_of_comp_add_sub_of_unifTight hp' hM hbdd htrans ?_
  intro ε _
  refine ⟨closedBall (0 : E) R, measure_closedBall_lt_top.ne, fun f => ?_⟩
  have h0 : (closedBall (0 : E) R)ᶜ.indicator ⇑(f : Lp F p mu) =ᵐ[mu] 0 := by
    filter_upwards [hsupp (f : Lp F p mu) f.property] with x hx
    by_cases hxK : x ∈ (closedBall (0 : E) R)ᶜ
    · rw [Set.indicator_of_mem hxK, Pi.zero_apply, hx fun hxs => hxK (hR hxs)]
    · rw [Set.indicator_of_notMem hxK, Pi.zero_apply]
  rw [eLpNorm_congr_ae h0, eLpNorm_zero]
  exact zero_le

/-- **Relative compactness in `Lᵖ` of a family vanishing almost everywhere off a fixed bounded
set** whose translation increments are uniformly small: the closure of such an `Lᵖ`-bounded
family is compact. This is the shape in which a compact embedding theorem is stated. -/
theorem isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)}
    {s : Set E} (hs : Bornology.IsBounded s) (hsupp : ∀ f ∈ S, ∀ᵐ x ∂mu, x ∉ s → f x = 0)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ M)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p mu ≤ ε) :
    IsCompact (closure S) :=
  ((totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl hp' hs hsupp hM hbdd
    htrans).closure).isCompact_of_isClosed isClosed_closure

omit [Fact (1 ≤ p)] in
/-- **Ball averages at a fixed scale are compact on `L¹`.** The ball averages at scale `r` of a
family of integrable functions vanishing almost everywhere off a fixed bounded set, with `L¹`
norms at most `M`, form a totally bounded subset of `L¹`. Their translation increments are
controlled uniformly by `TauCeti.lintegral_enorm_ballAverage_comp_add_sub_le`. -/
theorem totallyBounded_ballAverage_of_lintegral_le {S : Set (E → F)} {s : Set E}
    (hs : Bornology.IsBounded s) (hint : ∀ u ∈ S, Integrable u mu)
    (hsupp : ∀ u ∈ S, ∀ᵐ x ∂mu, x ∉ s → u x = 0) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hbdd : ∀ u ∈ S, ∫⁻ x, ‖u x‖ₑ ∂mu ≤ M) (r : ℝ) :
    TotallyBounded {g : Lp F 1 mu | ∃ u ∈ S, g =ᵐ[mu] ballAverage mu r u} := by
  rcases le_or_gt r 0 with hr | hr
  · -- At a nonpositive scale every ball average vanishes.
    refine (finite_singleton (0 : Lp F 1 mu)).totallyBounded.subset fun g ⟨u, _, hg⟩ => ?_
    rw [ballAverage_eq_zero_of_nonpos hr] at hg
    exact Lp.eq_zero_iff_ae_eq_zero.2 hg
  have hV : (mu (ball (0 : E) r))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (measure_ball_pos mu 0 hr).ne'
  refine totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl ENNReal.one_ne_top
    (hs.thickening (δ := r)) (fun g ⟨u, hu, hg⟩ => ?_) hM (fun g ⟨u, hu, hg⟩ => ?_) fun ε hε => ?_
  · -- A ball average vanishes at the points whose ball misses `s`.
    filter_upwards [hg] with x hx hxs
    rw [hx, ballAverage_apply,
      setAverage_congr_fun measurableSet_ball (g := fun _ => (0 : F)) ?_, average_zero]
    filter_upwards [hsupp u hu] with y hy hyx
    exact hy fun hys => hxs (mem_thickening_iff.2 ⟨y, hys, by rwa [mem_ball, dist_comm] at hyx⟩)
  · rw [eLpNorm_congr_ae hg]
    calc eLpNorm (ballAverage mu r u) 1 mu ≤ eLpNorm u 1 mu :=
          eLpNorm_ballAverage_le le_rfl ENNReal.one_ne_top (hint u hu).aestronglyMeasurable
      _ = ∫⁻ x, ‖u x‖ₑ ∂mu := eLpNorm_one_eq_lintegral_eNorm (hint u hu).aestronglyMeasurable
      _ ≤ M := hbdd u hu
  · -- The relative volume of the symmetric difference of a ball and its translate tends to `0`.
    have hpre (h : E) : (fun x => x + h) ⁻¹' ball (0 : E) r = ball (-h) r := by
      ext x
      simp [mem_ball, dist_eq_norm, sub_neg_eq_add]
    have hsd : Filter.Tendsto (fun h : E => mu (ball (-h) r ∆ ball 0 r)) (𝓝 0) (𝓝 0) := by
      simpa only [hpre] using tendsto_measure_preimage_add_right_symmDiff (mu := mu)
        (s := ball 0 r) measurableSet_ball measure_ball_lt_top.ne
    have hlim : Filter.Tendsto (fun h : E => (mu (ball (0 : E) r))⁻¹ *
        mu (ball (-h) r ∆ ball 0 r) * M) (𝓝 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hsd (Or.inr hV)) (Or.inr hM)
    obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff.1 ((tendsto_order.1 hlim).2 ε hε)
    refine ⟨δ, hδ, fun g ⟨u, hu, hg⟩ h hh => ?_⟩
    have hcomp : (fun x => g (x + h) - g x) =ᵐ[mu]
        fun x => ballAverage mu r u (x + h) - ballAverage mu r u x :=
      ((measurePreserving_add_right mu h).quasiMeasurePreserving.ae_eq_comp hg).sub hg
    have hmeas : AEStronglyMeasurable
        (fun x => ballAverage mu r u (x + h) - ballAverage mu r u x) mu :=
      (((Lp.aestronglyMeasurable g).comp_measurePreserving
        (measurePreserving_add_right mu h)).sub (Lp.aestronglyMeasurable g)).congr hcomp
    rw [eLpNorm_congr_ae hcomp, eLpNorm_one_eq_lintegral_eNorm hmeas]
    refine (lintegral_enorm_ballAverage_comp_add_sub_le (hint u hu) h).trans
      (le_trans ?_ (hδε (by simpa [dist_eq_norm] using hh)).le)
    gcongr
    exact hbdd u hu

/-- **The Fréchet--Kolmogorov criterion for `C¹` functions.** A family of `Lᵖ` functions, each
almost everywhere equal to a `C¹` function vanishing off a fixed bounded set `s`, with the `Lᵖ`
norms of the function and of its derivative at most `M`, is totally bounded. By the translation
estimate `ContDiff.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv`, its translation increments are at
most `‖h‖ M`. -/
theorem totallyBounded_of_contDiff_of_eLpNorm_fderiv_le [NormedSpace ℝ E] (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)} {s : Set E} (hs : Bornology.IsBounded s) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hS : ∀ f ∈ S, ∃ u : E → F, ContDiff ℝ 1 u ∧ (∀ x ∉ s, u x = 0) ∧ eLpNorm u p mu ≤ M ∧
      eLpNorm (fderiv ℝ u) p mu ≤ M ∧ f =ᵐ[mu] u) :
    TotallyBounded S := by
  refine totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl hp' hs ?_ hM ?_ ?_
  · intro f hf
    obtain ⟨u, -, hu, -, -, hfu⟩ := hS f hf
    filter_upwards [hfu] with x hx hxs
    rw [hx, hu x hxs]
  · intro f hf
    obtain ⟨u, -, -, hu, -, hfu⟩ := hS f hf
    rwa [eLpNorm_congr_ae hfu]
  · intro ε hε
    obtain ⟨r, -, hrpos, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hr : 0 < r := ENNReal.ofReal_pos.1 hrpos
    refine ⟨r / (M.toReal + 1), by positivity, fun f hf h hh ↦ ?_⟩
    obtain ⟨u, hu, -, -, hdu, hfu⟩ := hS f hf
    have hae : (fun x ↦ f (x + h) - f x) =ᵐ[mu] fun x ↦ u (x + h) - u x :=
      ((measurePreserving_add_right mu h).quasiMeasurePreserving.ae_eq_comp hfu).sub hfu
    rw [eLpNorm_congr_ae hae]
    calc _ ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ u) p mu :=
          hu.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv Fact.out h
      _ ≤ ENNReal.ofReal ‖h‖ * ENNReal.ofReal M.toReal := by
          rw [ofReal_norm, ENNReal.ofReal_toReal hM]
          gcongr
      _ = ENNReal.ofReal (‖h‖ * M.toReal) := (ENNReal.ofReal_mul (norm_nonneg _)).symm
      _ ≤ ENNReal.ofReal r := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖h‖ * M.toReal ≤ r / (M.toReal + 1) * (M.toReal + 1) := by
                gcongr; linarith
            _ = r := div_mul_cancel₀ _ (by positivity)
      _ ≤ ε := hrε.le

/-- **The Fréchet--Kolmogorov criterion for cut-off `C¹` functions.** Let `χ` vanish off a bounded
set `s`, and let `J` be a gauge on functions such that, for every `C¹` function `u`, the product
`χ u` is `C¹` with `Lᵖ` norm at most `J u` and derivative of `Lᵖ` norm at most `A J u`. Then the
cut-offs `χ u` of the `C¹` functions `u` with `J u ≤ 1` form a totally bounded family. This is the
interior step of Rellich's theorem, with `J u` the `W^{1,p}` norm of `u` on a domain. -/
theorem totallyBounded_setOf_ae_eq_smul [NormedSpace ℝ E] (hp' : p ≠ ∞) {s : Set E}
    (hs : Bornology.IsBounded s) {χ : E → ℝ} (hχs : ∀ x, χ x ≠ 0 → x ∈ s)
    {J : (E → F) → ℝ≥0∞} {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hest : ∀ u : E → F, ContDiff ℝ 1 u → ContDiff ℝ 1 (fun x ↦ χ x • u x) ∧
      eLpNorm (fun x ↦ χ x • u x) p mu ≤ J u ∧
      eLpNorm (fderiv ℝ fun x ↦ χ x • u x) p mu ≤ A * J u) :
    TotallyBounded {f : Lp F p mu |
      ∃ u : E → F, ContDiff ℝ 1 u ∧ J u ≤ 1 ∧ f =ᵐ[mu] fun x ↦ χ x • u x} := by
  refine totallyBounded_of_contDiff_of_eLpNorm_fderiv_le hp' hs (M := 1 ⊔ A) (by finiteness) ?_
  rintro f ⟨u, hu, hu1, hf⟩
  obtain ⟨h₁, h₂, h₃⟩ := hest u hu
  refine ⟨fun x ↦ χ x • u x, h₁, fun x hx ↦ ?_, le_sup_of_le_left (h₂.trans hu1),
    le_sup_of_le_right (h₃.trans ?_), hf⟩
  · by_contra h
    exact hx (hχs x (left_ne_zero_of_smul h))
  · calc A * J u ≤ A * 1 := by gcongr
      _ = A := mul_one A

end FrechetKolmogorov

end TauCeti
