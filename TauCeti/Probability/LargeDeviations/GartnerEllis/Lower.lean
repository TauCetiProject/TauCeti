/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Probability.LargeDeviations.GartnerEllis.Basic
import TauCeti.Topology.Instances.EReal

/-!
# The Gärtner–Ellis lower bound over exposed points

Let `μₙ` be measures on a finite-dimensional real inner product space `E` with
measurable open sets. Suppose that along a filter `a n → ∞` and the normalized log-moments
`(a n)⁻¹ log ∫ exp (a n ⟪t, x⟫) dμₙ(x)` converge in `EReal` to a limit `Λ t` for every `t`.
Assume `Λ 0 ≤ 0`, which holds for probability measures along any nontrivial filter.
A point `y` is an exposed point of the rate `I = legendreRate Λ` with exposing hyperplane `η` when
`y` is the strict maximizer of `x ↦ ⟪η, x⟫ - I x`. The Gärtner–Ellis lower bound states that every
open set `G` satisfies `-inf I ≤ liminf (a n)⁻¹ log μₙ(G)`, where the infimum is over the exposed
points in `G`. This extends Dembo–Zeitouni, Theorem 2.3.6 (b), to arbitrary filters and
dispenses with the interior conditions on zero and the exposing vector.

Along the bottom filter the liminf is `⊤`. Otherwise the effective domain `{t | Λ t < ⊤}` is
convex and contains zero. If an exposing vector `η` lay outside its interior, a separating
normal would give a direction in which the objective cannot decrease, contradicting strict
maximality. Both interior criteria work in seminormed spaces, since any vector of seminorm
zero also gives such a direction and hence must vanish.

The pointwise bound uses an exponential change of measure. Suppose `η` exposes `y` and `Λ η`
is real. The measures with density `exp (a n (⟪η, x⟫ - Λ η))` with respect to `μₙ` have
normalized log-moments with limit
`t ↦ Λ (t + η) - Λ η`, whose Legendre transform vanishes at most at `y`, because `y` is exposed. By
the Gärtner–Ellis upper bound their mass outside a ball `B(y, δ)` with `δ > 0` decays exponentially,
while their total mass has rate `0`, so the ball carries mass of rate `0`. Whenever `a n > 0`,
which holds eventually, the density on the ball is at most
`exp (a n (⟪η, y⟫ + ‖η‖ δ - Λ η))`, and `⟪η, y⟫ - Λ η ≤ I y`.

## Main definitions

* `TauCeti.Probability.IsExposedPoint I y η`: `y` is an exposed point of `I` with exposing
  hyperplane `η`.

## Main results

* `TauCeti.Probability.IsExposedPoint.eq`: an exposing hyperplane exposes at most one point.
* `TauCeti.Probability.isExposedPoint_zero_iff`: `0` exposes exactly the strict minimizers.
* `TauCeti.Probability.IsExposedPoint.mem_interior`: in finite dimension, if the effective domain
  of `Λ` is convex and its closure contains zero, every exposing vector for its Legendre rate
  lies in the interior of the domain.
* `TauCeti.Probability.IsExposedPoint.mem_interior_of_tendsto`: the same interior conclusion
  when the closure contains zero and `Λ` is a pointwise limit of normalized log-moments
  along a nontrivial filter. The measures may have arbitrary total mass.
* `TauCeti.Probability.IsExposedPoint.neg_legendreRate_le_liminf`: the lower bound at one exposed
  point, at an inverse speed `ε → 0` along any filter, for measures of any total mass.
* `TauCeti.Probability.gartnerEllis_lowerBound_of_apply_zero_nonpos`: the Gärtner–Ellis lower
  bound over all exposed points at a speed `a n → ∞` along any filter, assuming `Λ 0 ≤ 0`.
* `TauCeti.Probability.gartnerEllis_lowerBound`: the probability measure case.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Definition 2.3.3 and Theorem 2.3.6 (b), p. 44.
* J. Gärtner, *On large deviations from the invariant measure*, 1977.
* R. S. Ellis, *Large deviations for a general class of random vectors*, 1984.
-/

public section

open Filter Topology MeasureTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

/-! ### Exposed points -/

section ExposedPoint

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {I : E → ℝ≥0∞}
  {y z η : E}

/-- `y` is an **exposed point** of `I` with exposing hyperplane `η`: the function
`x ↦ ⟪η, x⟫ - I x` has `y` as its strict maximizer. -/
def IsExposedPoint (I : E → ℝ≥0∞) (y η : E) : Prop :=
  ∀ x, x ≠ y → (⟪η, x⟫ : EReal) - I x < (⟪η, y⟫ : EReal) - I y

/-- The defining property of an exposed point with exposing hyperplane `η`. -/
theorem isExposedPoint_iff :
    IsExposedPoint I y η ↔ ∀ x, x ≠ y → (⟪η, x⟫ : EReal) - I x < (⟪η, y⟫ : EReal) - I y :=
  Iff.rfl

/-- An exposing hyperplane exposes at most one point. -/
theorem IsExposedPoint.eq (hy : IsExposedPoint I y η) (hz : IsExposedPoint I z η) : y = z := by
  by_contra h
  exact lt_asymm (hy z (Ne.symm h)) (hz y h)

/-- In a nontrivial space, the function `I` is finite at its exposed points. -/
theorem IsExposedPoint.ne_top [Nontrivial E] (hy : IsExposedPoint I y η) : I y ≠ ∞ := fun h ↦ by
  obtain ⟨x, hx⟩ := exists_ne y
  simpa [h] using hy x hx

/-- The zero functional exposes exactly the strict minimizers. -/
theorem isExposedPoint_zero_iff : IsExposedPoint I y 0 ↔ ∀ x, x ≠ y → I y < I x := by
  simp only [isExposedPoint_iff, inner_zero_left, EReal.coe_zero, zero_sub, EReal.neg_lt_neg_iff,
    EReal.coe_ennreal_lt_coe_ennreal_iff]

/-- If `y` is exposed for the Legendre transform of `Λ` by `η`, where `Λ 0 ≤ 0` and `Λ η = c` is
real, then the Legendre transform of the shifted function `t ↦ Λ (t + η) - c` vanishes at no point
other than `y`. -/
private theorem IsExposedPoint.legendreRate_shift_ne_zero {Λ : E → EReal} {c : ℝ} (hΛ0 : Λ 0 ≤ 0)
    (hc : Λ η = c) (hy : IsExposedPoint (legendreRate Λ) y η) {x : E} (hx : x ≠ y) :
    legendreRate (fun t ↦ Λ (t + η) - c) x ≠ 0 := fun h ↦ by
  rw [legendreRate_eq_zero_iff] at h
  -- Hence `⟪s, x⟫ - Λ s ≤ ⟪η, x⟫ - c` for every `s`.
  have hs (s : E) : (⟪s, x⟫ : EReal) - Λ s ≤ ((⟪η, x⟫ - c : ℝ) : EReal) := by
    have h1 := h (s - η)
    rw [sub_add_cancel, inner_sub_left] at h1
    induction hΛs : Λ s with
    | bot =>
      rw [hΛs, EReal.bot_sub, le_bot_iff] at h1
      exact absurd h1 (EReal.coe_ne_bot _)
    | top => simp
    | coe r =>
      rw [hΛs] at h1
      norm_cast at h1 ⊢
      linarith
  have h0 : (0 : EReal) ≤ ((⟪η, x⟫ - c : ℝ) : EReal) := by
    refine le_trans ?_ (hs 0)
    rw [inner_zero_left, EReal.coe_zero, zero_sub]
    simpa using EReal.neg_le_neg_iff.2 hΛ0
  have hIx : (legendreRate Λ x : EReal) ≤ ((⟪η, x⟫ - c : ℝ) : EReal) :=
    coe_legendreRate_le_iff.2 ⟨h0, hs⟩
  have hIy : ((⟪η, y⟫ - c : ℝ) : EReal) ≤ legendreRate Λ y := by
    simpa [hc, EReal.coe_sub] using sub_le_coe_legendreRate Λ η y
  -- So `⟪η, y⟫ - I y ≤ c ≤ ⟪η, x⟫ - I x`, against the strict maximality of `y`.
  refine (hy x hx).not_ge ?_
  calc (⟪η, y⟫ : EReal) - legendreRate Λ y ≤ (⟪η, y⟫ : EReal) - ((⟪η, y⟫ - c : ℝ) : EReal) :=
        EReal.sub_le_sub le_rfl hIy
    _ = (⟪η, x⟫ : EReal) - ((⟪η, x⟫ - c : ℝ) : EReal) := by
        norm_cast
        ring
    _ ≤ (⟪η, x⟫ : EReal) - legendreRate Λ x := EReal.sub_le_sub le_rfl hIx

/-- In a finite-dimensional real seminormed inner product space, suppose the effective domain of
`Λ` is convex and its closure contains zero. Then every vector exposing a point of
`legendreRate Λ` lies in the interior of that domain. -/
theorem IsExposedPoint.mem_interior [FiniteDimensional ℝ E] {Λ : E → EReal}
    (hy : IsExposedPoint (legendreRate Λ) y η) (hconv : Convex ℝ {t | Λ t < ⊤})
    (h0 : (0 : E) ∈ closure {t | Λ t < ⊤}) : η ∈ interior {t | Λ t < ⊤} := by
  have eq_zero (v : E) (hsep : ∀ t ∈ closure {t | Λ t < ⊤}, ⟪t - η, v⟫ ≤ 0) : v = 0 := by
    by_contra hv
    simp only [inner_sub_left, sub_nonpos] at hsep
    -- At zero the separating inequality makes the bound survive truncation.
    have hr : 0 ≤ (legendreRate Λ y : EReal) + ⟪η, v⟫ :=
      add_nonneg (EReal.coe_ennreal_nonneg _)
        (EReal.coe_nonneg.2 (by simpa only [inner_zero_left] using hsep 0 h0))
    have hrate := coe_legendreRate_add_le_of_forall_inner_le (v := v) y hr fun t ht ↦
      hsep t (subset_closure (mem_ofPred.2 (lt_top_iff_ne_top.2 ht)))
    -- Moving from y along the separating normal cannot decrease the objective.
    apply (isExposedPoint_iff.1 hy (y + v) (add_ne_left.2 hv)).not_ge
    rw [inner_add_right, EReal.coe_add]
    refine le_trans ?_ (EReal.sub_le_sub le_rfl hrate)
    rw [← EReal.sub_sub_coe_eq_add_coe_sub, EReal.add_sub_cancel_right]
  -- Null vectors satisfy the separating inequality, so strict exposure makes the norm definite.
  let : NormedAddCommGroup E := .ofSeparation fun v hv ↦
    eq_zero v fun _ _ ↦ (inner_eq_zero_of_right _ hv).le
  by_contra hη
  obtain ⟨v, hv, hsep⟩ := hconv.exists_ne_zero_forall_closure_inner_sub_nonpos
    (closure_nonempty_iff.1 ⟨_, h0⟩) hη
  exact hv (eq_zero v hsep)

/-- In a finite-dimensional real seminormed inner product space with measurable open sets,
let normalized log-moments converge pointwise to `Λ` along a nontrivial filter. If zero lies in
the closure of the effective domain, every exposing vector for `legendreRate Λ` lies in its
interior. -/
theorem IsExposedPoint.mem_interior_of_tendsto [MeasurableSpace E] [OpensMeasurableSpace E]
    [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    {μ : ι → Measure E} {Λ : E → EReal}
    (hy : IsExposedPoint (legendreRate Λ) y η)
    (hΛ : ∀ t, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l (𝓝 (Λ t)))
    (h0 : (0 : E) ∈ closure {t | Λ t < ⊤}) : η ∈ interior {t | Λ t < ⊤} := by
  refine hy.mem_interior ?_ h0
  simp only [lt_top_iff_ne_top]
  refine convex_setOf_ne_top (convex_epigraph_of_tendsto (.of_forall fun i ↦ ?_) hΛ)
  simpa only [inv_inv, div_eq_inv_mul] using
    convex_epigraph_inv_mul_log_lintegral_exp (inv_nonneg.2 (ε i).coe_nonneg) (μ i)

end ExposedPoint

/-! ### The lower bound -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The exponentially tilted measure with density `exp ((⟪η, x⟫ - c) / e)`. -/
private noncomputable def expTilt (ν : Measure E) (η : E) (c : ℝ) (e : ℝ≥0) : Measure E :=
  ν.withDensity fun x ↦ ENNReal.ofReal (Real.exp ((⟪η, x⟫ - c) / e))

private theorem measurable_ofReal_exp_inner_sub_div (η : E) (c : ℝ) (e : ℝ≥0) :
    Measurable fun x ↦ ENNReal.ofReal (Real.exp ((⟪η, x⟫ - c) / e)) :=
  (Continuous.measurable (by fun_prop)).ennreal_ofReal

/-- The normalized logarithmic moment generating function of the tilted measure is that of the
original one, shifted by `η` in the argument and by `-c` in the value. -/
private theorem coe_mul_log_lintegral_expTilt {ν : Measure E} {η : E} {c : ℝ} {e : ℝ≥0}
    (he : 0 < e) (t : E) :
    ((e : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / e)) ∂expTilt ν η c e) =
      ((-c : ℝ) : EReal) + ((e : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t + η, x⟫ / e)) ∂ν) := by
  have hm (s : E) : Measurable fun x ↦ ENNReal.ofReal (Real.exp (⟪s, x⟫ / e)) :=
    (Continuous.measurable (by fun_prop)).ennreal_ofReal
  rw [expTilt, lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_exp_inner_sub_div η c e)
    (hm t), ← ENNReal.coe_mul_log_ofReal_exp_div_mul he, ← lintegral_const_mul _ (hm _)]
  congr 3 with x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul
    (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, inner_add_left]
  ring_nf

/-- On the ball of radius `δ` about `y` the density of the tilted measure is at most
`exp ((⟪η, y⟫ + ‖η‖ δ - c) / e)`. -/
private theorem expTilt_ball_le {ν : Measure E} {η y : E} {c δ : ℝ} {e : ℝ≥0} :
    expTilt ν η c e (Metric.ball y δ) ≤
      ENNReal.ofReal (Real.exp ((⟪η, y⟫ + ‖η‖ * δ - c) / e)) * ν (Metric.ball y δ) := by
  rw [expTilt, withDensity_apply _ Metric.isOpen_ball.measurableSet, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx ↦ ?_
  have hinner : ⟪η, x⟫ ≤ ⟪η, y⟫ + ‖η‖ * δ := by
    have h := (real_inner_le_norm η (x - y)).trans
      (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hx).le (norm_nonneg η))
    rw [inner_sub_right] at h
    linarith
  gcongr

variable [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure E}
  {Λ : E → EReal} {y η : E}

/-- If `y` is exposed by `η` in the interior of the domain of `Λ`, with `Λ η = c` real, then the
tilted measures of every ball about `y` have rate at least `0`. -/
private theorem IsExposedPoint.zero_le_liminf_expTilt_ball (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l ≤ Λ t)
    (hΛη : Λ η ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪η, x⟫ / ε i)) ∂μ i)) l)
    (hΛ0 : Λ 0 ≤ 0) (hη : η ∈ interior {t | Λ t < ⊤}) {c : ℝ} (hc : Λ η = c)
    (hy : IsExposedPoint (legendreRate Λ) y η) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (expTilt (μ i) η c (ε i) (Metric.ball y δ))) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  let ν (i : ι) : Measure E := expTilt (μ i) η c (ε i)
  let Λ' (t : E) : EReal := Λ (t + η) - c
  have hlog (t : E) : (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂ν i)) =ᶠ[l]
      fun i ↦ ((-c : ℝ) : EReal) + ((ε i : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t + η, x⟫ / ε i)) ∂μ i) :=
    hpos.mono fun i hi ↦ coe_mul_log_lintegral_expTilt hi t
  have hΛ' (t : E) : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂ν i)) l ≤ Λ' t := by
    rw [limsup_congr (hlog t)]
    refine (EReal.limsup_add_le (.inl (by simp)) (.inl (by simp))).trans ?_
    rw [limsup_const, add_comm]
    simpa only [Λ', sub_eq_add_neg, EReal.coe_neg] using add_le_add (hΛ (t + η)) le_rfl
  have h0' : (0 : E) ∈ interior {t | Λ' t < ⊤} := by
    have hdom : {t | Λ' t < ⊤} = (· + η) ⁻¹' {t | Λ t < ⊤} := by
      ext t
      simp only [Λ', mem_ofPred_eq, mem_preimage, lt_top_iff_ne_top]
      induction Λ (t + η) <;> simp [← EReal.coe_sub]
    have hint := (Homeomorph.addRight η).preimage_interior {t | Λ t < ⊤}
    rw [Homeomorph.coe_addRight] at hint
    rw [hdom, ← hint, mem_preimage, zero_add]
    exact hη
  -- Outside the ball the tilted measures decay exponentially, by the upper bound.
  have hout : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (ν i (Metric.ball y δ)ᶜ)) l < 0 := by
    have hF : IsClosed (Metric.ball y δ)ᶜ := Metric.isOpen_ball.isClosed_compl
    refine (limsup_coe_mul_log_measure_le_legendreRate_of_isClosed hε hpos hΛ'
      (by simp [Λ', hc]) h0' hF).trans_lt ?_
    have := (isGoodRateFunction_legendreRate h0').biInf_pos hF fun x hx ↦
      hy.legendreRate_shift_ne_zero hΛ0 hc fun hxy ↦ hx (hxy ▸ Metric.mem_ball_self hδ)
    simpa using this
  -- The total mass has rate at least `0`.
  have huniv : 0 ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ν i univ)) l := by
    have h1 : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ν i univ)) =ᶠ[l]
        fun i ↦ ((-c : ℝ) : EReal) + ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪η, x⟫ / ε i)) ∂μ i) := by
      simpa using hlog 0
    rw [liminf_congr h1]
    refine le_trans ?_ EReal.le_liminf_add
    rw [liminf_const]
    have hcc : (0 : EReal) = ((-c : ℝ) : EReal) + c := by
      rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
    exact hcc.trans_le (add_le_add le_rfl (hc ▸ hΛη))
  have hsum := huniv.trans ((ENNReal.liminf_coe_mul_log_mono (.of_forall fun i ↦ by
    rw [← union_compl_self (Metric.ball y δ)]
    exact measure_union_le _ _)).trans (ENNReal.liminf_coe_mul_log_add_le _ _ hε))
  exact (le_max_iff.1 hsum).resolve_right hout.not_ge

/-- **The lower bound at an exposed point.** In finite dimension, at an eventually positive
inverse speed `ε → 0`, let the exponential moments of `⟪t, ·⟫` have rates
`limsup ε log ∫ exp (⟪t, x⟫ / ε) dμ ≤ Λ t` with `Λ 0 ≤ 0`, and let `y` be an exposed point of
`legendreRate Λ` whose exposing hyperplane `η` is an interior point of `{t | Λ t < ⊤}` at which
the exponential moments have lower rate `Λ η`. Then every open set `G` that contains `y` satisfies
`-legendreRate Λ y ≤ liminf ε log μ(G)`. -/
theorem IsExposedPoint.neg_legendreRate_le_liminf (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l ≤ Λ t)
    (hΛη : Λ η ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪η, x⟫ / ε i)) ∂μ i)) l)
    (hΛ0 : Λ 0 ≤ 0) (hη : η ∈ interior {t | Λ t < ⊤})
    (hy : IsExposedPoint (legendreRate Λ) y η) {G : Set E} (hG : IsOpen G) (hyG : y ∈ G) :
    -(legendreRate Λ y : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
  have hyη := sub_le_coe_legendreRate Λ η y
  induction hc : Λ η with
  | top => exact absurd hc (interior_subset hη : Λ η < ⊤).ne
  | bot =>
    -- If `Λ η = ⊥`, then the rate at `y` is infinite.
    rw [hc, sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top, top_le_iff] at hyη
    simp [hyη]
  | coe c =>
  have hle : -(legendreRate Λ y : EReal) ≤ ((c - ⟪η, y⟫ : ℝ) : EReal) := by
    rw [EReal.neg_le, ← EReal.coe_neg, neg_sub, EReal.coe_sub, ← hc]
    exact hyη
  refine hle.trans (le_of_forall_lt fun b hb ↦ ?_)
  obtain ⟨r, hbr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  rw [EReal.coe_lt_coe_iff] at hr
  -- Choose a ball `B(y, δ) ⊆ G` with `‖η‖ δ < c - ⟪η, y⟫ - r`.
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hG y hyG
  obtain ⟨δ, hδ, hδlt⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ‖η‖ * δ ≤ c - ⟪η, y⟫ - r := by
    have hη1 : 0 < ‖η‖ + 1 := by positivity
    refine ⟨min δ₀ ((c - ⟪η, y⟫ - r) / (‖η‖ + 1)), lt_min hδ₀ (div_pos (by linarith) hη1),
      min_le_left _ _, ?_⟩
    calc ‖η‖ * min δ₀ ((c - ⟪η, y⟫ - r) / (‖η‖ + 1))
        ≤ (‖η‖ + 1) * ((c - ⟪η, y⟫ - r) / (‖η‖ + 1)) := by
          gcongr
          · exact le_add_of_nonneg_right zero_le_one
          · exact min_le_right _ _
      _ = c - ⟪η, y⟫ - r := mul_div_cancel₀ _ hη1.ne'
  have hmono : liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball y δ))) l ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l :=
    ENNReal.liminf_coe_mul_log_mono (.of_forall fun i ↦
      measure_mono ((Metric.ball_subset_ball hδlt.1).trans hball))
  refine hbr.trans_le (le_trans ?_ hmono)
  have h := (hy.zero_le_liminf_expTilt_ball hε hpos hΛ hΛη hΛ0 hη hc hδ).trans
    (ENNReal.liminf_coe_mul_log_mono (.of_forall fun i ↦ expTilt_ball_le))
  rw [liminf_congr (hpos.mono fun i hi ↦ (ENNReal.coe_mul_log_ofReal_exp_div_mul hi _ _).trans
      (add_comm _ _)), ← Pi.add_def, EReal.liminf_add_of_right_tendsto tendsto_const_nhds
      (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))] at h
  -- Cancel the real summand `⟪η, y⟫ + ‖η‖ δ - c ≤ -r`.
  have h' := h.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2
    (by linarith [hδlt.2] : ⟪η, y⟫ + ‖η‖ * δ - c ≤ -r)))
  rw [EReal.coe_neg, ← sub_eq_add_neg] at h'
  exact (EReal.sub_nonneg (.inr (by simp)) (.inr (by simp))).1 h'

/-- **The Gärtner–Ellis lower bound for measures.** Let `μₙ` be measures on a
finite-dimensional real inner product space with measurable open sets. Suppose `a n → ∞` along
a filter and the normalized log-moments `(a n)⁻¹ log ∫ exp (a n ⟪t, x⟫) dμₙ` converge along it
in `EReal` to `Λ t` for every `t`, with `Λ 0 ≤ 0`. Then every open set `G` satisfies
`-inf legendreRate Λ ≤ liminf (a n)⁻¹ log μₙ(G)`, where the infimum is over all exposed points
of `legendreRate Λ` in `G`. -/
theorem gartnerEllis_lowerBound_of_apply_zero_nonpos
    {a : ι → ℝ} (ha : Tendsto a l atTop)
    (hΛ : ∀ t, Tendsto (fun n ↦ ((a n)⁻¹ : ℝ) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (a n * ⟪t, x⟫)) ∂μ n)) l (𝓝 (Λ t)))
    (hΛ0 : Λ 0 ≤ 0) {G : Set E} (hG : IsOpen G) :
    -(⨅ x ∈ G ∩ {y | ∃ η, IsExposedPoint (legendreRate Λ) y η}, (legendreRate Λ x : EReal)) ≤
      liminf (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n G)) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  -- Pass to an inverse speed `ε n`, which agrees with `(a n)⁻¹` eventually.
  obtain ⟨ε, hε, hpos, hεa⟩ := exists_inverseSpeed_of_tendsto_atTop ha
  have hΛε (t : E) : Tendsto (fun n ↦ ((ε n : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε n)) ∂μ n)) l (𝓝 (Λ t)) := by
    refine (hΛ t).congr' (hεa.mono fun n hn ↦ ?_)
    simp only [hn, div_inv_eq_mul, mul_comm (a n)]
  have hGε : liminf (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n G)) l =
      liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n G)) l :=
    liminf_congr (hεa.mono fun n hn ↦ by rw [hn])
  rw [hGε, EReal.neg_le]
  refine le_iInf₂ fun x hx ↦ EReal.neg_le.1 ?_
  rw [mem_inter_iff, mem_ofPred_eq] at hx
  obtain ⟨hxG, η, hxη⟩ := hx
  have hη := hxη.mem_interior_of_tendsto hΛε
    (subset_closure (mem_ofPred.2 (hΛ0.trans_lt EReal.zero_lt_top)))
  exact hxη.neg_legendreRate_le_liminf hε hpos (fun t ↦ (hΛε t).limsup_eq.le)
    (hΛε η).liminf_eq.ge hΛ0 hη hG hxG

/-- **The Gärtner–Ellis theorem, lower bound.** Let `μₙ` be probability measures on a
finite-dimensional real inner product space with measurable open sets. Suppose `a n → ∞` along
a filter and the normalized log-moments `(a n)⁻¹ log ∫ exp (a n ⟪t, x⟫) dμₙ` converge along it
in `EReal` to `Λ t` for every `t`. Then every open set `G` satisfies
`-inf legendreRate Λ ≤ liminf (a n)⁻¹ log μₙ(G)`, where the infimum is over all exposed points
of `legendreRate Λ` in `G`. -/
theorem gartnerEllis_lowerBound [∀ n, IsProbabilityMeasure (μ n)]
    {a : ι → ℝ} (ha : Tendsto a l atTop)
    (hΛ : ∀ t, Tendsto (fun n ↦ ((a n)⁻¹ : ℝ) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (a n * ⟪t, x⟫)) ∂μ n)) l (𝓝 (Λ t)))
    {G : Set E} (hG : IsOpen G) :
    -(⨅ x ∈ G ∩ {y | ∃ η, IsExposedPoint (legendreRate Λ) y η}, (legendreRate Λ x : EReal)) ≤
      liminf (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n G)) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hΛ0 : Λ 0 = 0 := tendsto_nhds_unique (hΛ 0) (by simp)
  exact gartnerEllis_lowerBound_of_apply_zero_nonpos ha hΛ hΛ0.le hG

end TauCeti.Probability
