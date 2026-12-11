/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
public import TauCeti.Probability.LargeDeviations.Weak
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.LargeDeviations.ExponentialChebyshev

/-!
# The Gärtner–Ellis upper bound

Let `μₙ` be probability measures on a finite-dimensional real inner product space `E`, let
`a n → ∞`, and suppose that the normalized logarithmic moment generating functions
`Λₙ t = (a n)⁻¹ log ∫ exp (a n ⟪t, x⟫) dμₙ(x)` converge in `EReal` to a limit `Λ t` for every
`t`, where `0` is an interior point of `{t | Λ t < ⊤}`. The Gärtner–Ellis upper bound states that
`Λ` has a convex real epigraph, never takes the value `⊥`, that its Legendre transform
`legendreRate Λ` is a good rate function, and that every closed set `F` obeys the large deviation
upper bound `limsup (a n)⁻¹ log μₙ(F) ≤ -inf_F legendreRate Λ`.

The proof follows Dembo–Zeitouni. Convexity of each `Λₙ` (Hölder's inequality, in the form of
`MeasureTheory.Measure.convex_epigraph_logMGF`) passes to the pointwise limit; `Λ 0 = 0` and
convexity with `0` interior give `Λ > ⊥`. The upper bound on compact sets is the exponential
Chebyshev bound with the linear test functions `⟪t, ·⟫`. Exponential tightness follows from the
one-set Chebyshev bound along the `2 d` vectors `± δ bᵢ` of an orthonormal basis scaled into the
interior of the domain of `Λ`, and it extends the bound from compact to closed sets.

## Main results

* `TauCeti.Probability.convex_epigraph_of_tendsto`: a pointwise limit of functions with convex
  real epigraphs has a convex real epigraph.
* `TauCeti.Probability.bot_lt_of_convex_epigraph`: a function with a convex real epigraph which
  is finite in a neighbourhood of `0` and not `⊥` at `0` is nowhere `⊥`.
* `TauCeti.Probability.isExponentiallyTight_of_limsup_lintegral_exp_inner_le`: exponential
  moments of finite rate near `0` give exponential tightness in finite dimension.
* `TauCeti.Probability.limsup_coe_mul_log_measure_le_legendreRate_of_isClosed`: the closed-set
  upper bound with rate `legendreRate Λ` at an inverse speed `ε`, along any filter, when the
  exponential moments have rates at most `Λ`.
* `TauCeti.Probability.gartnerEllis_upperBound`: the Gärtner–Ellis upper bound at a speed
  `a n → ∞`, with the properties of the limit `Λ`.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Theorem 2.3.6 (a) and Lemma 2.3.9 (a).
* R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985,
  Theorem II.6.1.
-/

public section

open Filter Topology MeasureTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

/-! ### Convexity of the limit -/

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A pointwise limit of functions `E → EReal` with convex real epigraphs has a convex real
epigraph: if eventually along a nontrivial filter `f i` has a convex real epigraph and
`f i t → g t` for every `t`, then `g` has a convex real epigraph. -/
theorem convex_epigraph_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → E → EReal}
    {g : E → EReal} (hf : ∀ᶠ i in l, Convex ℝ {p : E × ℝ | f i p.1 ≤ p.2})
    (hg : ∀ t, Tendsto (fun i ↦ f i t) l (𝓝 (g t))) :
    Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := by
  rintro ⟨t, r⟩ ht ⟨s, u⟩ hs α β hα hβ hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at ht hs ⊢
  -- It suffices to bound `g (α t + β s)` by every real `c > α r + β u`.
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hc
  set δ := c - (α * r + β * u)
  have hlt (v : E) (w : ℝ) (hv : g v ≤ w) : ∀ᶠ i in l, f i v ≤ ((w + δ : ℝ) : EReal) :=
    ((hg v).eventually (gt_mem_nhds (hv.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))))).mono
      fun _ h ↦ h.le
  refine le_of_tendsto (hg _) ?_
  filter_upwards [hf, hlt t r ht, hlt s u hs] with i hi hit his
  have := hi (x := (t, r + δ)) hit (y := (s, u + δ)) his hα hβ hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at this
  refine this.trans_eq (congrArg _ ?_)
  linear_combination δ * hab

end Convex

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `Λ : E → EReal` with a convex real epigraph which is finite on a neighbourhood
of `0` and not `⊥` at `0` is nowhere `⊥`: a value `⊥` at `t` would force the value `⊥` at `0`,
which is a convex combination of `t` and a point `-(c • t)` of the domain. -/
theorem bot_lt_of_convex_epigraph {Λ : E → EReal} (hΛ : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2})
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) (hΛ0 : Λ 0 ≠ ⊥) (t : E) : ⊥ < Λ t := by
  rw [bot_lt_iff_ne_bot]
  intro ht
  rcases eq_or_ne t 0 with rfl | ht0
  · exact hΛ0 ht
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  set c := ρ / (2 * ‖t‖)
  have hc : 0 < c := by positivity
  -- The point `-(c • t)` lies in the ball, so `Λ` is bounded there by a real `u`.
  have hs : Λ (-(c • t)) ≠ ⊤ := by
    refine (hball (mem_ball_zero_iff.2 ?_)).ne
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hc.le, div_mul_eq_mul_div,
      mul_div_mul_right _ _ htn.ne', div_lt_iff₀ two_pos]
    linarith
  set u := (Λ (-(c • t))).toReal
  -- `0 = α t + β (-(c • t))` with `α = c / (1 + c)` and `β = 1 / (1 + c)`.
  set α := c / (1 + c)
  set β := 1 / (1 + c)
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hab : α + β = 1 := by
    rw [← add_div, add_comm, div_self (by positivity)]
  have hzero : α • t + β • -(c • t) = 0 := by
    rw [smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul]
    simp only [α, β]
    field_simp
    simp
  -- For every real `y`, the combination with `r = (y - 1 - β u) / α` gives `Λ 0 ≤ y - 1`.
  refine hΛ0 ((EReal.eq_bot_iff_forall_lt _).2 fun y ↦ ?_)
  have hmem := hΛ (x := (t, (y - 1 - β * u) / α)) (by simp [ht]) (y := (-(c • t), u))
    (by simpa using EReal.le_coe_toReal hs) hα hβ hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, hzero] at hmem
  refine hmem.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  rw [mul_div_cancel₀ _ (by positivity)]
  linarith

/-- For `c > 0`, the normalized logarithmic moment generating function
`t ↦ c⁻¹ log ∫ exp (c ⟪t, x⟫) dν(x)` of any measure `ν` has a convex real epigraph: it is the
preimage of the epigraph of `ν.logMGF` under the scaling by `c`. -/
theorem convex_epigraph_inv_mul_log_lintegral_exp [MeasurableSpace E] [OpensMeasurableSpace E]
    {c : ℝ} (hc : 0 < c) (ν : Measure E) :
    Convex ℝ {p : E × ℝ | ((c⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (c * ⟪p.1, x⟫)) ∂ν) ≤ p.2} := by
  convert (ν.convex_epigraph_logMGF).linear_preimage (c • LinearMap.id : E × ℝ →ₗ[ℝ] E × ℝ)
    using 1
  ext ⟨t, r⟩
  simp only [mem_ofPred_eq, mem_preimage, LinearMap.smul_apply, LinearMap.id_apply,
    Prod.smul_mk, smul_eq_mul, Measure.logMGF_def, real_inner_smul_left]
  rw [EReal.coe_mul, EReal.le_coe_mul_iff_coe_inv_mul_le hc]

/-- Outside the closed ball of radius `card κ * R`, some coordinate `± ⟪bᵢ, x⟫` of an
orthonormal basis exceeds `R`: in the form used for exponential tightness, some
`⟪± δ bᵢ, x⟫` is at least `δ R`. -/
private theorem compl_closedBall_subset_iUnion {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ E) {δ R : ℝ} (hδ : 0 < δ) :
    (Metric.closedBall (0 : E) (Fintype.card κ * R))ᶜ ⊆
      ⋃ j : κ × Bool, {x | δ * R ≤ ⟪if j.2 then δ • b j.1 else -(δ • b j.1), x⟫} := by
  intro x hx
  by_contra hnot
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
  apply hx
  rw [mem_closedBall_zero_iff, ← b.sum_repr' x]
  have hi (i) : ‖⟪b i, x⟫ • b i‖ ≤ R := by
    have h1 := hnot (i, true)
    have h2 := hnot (i, false)
    simp only [ite_true, Bool.false_eq_true, ite_false, real_inner_smul_left,
      inner_neg_left] at h1 h2
    rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_)
  simp

/-! ### Exponential tightness and the closed-set upper bound -/

variable [MeasurableSpace E] [OpensMeasurableSpace E] [FiniteDimensional ℝ E]
  {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure E} {Λ : E → EReal}

/-- **Exponential tightness from exponential moments.** In finite dimension, at an eventually
positive inverse speed `ε → 0`, if the exponential moments of `⟪t, ·⟫` have rates
`limsup ε log ∫ exp (⟪t, x⟫ / ε) dμ ≤ Λ t`, where `Λ` is finite on a neighbourhood of `0`, then the
family is exponentially tight: outside a large ball, some coordinate `± ⟪bᵢ, x⟫` of an orthonormal
basis is large, and the one-set exponential Chebyshev bound applies along `± δ bᵢ`. -/
theorem isExponentiallyTight_of_limsup_lintegral_exp_inner_le (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l ≤ Λ t)
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) : IsExponentiallyTight l ε μ := by
  rw [isExponentiallyTight_iff]
  intro L
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  set b := stdOrthonormalBasis ℝ E
  set δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  -- The `2 d` test vectors `± δ bᵢ` lie in the ball, where `Λ` is finite.
  set w : Fin (Module.finrank ℝ E) × Bool → E := fun j ↦ if j.2 then δ • b j.1 else -(δ • b j.1)
  have hw (j) : Λ (w j) ≠ ⊤ := by
    refine (hball (mem_ball_zero_iff.2 ?_)).ne
    have : ‖w j‖ = δ := by
      simp only [w]
      split_ifs <;> simp [norm_smul, b.orthonormal.1 j.1, abs_of_pos hδ]
    rw [this]
    exact half_lt_self hρ
  set r : Fin (Module.finrank ℝ E) × Bool → ℝ := fun j ↦ (Λ (w j)).toReal
  set R := (|L| + ∑ j, |r j|) / δ
  refine ⟨Metric.closedBall 0 (Fintype.card (Fin (Module.finrank ℝ E)) * R),
    isCompact_closedBall _ _, ?_⟩
  have hcover := compl_closedBall_subset_iUnion b hδ (R := R)
  calc limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (μ i (Metric.closedBall 0 (Fintype.card (Fin (Module.finrank ℝ E)) * R))ᶜ)) l
      ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (∑ j, μ i {x | δ * R ≤ ⟪w j, x⟫})) l :=
        ENNReal.limsup_coe_mul_log_mono (.of_forall fun i ↦
          (measure_mono hcover).trans (measure_iUnion_fintype_le _ _))
    _ = ⨆ j ∈ Finset.univ, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (μ i {x | δ * R ≤ ⟪w j, x⟫})) l :=
        ENNReal.limsup_coe_mul_log_sum _ _ hε fun _ ↦ hpos
    _ ≤ -(L : EReal) := iSup₂_le fun j _ ↦ ?_
  -- The one-set exponential Chebyshev bound along `w j`.
  calc limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | δ * R ≤ ⟪w j, x⟫})) l
      ≤ ((-(δ * R) : ℝ) : EReal) + limsup (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪w j, x⟫ / ε i)) ∂μ i)) l :=
        limsup_coe_mul_log_measure_le_of_lintegral_exp hpos
          (.of_forall fun _ ↦ (continuous_const.inner continuous_id).measurable.aemeasurable) _
    _ ≤ ((-(δ * R) : ℝ) : EReal) + (r j : EReal) :=
        add_le_add le_rfl ((hΛ _).trans (EReal.le_coe_toReal (hw j)))
    _ ≤ -(L : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]
        have hR : δ * R = |L| + ∑ j, |r j| := mul_div_cancel₀ _ hδ.ne'
        have := Finset.single_le_sum (f := fun j ↦ |r j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
        linarith [le_abs_self L, le_abs_self (r j)]

/-- **The closed-set upper bound with the Legendre rate.** In finite dimension, at an eventually
positive inverse speed `ε → 0`, if the exponential moments of `⟪t, ·⟫` have rates
`limsup ε log ∫ exp (⟪t, x⟫ / ε) dμ ≤ Λ t`, with `Λ 0 ≤ 0` and `Λ` finite on a neighbourhood of
`0`, then every closed set `F` satisfies `limsup ε log μ(F) ≤ -inf_F legendreRate Λ`. -/
theorem limsup_coe_mul_log_measure_le_legendreRate_of_isClosed (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l ≤ Λ t)
    (hΛ0 : Λ 0 ≤ 0) (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) {F : Set E} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
      -((⨅ x ∈ F, legendreRate Λ x : ℝ≥0∞) : EReal) := by
  refine (isExponentiallyTight_of_limsup_lintegral_exp_inner_le hε hpos hΛ h0
    ).limsup_coe_mul_log_le_of_isClosed hε (fun K hK ↦ ?_) hF
  -- On compact sets: the exponential Chebyshev bound with the linear test functions `⟪t, ·⟫`.
  refine (limsup_coe_mul_log_measure_le_of_isCompact hε hpos (fun t x ↦ ⟪t, x⟫)
    (fun _ ↦ (continuous_const.inner continuous_id).lowerSemicontinuous) Λ hΛ hK).trans ?_
  rw [EReal.neg_le_neg_iff]
  simp_rw [EReal.coe_ennreal_iInf]
  refine iInf₂_mono fun x _ ↦ ?_
  rw [coe_legendreRate hΛ0]
  refine (fenchelConjugate_le_iff _).2 fun t ↦ ?_
  rw [innerₗ_apply_apply]
  exact le_iSup (fun t ↦ ((⟪t, x⟫ : ℝ) : EReal) - Λ t) t

/-! ### The Gärtner–Ellis upper bound -/

/-- **The Gärtner–Ellis upper bound.** Let `μₙ` be probability measures on a finite-dimensional
real inner product space, `a n → ∞`, and suppose that the normalized logarithmic moment
generating functions `(a n)⁻¹ log ∫ exp (a n ⟪t, x⟫) dμₙ(x)` converge to `Λ t` in `EReal` for
every `t`, with `0` an interior point of `{t | Λ t < ⊤}`. Then `Λ` has a convex real epigraph,
never takes the value `⊥`, `legendreRate Λ` is a good rate function, and every closed set `F`
satisfies `limsup (a n)⁻¹ log μₙ(F) ≤ -inf_F legendreRate Λ`. -/
theorem gartnerEllis_upperBound {μ : ℕ → Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {Λ : E → EReal}
    (hΛ : ∀ t, Tendsto (fun n ↦ ((a n)⁻¹ : ℝ) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (a n * ⟪t, x⟫)) ∂μ n)) atTop (𝓝 (Λ t)))
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) :
    Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2} ∧ (∀ t, ⊥ < Λ t) ∧
      IsGoodRateFunction (legendreRate Λ) ∧
      ∀ F : Set E, IsClosed F →
        limsup (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n F)) atTop ≤
          -(⨅ x ∈ F, (legendreRate Λ x : EReal)) := by
  have hapos : ∀ᶠ n in atTop, 0 < a n := ha.eventually_gt_atTop 0
  -- `Λ 0 = 0`, since every normalized log-moment vanishes at `0`.
  have hΛ0 : Λ 0 = 0 := by
    have h := hΛ 0
    simp only [inner_zero_left, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
      measure_univ, mul_one, ENNReal.log_one] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2} :=
    convex_epigraph_of_tendsto
      (hapos.mono fun n hn ↦ convex_epigraph_inv_mul_log_lintegral_exp hn (μ n)) hΛ
  refine ⟨hconv, bot_lt_of_convex_epigraph hconv h0 (by simp [hΛ0]),
    isGoodRateFunction_legendreRate h0, fun F hF ↦ ?_⟩
  -- Pass to the inverse speed `ε n = (a n)⁻¹`, which agrees with it once `a n > 0`.
  set ε : ℕ → ℝ≥0 := fun n ↦ ((a n)⁻¹).toNNReal
  have hεa : ∀ᶠ n in atTop, ((ε n : ℝ)) = (a n)⁻¹ :=
    hapos.mono fun n hn ↦ Real.coe_toNNReal _ (inv_nonneg.2 hn.le)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (continuous_real_toNNReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp ha)
    rwa [Real.toNNReal_zero] at h
  have hpos : ∀ᶠ n in atTop, 0 < ε n :=
    hapos.mono fun n hn ↦ Real.toNNReal_pos.2 (inv_pos.2 hn)
  have hΛε (t : E) : limsup (fun n ↦ ((ε n : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε n)) ∂μ n)) atTop ≤ Λ t := by
    refine (le_of_eq (limsup_congr ?_)).trans (hΛ t).limsup_eq.le
    filter_upwards [hεa] with n hn
    simp only [hn, div_inv_eq_mul, mul_comm (a n)]
  calc limsup (fun n ↦ ((a n)⁻¹ : ℝ) * ENNReal.log (μ n F)) atTop
      = limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n F)) atTop :=
        limsup_congr (hεa.mono fun n hn ↦ by rw [hn])
    _ ≤ -((⨅ x ∈ F, legendreRate Λ x : ℝ≥0∞) : EReal) :=
        limsup_coe_mul_log_measure_le_legendreRate_of_isClosed hε hpos hΛε hΛ0.le h0 hF
    _ = -(⨅ x ∈ F, (legendreRate Λ x : EReal)) := by simp_rw [EReal.coe_ennreal_iInf]

end Normed

end TauCeti.Probability
