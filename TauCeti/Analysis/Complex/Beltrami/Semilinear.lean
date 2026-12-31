/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Data.ENNReal.Holder
import TauCeti.Topology.MetricSpace.Contracting

/-!
# Nonlinear Cauchy–Riemann equations with small Lipschitz constant

Let `E` be a complex inner product space and `p > 2`. This file solves the equation

`∂bar g = N(z, g, ∂bar g, ∂g)`

on the unit disc, for a map `g : ℂ → E` near a small constant `c`, when `N` vanishes at
`(z, 0, 0, 0)` and is Lipschitz in the last three variables with a small constant `ε`, in the sense
that

`‖N(z, g, h, k) - N(z, g', h', k')‖ ≤ ε (‖g - g'‖ (1 + ‖h‖ + ‖k‖) + ‖h - h'‖ + ‖k - k'‖)`

for `‖g‖, ‖g'‖ ≤ 1`. No regularity in `z` beyond measurability is needed. This matters when `N`
arises by dividing a smooth equation by a holomorphic function: the quotient is then bounded near
the zeros of that function but is in general not continuous there.

The solution is `g = c + T h`, where `T` is the Cauchy transform and `h ∈ Lᵖ` vanishes off the disc,
so that `∂bar g = h` and `∂g = B h` for the Beurling operator `B`. For `p > 2` the transform `T h`
is bounded on the disc by the `Lᵖ` norm of `h`, so `h ↦ N(z, c + T h, h, B h)` is a contraction of a
ball of `Lᵖ` for small `ε`. The solutions `g_c` depend on `c` almost like the constants: the
difference `(g_c - g_{c'}) - (c - c')` is bounded by a multiple of `ε ‖c - c'‖`.

## Main results

* `TauCeti.exists_pos_forall_exists_ae_eq_indicator_apply_add_cauchyTransform`: the family of
  solutions, with its Lipschitz dependence on `c`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, second edition, Chapter V (the linear
  Beltrami equation solved in `Lᵖ` by the Cauchy and Beurling transforms).
* I. N. Vekua, *Generalized Analytic Functions*, Pergamon, 1962.
-/

public section

open MeasureTheory Complex Metric Function Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Cauchy transform of the part of `u` in the unit disc. -/
private noncomputable def discCauchy (u : ℂ → E) : ℂ → E :=
  cauchyTransform ((ball 0 1).indicator u)

variable {p : ℝ≥0∞}

omit [InnerProductSpace ℂ E] in
private theorem memLp_indicator_ball {u : ℂ → E} (hu : MemLp u p volume) :
    MemLp ((ball (0 : ℂ) 1).indicator u) p volume :=
  hu.indicator measurableSet_ball.nullMeasurableSet

omit [InnerProductSpace ℂ E] in
private theorem support_indicator_ball (u : ℂ → E) :
    support ((ball (0 : ℂ) 1).indicator u) ⊆ closedBall 0 1 :=
  support_indicator_subset.trans ball_subset_closedBall

private theorem discCauchy_congr {u v : ℂ → E} (h : u =ᵐ[volume] v) :
    discCauchy u = discCauchy v :=
  cauchyTransform_congr_ae (h.mono fun z hz ↦ by simp only [indicator, hz])

private theorem continuous_discCauchy (hp : 2 < p) (u : Lp E p (volume : Measure ℂ)) :
    Continuous (discCauchy u) :=
  continuous_cauchyTransform_of_memLp_of_two_lt hp (memLp_indicator_ball (Lp.memLp u))
    (support_indicator_ball _)

private theorem discCauchy_sub (hp : 2 < p) (u v : Lp E p (volume : Measure ℂ)) :
    discCauchy (u - v : Lp E p volume) = discCauchy u - discCauchy v := by
  rw [discCauchy_congr (Lp.coeFn_sub u v), discCauchy, indicator_sub']
  exact cauchyTransform_sub_of_memLp_of_two_lt hp (memLp_indicator_ball (Lp.memLp u))
    (support_indicator_ball _) (memLp_indicator_ball (Lp.memLp v)) (support_indicator_ball _)

/-- On the unit disc the Cauchy transform is bounded by the `Lᵖ` norm of the data. -/
private theorem exists_norm_discCauchy_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Lp E p (volume : Measure ℂ), ∀ z ∈ ball (0 : ℂ) 1,
      ‖discCauchy u z‖ ≤ C * ‖u‖ := by
  have : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hp.le)
  refine ⟨Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (1 + 1)) (ENNReal.conjExponent p)
    volume).toReal, by positivity, fun u z hz ↦ ?_⟩
  refine (norm_cauchyTransform_le (q := ENNReal.conjExponent p) (ENNReal.HolderConjugate.lt_two hp)
    (memLp_indicator_ball (Lp.memLp u)) (support_indicator_ball _)
    (ball_subset_closedBall hz)).trans ?_
  gcongr
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_indicator_le _ measurableSet_ball.nullMeasurableSet)

section Contraction

variable [Fact (1 ≤ p)]

/-- The right side `N(z, c + T u, u, B u)` of the fixed-point equation, cut off to the disc. -/
private noncomputable def rightSide (S : Lp E p (volume : Measure ℂ) →L[ℂ]
    Lp E p (volume : Measure ℂ))
    (N : ℂ → E → E → E → E) (c : E) (u : Lp E p (volume : Measure ℂ)) : ℂ → E :=
  (ball 0 1).indicator fun z ↦ N z (c + discCauchy u z) (u z) (S u z)

variable {S : Lp E p (volume : Measure ℂ) →L[ℂ]
  Lp E p (volume : Measure ℂ)} {N : ℂ → E → E → E → E} {ε C : ℝ}

/-- The Lipschitz constant of the right side, for `ε = 1`, where `C` bounds the Cauchy transform. -/
private noncomputable def lipConst (S : Lp E p (volume : Measure ℂ) →L[ℂ]
    Lp E p (volume : Measure ℂ)) (C : ℝ) : ℝ :=
  (1 + C) * (‖indicatorConstLp p (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
    (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne (1 : ℝ)‖ + 1 + ‖S‖) + (1 + ‖S‖)

private theorem lipConst_pos (hC : 0 ≤ C) : 0 < lipConst S C := by
  rw [lipConst]
  positivity

private theorem memLp_rightSide (hp : 2 < p)
    (hmeas : ∀ g h k : ℂ → E, Continuous g → (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) →
      AEStronglyMeasurable h volume → AEStronglyMeasurable k volume →
      AEStronglyMeasurable (fun z ↦ N z (g z) (h z) (k z)) (volume.restrict (ball 0 1)))
    (hN0 : ∀ z ∈ ball (0 : ℂ) 1, N z 0 0 0 = 0) (hε : 0 ≤ ε)
    (hN : ∀ z ∈ ball (0 : ℂ) 1, ∀ g g' h h' k k' : E, ‖g‖ ≤ 1 → ‖g'‖ ≤ 1 →
      ‖N z g h k - N z g' h' k'‖ ≤
        ε * (‖g - g'‖ * (1 + ‖h‖ + ‖k‖) + ‖h - h'‖ + ‖k - k'‖))
    {c : E} {u : Lp E p (volume : Measure ℂ)}
    (hu : ∀ z ∈ ball (0 : ℂ) 1, ‖c + discCauchy u z‖ ≤ 1) :
    MemLp (rightSide S N c u) p volume := by
  have hκ : MemLp ((ball (0 : ℂ) 1).indicator fun _ ↦ (1 : ℝ)) p volume :=
    memLp_indicator_const p measurableSet_ball.nullMeasurableSet 1
      (.inr (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne)
  refine (((hκ.add (Lp.memLp u).norm).add (Lp.memLp u).norm).add ((Lp.memLp (S u)).norm.add
    (Lp.memLp (S u)).norm)).const_mul ε |>.of_le ?_ (.of_forall fun z ↦ ?_)
  · have h := hmeas _ _ _ (continuous_const.add (continuous_discCauchy hp u)) hu
      (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable (S u))
    rw [rightSide, aestronglyMeasurable_indicator_iff (measurableSet_ball (x := (0 : ℂ)) (ε := 1))]
    exact h
  · by_cases hz : z ∈ ball (0 : ℂ) 1
    · have h := hN z hz _ 0 (u z) 0 (S u z) 0 (hu z hz) (by simp)
      rw [hN0 z hz, sub_zero, sub_zero, sub_zero, sub_zero] at h
      rw [rightSide, indicator_of_mem hz]
      refine h.trans ((le_abs_self _).trans' ?_)
      simp only [Pi.add_apply, indicator_of_mem hz]
      have h1 : 0 ≤ 1 + ‖u z‖ + ‖S u z‖ := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_left h1 (hu z hz)]) hε
    · rw [rightSide, indicator_of_notMem hz, norm_zero]
      exact norm_nonneg _

private theorem add_mul_add_mul_le {d t a b : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (d + C * t) * (a + 1 + b) + t + b * t ≤ ((1 + C) * (a + 1 + b) + (1 + b)) * (d + t) := by
  have h1 : 0 ≤ (t + C * d) * (a + 1 + b) + (1 + b) * d := by positivity
  linarith

/-- The `Lᵖ` estimate for the difference of two right sides: the pointwise Lipschitz bound of `N`
and the bound of the Cauchy transform on the disc. -/
private theorem norm_rightSide_sub_le (hp : 2 < p) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hCu : ∀ u : Lp E p (volume : Measure ℂ), ∀ z ∈ ball (0 : ℂ) 1, ‖discCauchy u z‖ ≤ C * ‖u‖)
    (hN : ∀ z ∈ ball (0 : ℂ) 1, ∀ g g' h h' k k' : E, ‖g‖ ≤ 1 → ‖g'‖ ≤ 1 →
      ‖N z g h k - N z g' h' k'‖ ≤
        ε * (‖g - g'‖ * (1 + ‖h‖ + ‖k‖) + ‖h - h'‖ + ‖k - k'‖))
    {c c' : E} {u v f f' : Lp E p (volume : Measure ℂ)} (hu1 : ‖u‖ ≤ 1)
    (hu : ∀ z ∈ ball (0 : ℂ) 1, ‖c + discCauchy u z‖ ≤ 1)
    (hv : ∀ z ∈ ball (0 : ℂ) 1, ‖c' + discCauchy v z‖ ≤ 1)
    (hf : f =ᵐ[volume] rightSide S N c u) (hf' : f' =ᵐ[volume] rightSide S N c' v) :
    ‖f - f'‖ ≤ ε * lipConst S C * (‖c - c'‖ + ‖u - v‖) := by
  set κ := indicatorConstLp p (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
    (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne (1 : ℝ)
  -- The pointwise norm of an element of `Lᵖ(E)`, as an element of `Lᵖ(ℝ)`.
  let n (w : Lp E p (volume : Measure ℂ)) : Lp ℝ p (volume : Measure ℂ) :=
    (Lp.memLp w).norm.toLp _
  have hn (w : Lp E p (volume : Measure ℂ)) : ‖n w‖ = ‖w‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable w), Lp.norm_def]
  set s := ‖c - c'‖ + C * ‖u - v‖
  have hs : 0 ≤ s := by positivity
  have hle : ‖f - f'‖ ≤ ‖ε • (s • (κ + n u + n (S u)) + n (u - v) + n (S (u - v)))‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have hκ := indicatorConstLp_coeFn (p := p) (hs := measurableSet_ball (x := (0 : ℂ)) (ε := 1))
      (hμs := (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne) (c := (1 : ℝ))
    filter_upwards [hf, hf', Lp.coeFn_sub f f', Lp.coeFn_sub u v, Lp.coeFn_sub (S u) (S v), hκ,
      Lp.coeFn_smul ε (s • (κ + n u + n (S u)) + n (u - v) + n (S (u - v))),
      Lp.coeFn_add (s • (κ + n u + n (S u)) + n (u - v)) (n (S (u - v))),
      Lp.coeFn_add (s • (κ + n u + n (S u))) (n (u - v)),
      Lp.coeFn_smul s (κ + n u + n (S u)), Lp.coeFn_add (κ + n u) (n (S u)),
      Lp.coeFn_add κ (n u), (Lp.memLp u).norm.coeFn_toLp, (Lp.memLp (S u)).norm.coeFn_toLp,
      (Lp.memLp (u - v)).norm.coeFn_toLp, (Lp.memLp (S (u - v))).norm.coeFn_toLp]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    -- First the pointwise values of the `Lᵖ` combinations, then those of `u - v` and `S (u - v)`.
    simp only [κ, n, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [h4, map_sub, h5, Pi.sub_apply]
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [rightSide, rightSide, indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz]
      refine (hN z hz _ _ _ _ _ _ (hu z hz) (hv z hz)).trans ((le_abs_self _).trans' ?_)
      gcongr
      have h := congrFun (discCauchy_sub hp u v) z
      rw [Pi.sub_apply] at h
      rw [add_sub_add_comm, ← h]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hCu _ z hz))
    · rw [rightSide, rightSide, indicator_of_notMem hz, indicator_of_notMem hz, sub_zero, norm_zero]
      exact norm_nonneg _
  refine hle.trans ?_
  have hSu : ‖S u‖ ≤ ‖S‖ := (S.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu1)
  rw [norm_smul, Real.norm_of_nonneg hε, mul_assoc, lipConst]
  gcongr
  calc _ ≤ s * (‖κ‖ + ‖u‖ + ‖S u‖) + ‖u - v‖ + ‖S (u - v)‖ := by
        refine (norm_add₃_le).trans ?_
        rw [hn, hn, norm_smul, Real.norm_of_nonneg hs]
        gcongr
        exact (norm_add₃_le).trans_eq (by rw [hn, hn])
    _ ≤ s * (‖κ‖ + 1 + ‖S‖) + ‖u - v‖ + ‖S‖ * ‖u - v‖ := by
        gcongr
        exact S.le_opNorm _
    _ ≤ _ := add_mul_add_mul_le hC (norm_nonneg _) (norm_nonneg _) (by positivity) (by positivity)

omit [InnerProductSpace ℂ E] in
/-- The fixed points of maps `Φ c` of a small ball of `X`, for `‖c‖ ≤ 1 / 2`, which are Lipschitz in
both variables with a small constant and satisfy `Φ 0 0 = 0`. -/
private theorem exists_forall_apply_eq_self {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {r K : ℝ} (hr : 0 < r) (hr2 : r ≤ 2⁻¹) (hK : 0 ≤ K) (hKr : K ≤ r) {Φ : E → X → X}
    (hΦ : ∀ c c' u v, ‖c‖ ≤ 2⁻¹ → ‖c'‖ ≤ 2⁻¹ → ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖Φ c u - Φ c' v‖ ≤ K * (‖c - c'‖ + ‖u - v‖)) (hΦ0 : Φ 0 0 = 0) :
    ∃ w : E → X, (∀ c, ‖c‖ ≤ 2⁻¹ → ‖w c‖ ≤ r ∧ Φ c (w c) = w c) ∧
      (∀ c c', ‖c‖ ≤ 2⁻¹ → ‖c'‖ ≤ 2⁻¹ → ‖w c - w c'‖ ≤ 2 * K * ‖c - c'‖) ∧ w 0 = 0 := by
  simp only [← mem_closedBall_zero_iff (E := X) (r := r),
    ← mem_closedBall_zero_iff (E := E) (r := 2⁻¹)] at hΦ ⊢
  have h0 : (0 : E) ∈ closedBall (0 : E) 2⁻¹ := mem_closedBall_self (by norm_num)
  have h0' : (0 : X) ∈ closedBall (0 : X) r := mem_closedBall_self hr.le
  have hmaps (c : E) (hc : c ∈ closedBall 0 2⁻¹) :
      MapsTo (Φ c) (closedBall 0 r) (closedBall 0 r) := fun u hu ↦ by
    have h := hΦ c 0 u 0 hc h0 hu h0'
    rw [hΦ0, sub_zero, sub_zero, sub_zero] at h
    rw [mem_closedBall_zero_iff] at hc hu ⊢
    exact h.trans ((mul_le_mul_of_nonneg_right hKr (by positivity)).trans
      (mul_le_of_le_one_right hr.le (by linarith)))
  obtain ⟨w, hlip, hw⟩ := exists_lipschitzOnWith_forall_fixedPt (T := Φ) (K := 2⁻¹) (C := K)
    (isClosed_closedBall (x := (0 : X)) (ε := r)).isComplete ⟨0, h0'⟩ (by norm_num) hmaps
    (fun c hc u hu v hv ↦ by
      have h := hΦ c c u v hc hc hu hv
      rw [sub_self, norm_zero, zero_add] at h
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_ofNat]
      exact h.trans (mul_le_mul_of_nonneg_right (hKr.trans hr2) (norm_nonneg _)))
    fun c hc c' hc' u hu ↦ by simpa [dist_eq_norm] using hΦ c c' u u hc hc' hu hu
  refine ⟨w, fun c hc ↦ ⟨(hw c hc).1, (hw c hc).2.1⟩, fun c c' hc hc' ↦ ?_,
    ((hw 0 h0).2.2 0 h0' hΦ0).symm⟩
  have h := hlip.dist_le_mul c hc c' hc'
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (div_nonneg hK (by norm_num))] at h
  exact h.trans_eq (by ring)

/-- A solution of the fixed-point equation, cut off to the disc. -/
private theorem exists_memLp_indicator_ae_eq {c : E} {v : Lp E p (volume : Measure ℂ)}
    (hv1 : ‖v‖ ≤ 1) (hv : v =ᵐ[volume] rightSide S N c v) :
    ∃ hh : MemLp ((ball (0 : ℂ) 1).indicator v) p volume,
      eLpNorm ((ball (0 : ℂ) 1).indicator v) p volume ≤ 1 ∧
      (ball (0 : ℂ) 1).indicator v =ᵐ[volume] (ball 0 1).indicator fun z ↦
        N z (c + cauchyTransform ((ball (0 : ℂ) 1).indicator v) z)
          ((ball (0 : ℂ) 1).indicator v z) (S (hh.toLp _) z) := by
  -- The fixed point vanishes off the disc, so it agrees with its part in the disc.
  have hind : (ball (0 : ℂ) 1).indicator v =ᵐ[volume] v := by
    filter_upwards [hv] with z hz
    by_cases h : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hz, rightSide, indicator_of_notMem h]
  have hh := memLp_indicator_ball (Lp.memLp v)
  have hhv : hh.toLp _ = v := Lp.ext (hh.coeFn_toLp.trans hind)
  refine ⟨hh, ?_, ?_⟩
  · rw [eLpNorm_congr_ae hind, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hv1
  · rw [hhv]
    filter_upwards [hv] with z hz
    by_cases h : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
      exact hz.trans (by rw [rightSide, indicator_of_mem h, discCauchy])
    · rw [indicator_of_notMem h, indicator_of_notMem h]

end Contraction

/-- **A nonlinear Cauchy–Riemann equation with small Lipschitz constant.** Let `2 < p < ∞`. There
are constants `ε₀ > 0` and `C`, depending on `p` and `E` only, with the following property. Let
`N : ℂ → E → E → E → E` satisfy `N(z, 0, 0, 0) = 0` and the Lipschitz bound with constant `ε ≤ ε₀`
of the module docstring for `z` in the unit disc, and let `N(z, g(z), h(z), k(z))` be measurable on
the disc for continuous `g` bounded there by `1` and measurable `h`, `k`. Then for every
`‖c‖ ≤ 1/2` there is `h_c ∈ Lᵖ`, of norm at most `1`, vanishing off the unit disc, such that
`h_c = N(z, c + T h_c, h_c, B h_c)` almost everywhere on the disc, for the Cauchy transform `T` and
the Beurling operator `B`. So `g_c = c + T h_c` solves `∂bar g = N(z, g, ∂bar g, ∂g)`. On the disc
`‖g_c‖ ≤ 1` and `‖T h_c - T h_{c'}‖ ≤ C ε ‖c - c'‖`, and `T h_0 = 0` there. -/
theorem exists_pos_forall_exists_ae_eq_indicator_apply_add_cauchyTransform (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (hp : 2 < p) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℂ → E → E → E → E) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ g h k : ℂ → E, Continuous g → (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) →
        AEStronglyMeasurable h volume → AEStronglyMeasurable k volume →
        AEStronglyMeasurable (fun z ↦ N z (g z) (h z) (k z)) (volume.restrict (ball 0 1))) →
      (∀ z ∈ ball (0 : ℂ) 1, N z 0 0 0 = 0) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ g g' h h' k k' : E, ‖g‖ ≤ 1 → ‖g'‖ ≤ 1 →
        ‖N z g h k - N z g' h' k'‖ ≤
          ε * (‖g - g'‖ * (1 + ‖h‖ + ‖k‖) + ‖h - h'‖ + ‖k - k'‖)) →
      ∃ h : E → ℂ → E,
        (∀ c, ‖c‖ ≤ 2⁻¹ → ∃ hh : MemLp (h c) p volume, eLpNorm (h c) p volume ≤ 1 ∧
          support (h c) ⊆ closedBall 0 1 ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖c + cauchyTransform (h c) z‖ ≤ 1) ∧
          h c =ᵐ[volume] (ball 0 1).indicator fun z ↦ N z (c + cauchyTransform (h c) z) (h c z)
            (beurlingLp p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp) hp_top (hh.toLp _) z)) ∧
        (∀ c c', ‖c‖ ≤ 2⁻¹ → ‖c'‖ ≤ 2⁻¹ → ∀ z ∈ ball (0 : ℂ) 1,
          ‖cauchyTransform (h c) z - cauchyTransform (h c') z‖ ≤ C * ε * ‖c - c'‖) ∧
        ∀ z ∈ ball (0 : ℂ) 1, cauchyTransform (h 0) z = 0 := by
  classical
  obtain ⟨C, hC, hCu⟩ := exists_norm_discCauchy_le E hp
  set S := beurlingLp (F := E) p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp) hp_top
  have hL := lipConst_pos (S := S) hC
  -- The contraction runs on the ball of radius `r` of `Lᵖ`, on which `T u` is at most `1/2`.
  set r := (2 * (1 + C))⁻¹
  have hr : 0 < r := by positivity
  have hrC : C * r ≤ 2⁻¹ := by
    rw [show C * r = C / (1 + C) * 2⁻¹ by simp only [r]; field_simp]
    exact mul_le_of_le_one_left (by norm_num) ((div_le_one (by positivity)).2 (by linarith))
  have hr2 : r ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
  refine ⟨r / lipConst S C, div_pos hr hL, 2 * C * lipConst S C, by positivity,
    fun N ε hε hεr hmeas hN0 hN ↦ ?_⟩
  have hbd {c : E} (hc : ‖c‖ ≤ 2⁻¹) {u : Lp E p (volume : Measure ℂ)} (hu : ‖u‖ ≤ r) (z : ℂ)
      (hz : z ∈ ball (0 : ℂ) 1) : ‖c + discCauchy u z‖ ≤ 1 := by
    have h := (hCu u z hz).trans ((mul_le_mul_of_nonneg_left hu hC).trans hrC)
    linarith [norm_add_le c (discCauchy u z)]
  let Φ (c : E) (u : Lp E p (volume : Measure ℂ)) : Lp E p (volume : Measure ℂ) :=
    if h : MemLp (rightSide S N c u) p volume then h.toLp _ else 0
  have hΦ {c : E} (hc : ‖c‖ ≤ 2⁻¹) {u : Lp E p (volume : Measure ℂ)} (hu : ‖u‖ ≤ r) :
      Φ c u =ᵐ[volume] rightSide S N c u := by
    have h := memLp_rightSide (S := S) hp hmeas hN0 hε hN (hbd hc hu)
    simp only [Φ, h, ↓reduceDIte]
    exact h.coeFn_toLp
  have hT0 : discCauchy (0 : Lp E p (volume : Measure ℂ)) = 0 := by
    simpa using discCauchy_sub hp (0 : Lp E p (volume : Measure ℂ)) 0
  have hΦ0 : Φ 0 0 = 0 := by
    refine Lp.ext ((hΦ (by simp) (by simpa using hr.le)).trans ?_)
    filter_upwards [Lp.coeFn_zero E p (volume : Measure ℂ)] with z hz
    by_cases hzD : z ∈ ball (0 : ℂ) 1
    · rw [rightSide, indicator_of_mem hzD, map_zero, hz, hT0]
      simpa using hN0 z hzD
    · rw [rightSide, indicator_of_notMem hzD, hz, Pi.zero_apply]
  obtain ⟨w, hw, hlip, hw0⟩ := exists_forall_apply_eq_self hr hr2 (mul_nonneg hε hL.le)
    ((le_div_iff₀ hL).1 hεr) (fun c c' u v hc hc' hu hv ↦ norm_rightSide_sub_le hp hε hC hCu hN
      (hu.trans (hr2.trans (by norm_num))) (hbd hc hu) (hbd hc' hv) (hΦ hc hu) (hΦ hc' hv)) hΦ0
  refine ⟨fun c ↦ (ball 0 1).indicator (w c), fun c hc ↦ ?_, fun c c' hc hc' z hz ↦ ?_,
    fun z _ ↦ ?_⟩
  · obtain ⟨hh, h1, h2⟩ := exists_memLp_indicator_ae_eq (S := S) (N := N) (c := c) (v := w c)
      ((hw c hc).1.trans (hr2.trans (by norm_num)))
      (by simpa only [(hw c hc).2] using hΦ hc (hw c hc).1)
    exact ⟨hh, h1, support_indicator_ball _, hbd hc (hw c hc).1, h2⟩
  · have hT := congrFun (discCauchy_sub hp (w c) (w c')) z
    rw [Pi.sub_apply] at hT
    beta_reduce
    rw [← discCauchy, ← discCauchy, ← hT]
    calc _ ≤ C * (2 * (ε * lipConst S C) * ‖c - c'‖) :=
          (hCu _ z hz).trans (by gcongr; exact hlip c c' hc hc')
      _ = 2 * C * lipConst S C * ε * ‖c - c'‖ := by ring
  · exact congrFun ((congrArg (fun v : Lp E p (volume : Measure ℂ) ↦ discCauchy v) hw0).trans hT0) z

end TauCeti
