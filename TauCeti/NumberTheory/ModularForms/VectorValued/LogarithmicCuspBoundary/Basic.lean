/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Shift
public import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial

/-!
# Boundary behaviour of logarithmic cusp blocks

A logarithmic cusp block multiplies a shifted meromorphic germ by a nilpotent operator
exponential. Its boundary behaviour controls polynomial factors in vector-valued modular
functions near a cusp.

## Main results

* `boundedAtFilter_logarithmicCuspBlock_iff` classifies boundedness in a closed strip.
* `tendsto_logarithmicCuspBlock_zero_iff` detects decay at finite meromorphic order.
* `tendsto_logarithmicCuspBlock_iff` gives every finite limit and its value.
* `logarithmicCuspBlock_eventuallyEq_zero` treats infinite meromorphic order.

## References

* Marvin Knopp and Geoffrey Mason, *Logarithmic vector-valued modular forms* (2009),
  [arXiv:0910.3976v1](https://arxiv.org/abs/0910.3976v1), §2.2, Lemma 2.1, Theorem 2.2
  and Lemma 2.3, pp. 4–6, for the polynomial and logarithmic expansions of modified
  Jordan blocks.
-/

open scoped Topology
open Filter Function Asymptotics Complex NormedSpace ContinuousLinearMap
open TauCeti.Complex.HadamardThreeLines
open Complex.HadamardThreeLines (verticalClosedStrip)
open TauCeti.Periodic (qParam_add qParam_zpow norm_qParam_mul)

namespace TauCeti.UpperHalfPlane

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A shifted meromorphic germ with a logarithmic operator factor, evaluated at a strip point. -/
public def logarithmicCuspBlock (w : ℝ) (r : ℂ) (N : V →L[ℂ] V)
    (G : ℂ → V) (z : ℂ) : V :=
  Periodic.qParam w (r * z) •
    (NormedSpace.exp (((2 * Real.pi * I / w) * z) • N)) (G (Periodic.qParam w z))

/-- The scalar and operator factors in a logarithmic cusp block. -/
public theorem logarithmicCuspBlock_apply (w : ℝ) (r : ℂ) (N : V →L[ℂ] V)
    (G : ℂ → V) (z : ℂ) :
    logarithmicCuspBlock w r N G z =
      Periodic.qParam w (r * z) •
        (NormedSpace.exp (((2 * Real.pi * I / w) * z) • N)) (G (Periodic.qParam w z)) :=
  (rfl)

private theorem tendsto_ofComplex_strip (a b : ℝ) :
    Tendsto _root_.UpperHalfPlane.ofComplex (atImInftyInStrip a b)
      (_root_.UpperHalfPlane.atImInfty ⊓
        𝓟 {z : _root_.UpperHalfPlane | z.re ∈ Set.Icc a b}) := by
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · rw [_root_.UpperHalfPlane.atImInfty, tendsto_comap_iff]
    refine (tendsto_comap.mono_left (atImInftyInStrip_le_comap_im a b)).congr' ?_
    filter_upwards [eventually_le_im_atImInftyInStrip a b 1] with z hz
    rw [Function.comp_apply, _root_.UpperHalfPlane.ofComplex_apply_of_im_pos
      (zero_lt_one.trans_le hz)]
    rfl
  · rw [tendsto_principal]
    filter_upwards [eventually_le_im_atImInftyInStrip a b 1,
      eventually_mem_verticalClosedStrip_atImInftyInStrip a b] with z hz hs
    rw [_root_.UpperHalfPlane.ofComplex_apply_of_im_pos (zero_lt_one.trans_le hz)]
    exact hs

private theorem eventuallyEq_coe_ofComplex_strip (a b : ℝ) :
    (fun z : ℂ ↦ (_root_.UpperHalfPlane.ofComplex z : ℂ)) =ᶠ[atImInftyInStrip a b] id := by
  filter_upwards [eventually_le_im_atImInftyInStrip a b 1] with z hz
  rw [_root_.UpperHalfPlane.ofComplex_apply_of_im_pos (zero_lt_one.trans_le hz)]
  rfl

private theorem exp_isBigO_im_pow {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    (c : ℂ) (a b : ℝ) :
    (fun z : ℂ ↦ NormedSpace.exp ((c * z) • N)) =O[atImInftyInStrip a b]
      fun z ↦ z.im ^ k := by
  have ht := tendsto_ofComplex_strip a b
  have heq := eventuallyEq_coe_ofComplex_strip a b
  have hz : (fun z : ℂ ↦ z) =O[atImInftyInStrip a b] fun z ↦ z.im :=
    ((isBigO_coe_im_strip a b).comp_tendsto ht).congr' heq (heq.fun_comp Complex.im)
  have hs : (fun z : ℂ ↦ (c * z) • N) =O[atImInftyInStrip a b] fun z ↦ z.im :=
    ((toSpanSingleton ℂ N).isBigOTVS_fun_comp.isBigO.trans
      (hz.const_mul_left c)).congr_left (fun _ ↦ rfl)
  have hsum :
      (∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) •
        (fun z : ℂ ↦ ((c * z) • N) ^ j)) =O[atImInftyInStrip a b] fun z ↦ z.im ^ k :=
    IsBigO.sum fun j hj ↦
      let hp := (isBigO_im_pow_of_le (Finset.mem_range.mp hj).le).comp_tendsto
        (ht.mono_right inf_le_left)
      ((hs.pow j).trans (hp.congr' (heq.fun_comp (fun z : ℂ ↦ z.im ^ j))
        (heq.fun_comp (fun z : ℂ ↦ z.im ^ k)))).const_smul_left ((j.factorial : ℂ)⁻¹)
  refine hsum.congr_left fun z ↦ ?_
  simpa only [Finset.sum_apply, Pi.smul_apply] using
    (NormedSpace.exp_eq_sum_of_pow_eq_zero ℂ
      (show ((c * z) • N) ^ k = 0 by simp [smul_pow, hN])).symm

private theorem tendsto_smul_of_isBigO_im_pow {w : ℝ} (hw : 0 < w) {s : ℂ}
    (hs : 0 < s.re) {a b : ℝ} (hab : a ≤ b) {k : ℕ} {F : ℂ → V}
    (hF : F =O[atImInftyInStrip a b] fun z ↦ z.im ^ k) :
    Tendsto (fun z ↦ Periodic.qParam w (s * z) • F z) (atImInftyInStrip a b) (𝓝 0) := by
  let ε : ℝ := s.re / 2
  have hε : 0 < ε := half_pos hs
  have hr : 0 ≤ (s - (ε : ℂ)).re := by
    simp only [sub_re, ofReal_re, ε]
    linarith
  have hq := (boundedAtFilter_qParam_mul_iff hw hab (s - (ε : ℂ))).2 hr
  rw [BoundedAtFilter] at hq
  have hrate : 0 < 2 * Real.pi * ε / w :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hε) hw
  have hheight : Tendsto Complex.im (atImInftyInStrip a b) atTop :=
    tendsto_comap.mono_left (atImInftyInStrip_le_comap_im a b)
  have hdecay : Tendsto (fun z : ℂ ↦ Real.exp (-(2 * Real.pi * ε / w) * z.im) *
      z.im ^ k) (atImInftyInStrip a b) (𝓝 0) := by
    have h :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) _ hrate).comp hheight
    simpa only [Function.comp_def, Real.rpow_natCast, mul_comm] using h
  have hqε : (fun z : ℂ ↦ Periodic.qParam w ((ε : ℂ) * z)) =O[atImInftyInStrip a b]
      fun z ↦ Real.exp (-(2 * Real.pi * ε / w) * z.im) := by
    apply IsBigO.of_bound 1
    apply Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, norm_qParam_mul,
      ofReal_re, ofReal_im, zero_mul, add_zero]
    apply le_of_eq
    congr 1
    ring
  have hprod := hq.mul hqε
  have hsplit (z : ℂ) : Periodic.qParam w (s * z) =
      Periodic.qParam w ((s - (ε : ℂ)) * z) * Periodic.qParam w ((ε : ℂ) * z) := by
    rw [← qParam_add, ← add_mul, sub_add_cancel]
  have hO : (fun z ↦ Periodic.qParam w (s * z) • F z) =O[atImInftyInStrip a b]
      fun z ↦ Real.exp (-(2 * Real.pi * ε / w) * z.im) * z.im ^ k := by
    simpa only [Pi.one_apply, one_mul, smul_eq_mul, ← hsplit] using hprod.smul hF
  exact hO.trans_tendsto hdecay

private theorem eventuallyEq_logarithmicCuspBlock {G : ℂ → V} {n : ℤ}
    (hG : MeromorphicAt G 0) (hn : meromorphicOrderAt G 0 = n)
    {w : ℝ} (hw : 0 < w) (r : ℂ) (N : V →L[ℂ] V) (a b : ℝ) :
    ∃ u : ℂ → V, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      meromorphicTrailingCoeffAt G 0 = u 0 ∧
      logarithmicCuspBlock w r N G =ᶠ[atImInftyInStrip a b] fun z ↦
        Periodic.qParam w (((n : ℂ) + r) * z) •
          (NormedSpace.exp (((2 * Real.pi * I / w) * z) • N)) (u (Periodic.qParam w z)) := by
  obtain ⟨u, hu, hu0, heq⟩ := (meromorphicOrderAt_eq_int_iff hG).1 hn
  refine ⟨u, hu, hu0, hu.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hu0 heq, ?_⟩
  filter_upwards [(tendsto_qParam_atImInftyInStrip hw a b).eventually heq] with z hz
  rw [logarithmicCuspBlock_apply, hz, sub_zero, map_smul, smul_smul]
  have hpow : Periodic.qParam w z ^ n = Periodic.qParam w ((n : ℂ) * z) := by
    rw [qParam_zpow, Periodic.qParam]
    congr 1
    ring
  rw [hpow, ← qParam_add, ← add_mul, add_comm r]

/-- A germ of infinite meromorphic order has an eventually vanishing logarithmic cusp block. -/
public theorem logarithmicCuspBlock_eventuallyEq_zero {G : ℂ → V}
    (hG : meromorphicOrderAt G 0 = ⊤) {w : ℝ} (hw : 0 < w)
    (r : ℂ) (N : V →L[ℂ] V) (a b : ℝ) :
    logarithmicCuspBlock w r N G =ᶠ[atImInftyInStrip a b] 0 := by
  filter_upwards [(tendsto_qParam_atImInftyInStrip hw a b).eventually
    (meromorphicOrderAt_eq_top_iff.mp hG)] with z hz
  simp [logarithmicCuspBlock_apply, hz]

variable [CompleteSpace V]

private theorem exp_orbit_bounded_iff {N : V →L[ℂ] V} {k : ℕ} (hN : N ^ k = 0)
    {a b : ℝ} (hab : a ≤ b) {c : ℂ} (hc : c ≠ 0) (v : V) :
    BoundedAtFilter (atImInftyInStrip a b)
      (fun z ↦ (NormedSpace.exp ((c * z) • N)) v) ↔ N v = 0 := by
  constructor
  · intro hb
    by_contra hv
    have hk : 1 < k := by
      by_contra hk
      interval_cases k
      · have hone : (1 : V →L[ℂ] V) = 0 := by simpa using hN
        have hv0 : v = 0 := by simpa using congrArg (fun A : V →L[ℂ] V ↦ A v) hone
        exact hv (by simp [hv0])
      · exact hv (by simpa using congrArg (fun A : V →L[ℂ] V ↦ A v) hN)
    obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℂ (N v) (norm_ne_zero_iff.mpr hv)
    let P : Polynomial ℂ := ∑ j ∈ Finset.range k,
      Polynomial.C (((j.factorial : ℂ)⁻¹ * c ^ j) * φ ((N ^ j) v)) * Polynomial.X ^ j
    have hP (z : ℂ) : P.eval z = φ ((NormedSpace.exp ((c * z) • N)) v) := by
      rw [NormedSpace.exp_eq_sum_of_pow_eq_zero ℂ
        (show ((c * z) • N) ^ k = 0 by simp [smul_pow, hN])]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, sum_apply, smul_pow, smul_apply, map_sum,
        map_smul, smul_eq_mul, mul_pow]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hcoeff : P.coeff 1 ≠ 0 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single 1]
      · simp [hφ, hc, hv]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp [hk]
    have hdeg : 0 < P.degree :=
      lt_of_lt_of_le (by norm_num) (Polynomial.le_degree_of_ne_zero hcoeff)
    have hφb : (fun z ↦ φ ((NormedSpace.exp ((c * z) • N)) v)) =O[atImInftyInStrip a b]
        fun _ ↦ (1 : ℝ) := (φ.isBigO_comp _ _).trans hb
    have hPb : IsBoundedUnder (· ≤ ·) (atImInftyInStrip a b) (fun z ↦ ‖P.eval z‖) := by
      simpa only [hP, Function.comp_def] using hφb.isBoundedUnder_le
    have hz : Tendsto (fun z : ℂ ↦ ‖z‖) (atImInftyInStrip a b) atTop := by
      exact tendsto_atTop.2 fun M ↦
        (eventually_le_im_atImInftyInStrip a b M).mono fun z hz ↦
          hz.trans (le_abs_self _ |>.trans (Complex.abs_im_le_norm z))
    let := neBot_atImInftyInStrip hab
    exact not_isBoundedUnder_of_tendsto_atTop (P.tendsto_norm_atTop hdeg hz) hPb
  · intro hv
    have h (z : ℂ) : (NormedSpace.exp ((c * z) • N)) v = v :=
      exp_apply_of_apply_eq_zero (by simp [hv])
    simpa only [BoundedAtFilter, Pi.one_def, h] using (tendsto_const_nhds (x := v)).isBigO_one
      (l := atImInftyInStrip a b) ℝ

omit [CompleteSpace V] in
private theorem qParam_mul_qParam_neg (w : ℝ) (s z : ℂ) :
    Periodic.qParam w (-s * z) * Periodic.qParam w (s * z) = 1 := by
  rw [← qParam_add, neg_mul, neg_add_cancel]
  simp [Periodic.qParam]

omit [CompleteSpace V] in
private theorem eq_zero_of_tendsto_qParam_smul {w : ℝ} (hw : 0 < w)
    {a b : ℝ} (hab : a ≤ b) {s : ℂ} (hs : s.re = 0) {v L : V} (hv : v ≠ 0)
    (hL : Tendsto (fun z ↦ Periodic.qParam w (s * z) • v)
      (atImInftyInStrip a b) (𝓝 L)) : s = 0 := by
  let := neBot_atImInftyInStrip hab
  have he := isClosedEmbedding_smul_left (𝕜 := ℂ) hv
  have hmem : L ∈ Set.range (fun x : ℂ ↦ x • v) :=
    he.isClosed_range.mem_of_tendsto hL (Eventually.of_forall fun z ↦ ⟨_, rfl⟩)
  obtain ⟨l, rfl⟩ := hmem
  have ht : Tendsto (fun z ↦ Periodic.qParam w (s * z))
      (atImInftyInStrip a b) (𝓝 l) := he.tendsto_nhds_iff.2 hL
  have ho : meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) 0 = (0 : ℤ) := by
    simp [meromorphicOrderAt_const]
  have hlim : ∃ L, Tendsto (complexShiftCuspPullback w s (fun _ ↦ 1))
      (atImInftyInStrip a b) (𝓝 L) :=
    ⟨l, ht.congr fun z ↦ by simp [complexShiftCuspPullback_apply]⟩
  simpa using (exists_tendsto_complexShiftCuspPullback_iff
    analyticAt_const.meromorphicAt ho hw hab s (by simpa using hs)).1 hlim

private theorem not_boundedAtFilter_qParam_smul_exp_apply_of_re_neg
    {w : ℝ} (hw : 0 < w) {a b : ℝ} (hab : a ≤ b) {s : ℂ} (hneg : s.re < 0)
    {N : V →L[ℂ] V} {k : ℕ} (hk : N ^ k = 0) (c : ℂ)
    {U : ℂ → V} {v : V} (hu0 : v ≠ 0) (hU : Tendsto U (atImInftyInStrip a b) (𝓝 v)) :
    let l := atImInftyInStrip a b
    let E := fun z : ℂ ↦ NormedSpace.exp ((c * z) • N)
    let F := fun z : ℂ ↦ Periodic.qParam w (s * z) • E z (U z)
    ¬ BoundedAtFilter l F := by
  intro l E F
  let := neBot_atImInftyInStrip hab
  intro h
  let A := fun z : ℂ ↦ NormedSpace.exp (((-c) * z) • N)
  have hA : A =O[l] fun z ↦ z.im ^ k := exp_isBigO_im_pow hk (-c) a b
  have hAF : (fun z ↦ A z (F z)) =O[l] fun z ↦ z.im ^ k := by
    simpa only [ContinuousLinearMap.smul_def, Pi.one_apply, mul_one, smul_eq_mul] using
      hA.smul h
  have ht := tendsto_smul_of_isBigO_im_pow hw
    (show 0 < (-s).re by simpa using hneg) hab hAF
  have hcancel (z : ℂ) : Periodic.qParam w (-s * z) • A z (F z) = U z := by
    have hAexp : A z (E z (U z)) = U z := by
      have hinv := ((c * z) • N).expEquiv.symm_apply_apply (U z)
      simpa only [expEquiv_symm_apply, expEquiv_apply, neg_mul, neg_smul, A, E] using hinv
    rw [show F z = Periodic.qParam w (s * z) • E z (U z) from rfl,
      map_smul, smul_smul, qParam_mul_qParam_neg, one_smul, hAexp]
  exact hu0 (tendsto_nhds_unique hU (ht.congr hcancel))

omit [CompleteSpace V] in
private theorem tendsto_exp_apply_sub_zero
    {w : ℝ} (hw : 0 < w) {a b : ℝ} (hab : a ≤ b) {u : ℂ → V} (hu : AnalyticAt ℂ u 0)
    {E : ℂ → V →L[ℂ] V} {k : ℕ}
    (hE : E =O[atImInftyInStrip a b] fun z ↦ z.im ^ k) :
    let l := atImInftyInStrip a b
    let U := fun z ↦ u (Periodic.qParam w z)
    Tendsto (fun z ↦ E z (U z - u 0)) l (𝓝 0) := by
  intro l U
  have hq := tendsto_qParam_atImInftyInStrip hw a b
  have hO : (fun z ↦ U z - u 0) =O[l] (fun z ↦ Periodic.qParam w z) := by
    simpa only [sub_zero, U, Function.comp_def] using
      hu.differentiableAt.isBigO_sub.comp_tendsto (hq.mono_right nhdsWithin_le_nhds)
  have hpow : (fun z : ℂ ↦ ((z.im ^ k : ℝ) : ℂ)) =O[l] (fun z ↦ z.im ^ k) :=
    IsBigO.of_bound 1 <| Eventually.of_forall fun z ↦ by simp
  have hpoly := tendsto_smul_of_isBigO_im_pow hw
    (s := 1) (by norm_num : 0 < (1 : ℂ).re) hab hpow
  have hprod := tendsto_zero_iff_norm_tendsto_zero.1 hpoly
  have hbound : (fun z ↦ E z (U z - u 0)) =O[l]
      (fun z ↦ z.im ^ k * ‖Periodic.qParam w z‖) := by
    simpa only [ContinuousLinearMap.smul_def, smul_eq_mul] using hE.smul hO.norm_right
  apply hbound.norm_right.trans_tendsto
  rw [show (fun z : ℂ ↦ ‖z.im ^ k * ‖Periodic.qParam w z‖‖) =
      fun z ↦ ‖Periodic.qParam w z‖ * ‖z.im ^ k‖ by
    funext z
    rw [norm_mul, norm_norm, mul_comm]]
  simpa only [one_mul, norm_smul, norm_real] using hprod

private theorem qParam_smul_exp_apply_limits_of_re_eq_zero
    {w : ℝ} (hw : 0 < w) {a b : ℝ} (hab : a ≤ b) {s : ℂ} (hs : s.re = 0)
    {N : V →L[ℂ] V} {k : ℕ} (hk : N ^ k = 0) {c : ℂ} (hc : c ≠ 0)
    {U : ℂ → V} {v : V} (hv0 : v ≠ 0)
    (hrem : Tendsto (fun z ↦ (NormedSpace.exp ((c * z) • N)) (U z - v))
      (atImInftyInStrip a b) (𝓝 0)) :
    let l := atImInftyInStrip a b
    let E := fun z : ℂ ↦ NormedSpace.exp ((c * z) • N)
    let F := fun z : ℂ ↦ Periodic.qParam w (s * z) • E z (U z)
    (BoundedAtFilter l F ↔ N v = 0) ∧
      (∀ L, Tendsto F l (𝓝 L) ↔ s = 0 ∧ N v = 0 ∧ L = v) := by
  intro l E F
  let := neBot_atImInftyInStrip hab
  have hq := (boundedAtFilter_qParam_mul_iff hw hab s).2 hs.ge
  have hqinv := (boundedAtFilter_qParam_mul_iff hw hab (-s)).2 (by simp [hs])
  have hb : BoundedAtFilter l F ↔ N v = 0 := by
    rw [← exp_orbit_bounded_iff hk hab hc v]
    constructor
    · intro h
      have hiv : BoundedAtFilter l (fun z ↦ E z (U z)) := by
        have he (z : ℂ) : Periodic.qParam w (-s * z) • F z = E z (U z) := by
          simp only [F, smul_smul, qParam_mul_qParam_neg, one_smul]
        simpa only [BoundedAtFilter, Pi.one_def, he, smul_eq_mul, mul_one] using
          IsBigO.smul hqinv h
      simpa only [BoundedAtFilter, Pi.one_def, map_sub, sub_sub_cancel, E] using
        IsBigO.sub hiv (hrem.isBigO_one ℝ)
    · intro h
      have hU : BoundedAtFilter l (fun z ↦ E z (U z)) := by
        simpa only [BoundedAtFilter, Pi.one_def, map_sub, sub_add_cancel, E] using
          (hrem.isBigO_one ℝ).add h
      simpa only [BoundedAtFilter, Pi.one_def, F, smul_eq_mul, mul_one] using IsBigO.smul hq hU
  refine ⟨hb, fun L ↦ ?_⟩
  have hphase (hv : N v = 0) :
      Tendsto F l (𝓝 L) ↔ Tendsto (fun z ↦ Periodic.qParam w (s * z) • v) l (𝓝 L) := by
    have hfix (z : ℂ) : E z v = v := exp_apply_of_apply_eq_zero (by simp [hv])
    have herr : Tendsto
        (fun z ↦ F z - Periodic.qParam w (s * z) • v) l (𝓝 0) := by
      have hsmall : (fun z ↦ Periodic.qParam w (s * z) • E z (U z - v)) =o[l]
          (fun _ ↦ (1 : ℝ)) := by
        simpa only [Pi.one_apply, smul_eq_mul, mul_one] using
          hq.smul_isLittleO ((isLittleO_one_iff ℝ).2 hrem)
      simpa only [F, map_sub, hfix, smul_sub] using (isLittleO_one_iff ℝ).1 hsmall
    constructor
    · intro h
      simpa only [sub_sub_cancel, sub_zero] using h.sub herr
    · intro h
      simpa only [sub_add_cancel, zero_add] using herr.add h
  constructor
  · intro h
    have hv := hb.1 (h.isBigO_one ℝ)
    have hqL := (hphase hv).1 h
    have hs0 := eq_zero_of_tendsto_qParam_smul hw hab hs hv0 hqL
    refine ⟨hs0, hv, tendsto_nhds_unique hqL ?_⟩
    simp [hs0, Periodic.qParam]
  · rintro ⟨hs0, hv, rfl⟩
    apply (hphase hv).2
    simp [hs0, Periodic.qParam]

private theorem logarithmicCuspBlock_limits {G : ℂ → V} (hG : MeromorphicAt G 0)
    {n : ℤ} (hn : meromorphicOrderAt G 0 = n) {w : ℝ} (hw : 0 < w)
    (r : ℂ) {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) :
    let s : ℂ := (n : ℂ) + r
    let v := meromorphicTrailingCoeffAt G 0
    let B := logarithmicCuspBlock w r N G
    (BoundedAtFilter (atImInftyInStrip a b) B ↔
      0 < s.re ∨ s.re = 0 ∧ N v = 0) ∧
    (∀ L, Tendsto B (atImInftyInStrip a b) (𝓝 L) ↔
      (0 < s.re ∧ L = 0) ∨ (s = 0 ∧ N v = 0 ∧ L = v)) := by
  obtain ⟨k, hk⟩ := hN
  obtain ⟨u, hu, hu0, hcoeff, heq⟩ := eventuallyEq_logarithmicCuspBlock hG hn hw r N a b
  dsimp only
  rw [hcoeff]
  let s : ℂ := (n : ℂ) + r
  let c : ℂ := 2 * Real.pi * I / w
  let E := fun z : ℂ ↦ NormedSpace.exp ((c * z) • N)
  let U := fun z : ℂ ↦ u (Periodic.qParam w z)
  let F := fun z : ℂ ↦ Periodic.qParam w (s * z) • E z (U z)
  let l := atImInftyInStrip a b
  let := neBot_atImInftyInStrip hab
  have heq' : logarithmicCuspBlock w r N G =ᶠ[l] F := heq
  have hU : Tendsto U l (𝓝 (u 0)) :=
    hu.continuousAt.tendsto.comp
      ((tendsto_qParam_atImInftyInStrip hw a b).mono_right nhdsWithin_le_nhds)
  have hE : E =O[l] fun z ↦ z.im ^ k := exp_isBigO_im_pow hk c a b
  have hEU : (fun z ↦ E z (U z)) =O[l] fun z ↦ z.im ^ k := by
    simpa only [ContinuousLinearMap.smul_def, mul_one, smul_eq_mul] using
      hE.smul (hU.isBigO_one ℝ)
  suffices h :
      (BoundedAtFilter l F ↔ 0 < s.re ∨ s.re = 0 ∧ N (u 0) = 0) ∧
      (∀ L, Tendsto F l (𝓝 L) ↔
        (0 < s.re ∧ L = 0) ∨ (s = 0 ∧ N (u 0) = 0 ∧ L = u 0)) by
    exact ⟨(isBigO_congr heq' EventuallyEq.rfl).trans h.1,
      fun L ↦ (tendsto_congr' heq').trans (h.2 L)⟩
  rcases lt_trichotomy s.re 0 with hneg | hzero | hpos
  · have hb : ¬ BoundedAtFilter l F :=
      not_boundedAtFilter_qParam_smul_exp_apply_of_re_neg hw hab hneg hk c hu0 hU
    refine ⟨?_, fun L ↦ ?_⟩
    · simp [hb, hneg.not_gt, hneg.ne]
    · have ht : ¬ Tendsto F l (𝓝 L) := fun h ↦ hb (h.isBigO_one ℝ)
      have hs : s ≠ 0 := fun h ↦ hneg.ne (by simp [h])
      simp [ht, hneg.not_gt, hs]
  · have hc : c ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (ofReal_ne_zero.mpr hw.ne')
    have hrem := tendsto_exp_apply_sub_zero hw hab hu hE
    simpa only [hzero, lt_self_iff_false, false_and, false_or, true_and] using
      qParam_smul_exp_apply_limits_of_re_eq_zero hw hab hzero hk hc hu0 hrem
  · have ht : Tendsto F l (𝓝 0) := tendsto_smul_of_isBigO_im_pow hw hpos hab hEU
    refine ⟨by simpa only [hpos, true_or, iff_true, BoundedAtFilter, Pi.one_def]
      using ht.isBigO_one ℝ, fun L ↦ ?_⟩
    have hs : s ≠ 0 := fun h ↦ hpos.ne' (by simp [h])
    simp only [hpos, true_and, hs, false_and, or_false]
    exact ⟨fun h ↦ tendsto_nhds_unique h ht, fun h ↦ h.symm ▸ ht⟩

/-- A finite-order logarithmic cusp block is bounded precisely when the effective exponent has
positive real part, or has zero real part and the trailing coefficient lies in the kernel. -/
public theorem boundedAtFilter_logarithmicCuspBlock_iff {G : ℂ → V} (hG : MeromorphicAt G 0)
    {n : ℤ} (hn : meromorphicOrderAt G 0 = n) {w : ℝ} (hw : 0 < w)
    (r : ℂ) {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) :
    BoundedAtFilter (atImInftyInStrip a b) (logarithmicCuspBlock w r N G) ↔
      0 < ((n : ℂ) + r).re ∨
        ((n : ℂ) + r).re = 0 ∧ N (meromorphicTrailingCoeffAt G 0) = 0 :=
  (logarithmicCuspBlock_limits hG hn hw r hN hab).1

/-- Boundedness of a finite-order logarithmic cusp block bounds its negative order by the real
part of the shift. -/
public theorem neg_meromorphicOrderAt_le_re_of_boundedAtFilter_logarithmicCuspBlock
    {G : ℂ → V} (hG : MeromorphicAt G 0) {n : ℤ} (hn : meromorphicOrderAt G 0 = n)
    {w : ℝ} (hw : 0 < w) {r : ℂ} {N : V →L[ℂ] V} (hN : IsNilpotent N)
    {a b : ℝ} (hab : a ≤ b)
    (h : BoundedAtFilter (atImInftyInStrip a b) (logarithmicCuspBlock w r N G)) :
    -(n : ℝ) ≤ r.re := by
  have h' := (boundedAtFilter_logarithmicCuspBlock_iff hG hn hw r hN hab).1 h
  have hnonneg : 0 ≤ ((n : ℂ) + r).re := h'.elim le_of_lt (fun hz ↦ hz.1.ge)
  simpa only [add_re, intCast_re, neg_le_iff_add_nonneg, add_comm] using hnonneg

/-- A bounded logarithmic cusp block with shift of real part less than one has no pole. -/
public theorem meromorphicOrderAt_nonneg_of_boundedAtFilter_logarithmicCuspBlock
    {G : ℂ → V} (hG : MeromorphicAt G 0) {w : ℝ} (hw : 0 < w)
    {r : ℂ} (hr : r.re < 1) {N : V →L[ℂ] V} (hN : IsNilpotent N)
    {a b : ℝ} (hab : a ≤ b)
    (h : BoundedAtFilter (atImInftyInStrip a b) (logarithmicCuspBlock w r N G)) :
    0 ≤ meromorphicOrderAt G 0 := by
  rcases eq_or_ne (meromorphicOrderAt G 0) ⊤ with htop | hfinite
  · rw [htop]
    exact le_top
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hbound := neg_meromorphicOrderAt_le_re_of_boundedAtFilter_logarithmicCuspBlock
    hG hn.symm hw hN hab h
  have hn' : (-1 : ℝ) < n := by linarith
  have hn'' : (-1 : ℤ) < n := by exact_mod_cast hn'
  rw [hn.symm]
  exact WithTop.coe_le_coe.mpr (by omega)

/-- The exact finite limits of a finite-order logarithmic cusp block. A positive real part
gives zero. A zero effective exponent gives the trailing coefficient if the generator kills it. -/
public theorem tendsto_logarithmicCuspBlock_iff {G : ℂ → V} (hG : MeromorphicAt G 0)
    {n : ℤ} (hn : meromorphicOrderAt G 0 = n) {w : ℝ} (hw : 0 < w)
    (r : ℂ) {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) (L : V) :
    Tendsto (logarithmicCuspBlock w r N G) (atImInftyInStrip a b) (𝓝 L) ↔
      (0 < ((n : ℂ) + r).re ∧ L = 0) ∨
        ((n : ℂ) + r = 0 ∧ N (meromorphicTrailingCoeffAt G 0) = 0 ∧
          L = meromorphicTrailingCoeffAt G 0) :=
  (logarithmicCuspBlock_limits hG hn hw r hN hab).2 L

/-- A finite-order logarithmic cusp block tends to zero precisely when the effective exponent
has positive real part. -/
public theorem tendsto_logarithmicCuspBlock_zero_iff {G : ℂ → V} (hG : MeromorphicAt G 0)
    {n : ℤ} (hn : meromorphicOrderAt G 0 = n) {w : ℝ} (hw : 0 < w)
    (r : ℂ) {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (logarithmicCuspBlock w r N G) (atImInftyInStrip a b) (𝓝 0) ↔
      0 < ((n : ℂ) + r).re := by
  have hv := hG.meromorphicTrailingCoeffAt_ne_zero (by rw [hn]; exact WithTop.coe_ne_top)
  simp [tendsto_logarithmicCuspBlock_iff hG hn hw r hN hab, Ne.symm hv]

/-- On the line of zero real effective exponent, a finite-order logarithmic cusp block has a
finite limit exactly when the exponent is zero and the generator kills the trailing coefficient. -/
public theorem exists_tendsto_logarithmicCuspBlock_iff_of_re_eq_zero
    {G : ℂ → V} (hG : MeromorphicAt G 0) {n : ℤ} (hn : meromorphicOrderAt G 0 = n)
    {w : ℝ} (hw : 0 < w) (r : ℂ) (hr : ((n : ℂ) + r).re = 0)
    {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) :
    (∃ L, Tendsto (logarithmicCuspBlock w r N G) (atImInftyInStrip a b) (𝓝 L)) ↔
      (n : ℂ) + r = 0 ∧ N (meromorphicTrailingCoeffAt G 0) = 0 := by
  simp only [tendsto_logarithmicCuspBlock_iff hG hn hw r hN hab, hr, lt_self_iff_false,
    false_and, false_or]
  exact ⟨fun ⟨_, hz, hv, _⟩ ↦ ⟨hz, hv⟩,
    fun ⟨hz, hv⟩ ↦ ⟨meromorphicTrailingCoeffAt G 0, hz, hv, rfl⟩⟩

end

end TauCeti.UpperHalfPlane
