/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Shift
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Polynomial

/-!
# Boundary behaviour of logarithmic cusp blocks

The nilpotent exponential contributes factors polynomial in the strip variable. The results
below determine when a logarithmic cusp block is bounded, decays, or has a finite limit. For a
germ of finite meromorphic order `n` and a shift `r`, the effective exponent is `n + r`.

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
open TauCeti.Periodic (periodic_qParam qParam_add qParam_neg_mul_self qParam_zpow)

namespace TauCeti.UpperHalfPlane

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Pull back `G` by the width-`w` cusp coordinate `qParam w z`, apply the operator
exponential of `((2 * π * I / w) * z) • N`, and scale by the shift factor
`qParam w (r * z)`. Meromorphy of `G` and nilpotence of `N` enter the boundary criteria. -/
public def logarithmicCuspBlock (w : ℝ) (r : ℂ) (N : V →L[ℂ] V)
    (G : ℂ → V) (z : ℂ) : V :=
  Periodic.qParam w (r * z) •
    (NormedSpace.exp (((2 * Real.pi * I / w) * z) • N)) (G (Periodic.qParam w z))

/-- The scalar and operator factors in a logarithmic cusp block. -/
@[simp]
public theorem logarithmicCuspBlock_apply (w : ℝ) (r : ℂ) (N : V →L[ℂ] V)
    (G : ℂ → V) (z : ℂ) :
    logarithmicCuspBlock w r N G z =
      Periodic.qParam w (r * z) •
        (NormedSpace.exp (((2 * Real.pi * I / w) * z) • N)) (G (Periodic.qParam w z)) :=
  (rfl)

/-- At zero operator, the block is a scalar cusp monomial times the pulled-back germ. -/
public theorem logarithmicCuspBlock_zero_operator (w : ℝ) (r : ℂ)
    (G : ℂ → V) (z : ℂ) :
    logarithmicCuspBlock w r 0 G z =
      Periodic.qParam w (r * z) • G (Periodic.qParam w z) := by
  simp

/-- For scalar-valued germs the zero-operator block is the usual complex shift pullback. -/
public theorem logarithmicCuspBlock_zero_operator_eq_complexShiftCuspPullback
    (w : ℝ) (r : ℂ) (G : ℂ → ℂ) (z : ℂ) :
    logarithmicCuspBlock w r 0 G z = complexShiftCuspPullback w r G z := by
  rw [logarithmicCuspBlock_zero_operator, complexShiftCuspPullback_apply, smul_eq_mul]

/-- Translation by one period acts by the scalar shift and the nilpotent monodromy. -/
public theorem logarithmicCuspBlock_add_width {w : ℝ} (hw : w ≠ 0) (r : ℂ)
    {N : V →L[ℂ] V} (hN : IsNilpotent N) (G : ℂ → V) (z : ℂ) :
    logarithmicCuspBlock w r N G (z + w) =
      Complex.exp (2 * Real.pi * I * r) •
        (NormedSpace.exp ((2 * Real.pi * I) • N)) (logarithmicCuspBlock w r N G z) := by
  let c : ℂ := 2 * Real.pi * I / w
  let t : ℂ := 2 * Real.pi * I
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw
  have hcw : c * w = t := div_mul_cancel₀ _ hw'
  have hq : Periodic.qParam w (r * w) = Complex.exp (t * r) := by
    rw [Periodic.qParam]
    congr 1
    dsimp [t]
    field_simp
  let _ := Algebra.compHom (V →L[ℂ] V) (algebraMap ℚ ℂ)
  have hcomm : Commute (t • N) ((c * z) • N) := by
    change (t • N) * ((c * z) • N) = ((c * z) • N) * (t • N)
    simp only [smul_mul_smul_comm, mul_comm t]
  have ht : IsNilpotent (t • N) := hN.smul t
  have hz : IsNilpotent ((c * z) • N) := hN.smul _
  have hsum : IsNilpotent (t • N + (c * z) • N) := hcomm.isNilpotent_add ht hz
  have hexp : NormedSpace.exp (t • N + (c * z) • N) =
      NormedSpace.exp (t • N) * NormedSpace.exp ((c * z) • N) := by
    rw [hsum.normedSpace_exp_eq_exp, ht.normedSpace_exp_eq_exp, hz.normedSpace_exp_eq_exp]
    exact IsNilpotent.exp_add_of_commute hcomm ht hz
  have harg : (c * (z + w)) • N = t • N + (c * z) • N := by
    rw [mul_add, hcw, add_smul, add_comm]
  simp only [logarithmicCuspBlock_apply]
  change Periodic.qParam w (r * (z + w)) •
      NormedSpace.exp ((c * (z + w)) • N) (G (Periodic.qParam w (z + w))) = _
  rw [periodic_qParam w z, mul_add r, qParam_add, hq, harg, hexp]
  simp only [mul_apply_eq_comp, map_smul, smul_smul, t]
  rw [mul_comm]

/-- A continuous linear intertwiner transports each nilpotent logarithmic cusp block. -/
public theorem map_logarithmicCuspBlock {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (ι : V →L[ℂ] V') {N : V →L[ℂ] V} {N' : V' →L[ℂ] V'}
    (hι : ι.comp N = N'.comp ι) (hN : IsNilpotent N) (hN' : IsNilpotent N')
    (w : ℝ) (r : ℂ) (G : ℂ → V) (z : ℂ) :
    ι (logarithmicCuspBlock w r N G z) = logarithmicCuspBlock w r N' (ι ∘ G) z := by
  obtain ⟨k, hk⟩ := hN
  obtain ⟨k', hk'⟩ := hN'
  let c : ℂ := (2 * Real.pi * I / w) * z
  let m := max k k'
  have hsemi : Function.Semiconj ι N N' := fun v ↦
    DFunLike.congr_fun hι v
  have hp (n : ℕ) (v : V) : ι ((N ^ n) v) = (N' ^ n) (ι v) := by
    simpa only [FunLike.coe_pow_eq_iterate] using hsemi.iterate_right n v
  have h1 : (c • N) ^ m = 0 := by
    rw [smul_pow, pow_eq_zero_of_le (le_max_left _ _) hk, smul_zero]
  have h2 : (c • N') ^ m = 0 := by
    rw [smul_pow, pow_eq_zero_of_le (le_max_right _ _) hk', smul_zero]
  simp only [logarithmicCuspBlock_apply, Function.comp_apply, map_smul]
  change Periodic.qParam w (r * z) • ι ((NormedSpace.exp (c • N)) _) =
    Periodic.qParam w (r * z) • (NormedSpace.exp (c • N')) _
  rw [NormedSpace.exp_eq_sum_of_pow_eq_zero ℂ h1, NormedSpace.exp_eq_sum_of_pow_eq_zero ℂ h2]
  simp only [sum_apply, smul_apply, map_sum, map_smul, smul_pow, hp]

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

private theorem nilpotent_exp_apply_of_apply_eq_zero {A : V →L[ℂ] V} {k : ℕ}
    (hA : A ^ k = 0) {v : V} (hv : A v = 0) : (NormedSpace.exp A) v = v := by
  have hsucc : A ^ (k + 1) = 0 := by rw [pow_succ, hA, zero_mul]
  rw [NormedSpace.exp_eq_sum_of_pow_eq_zero ℂ hsucc, Finset.sum_range_succ']
  simp [add_apply, sum_apply, smul_apply, pow_succ, mul_apply_eq_comp, hv]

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
      nilpotent_exp_apply_of_apply_eq_zero (k := k) (by simp [smul_pow, hN]) (by simp [hv])
    simpa only [BoundedAtFilter, Pi.one_def, h] using (tendsto_const_nhds (x := v)).isBigO_one
      (l := atImInftyInStrip a b) ℝ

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
    (show 0 < (-s).re by simpa using hneg) hAF
  have hcancel (z : ℂ) : Periodic.qParam w (-s * z) • A z (F z) = U z := by
    have hAexp : A z (E z (U z)) = U z := by
      let _ := Algebra.compHom (V →L[ℂ] V) (algebraMap ℚ ℂ)
      let T := (c * z) • N
      have hT : IsNilpotent T := ⟨k, by simp [T, smul_pow, hk]⟩
      have hinv : NormedSpace.exp (-T) * NormedSpace.exp T = 1 := by
        rw [hT.neg.normedSpace_exp_eq_exp, hT.normedSpace_exp_eq_exp]
        exact hT.exp_neg_mul_exp_self
      simpa only [mul_apply_eq_comp, one_apply_eq_self, T, neg_mul, neg_smul, A, E] using
        congrArg (fun B : V →L[ℂ] V ↦ B (U z)) hinv
    rw [show F z = Periodic.qParam w (s * z) • E z (U z) from rfl,
      map_smul, smul_smul, neg_mul, qParam_neg_mul_self, one_smul, hAexp]
  exact hu0 (tendsto_nhds_unique hU (ht.congr hcancel))

private theorem tendsto_exp_apply_sub_zero
    {w : ℝ} (hw : 0 < w) {a b : ℝ} {u : ℂ → V} (hu : AnalyticAt ℂ u 0)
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
    (s := 1) (by norm_num : 0 < (1 : ℂ).re) hpow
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
          simp only [F, smul_smul, neg_mul, qParam_neg_mul_self, one_smul]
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
    have hfix (z : ℂ) : E z v = v :=
      nilpotent_exp_apply_of_apply_eq_zero (k := k) (by simp [smul_pow, hk]) (by simp [hv])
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
      exact div_ne_zero Complex.two_pi_I_ne_zero (ofReal_ne_zero.mpr hw.ne')
    have hrem := tendsto_exp_apply_sub_zero hw hu hE
    simpa only [hzero, lt_self_iff_false, false_and, false_or, true_and] using
      qParam_smul_exp_apply_limits_of_re_eq_zero hw hab hzero hk hc hu0 hrem
  · have ht : Tendsto F l (𝓝 0) := tendsto_smul_of_isBigO_im_pow hw hpos hEU
    refine ⟨by simpa only [hpos, true_or, iff_true, BoundedAtFilter, Pi.one_def]
      using ht.isBigO_one ℝ, fun L ↦ ?_⟩
    have hs : s ≠ 0 := fun h ↦ hpos.ne' (by simp [h])
    simp only [hpos, true_and, hs, false_and, or_false]
    exact ⟨fun h ↦ tendsto_nhds_unique h ht, fun h ↦ h.symm ▸ ht⟩

/-- A finite-order logarithmic cusp block is bounded precisely when `(n + r).re > 0`,
or when `(n + r).re = 0` and the trailing coefficient lies in the kernel. -/
public theorem boundedAtFilter_logarithmicCuspBlock_iff {G : ℂ → V} (hG : MeromorphicAt G 0)
    {n : ℤ} (hn : meromorphicOrderAt G 0 = n) {w : ℝ} (hw : 0 < w)
    (r : ℂ) {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) :
    BoundedAtFilter (atImInftyInStrip a b) (logarithmicCuspBlock w r N G) ↔
      0 < ((n : ℂ) + r).re ∨
        ((n : ℂ) + r).re = 0 ∧ N (meromorphicTrailingCoeffAt G 0) = 0 :=
  (logarithmicCuspBlock_limits hG hn hw r hN hab).1

/-- If the block of a germ of order `n` is bounded, then `-n ≤ r.re`. -/
public theorem neg_meromorphicOrderAt_le_re_of_boundedAtFilter_logarithmicCuspBlock
    {G : ℂ → V} (hG : MeromorphicAt G 0) {n : ℤ} (hn : meromorphicOrderAt G 0 = n)
    {w : ℝ} (hw : 0 < w) {r : ℂ} {N : V →L[ℂ] V} (hN : IsNilpotent N)
    {a b : ℝ} (hab : a ≤ b)
    (h : BoundedAtFilter (atImInftyInStrip a b) (logarithmicCuspBlock w r N G)) :
    -(n : ℝ) ≤ r.re := by
  have h' := (boundedAtFilter_logarithmicCuspBlock_iff hG hn hw r hN hab).1 h
  have hnonneg : 0 ≤ ((n : ℂ) + r).re := h'.elim le_of_lt (fun hz ↦ hz.1.ge)
  simpa only [add_re, intCast_re, neg_le_iff_add_nonneg, add_comm] using hnonneg

/-- If a logarithmic cusp block is bounded and `r.re < 1`, its germ `G` has no pole at zero. -/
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

/-- If `(n + r).re > 0`, the block tends to zero. If `n + r = 0` and the generator
kills the trailing coefficient, the block tends to that coefficient. These are all finite limits. -/
public theorem tendsto_logarithmicCuspBlock_iff {G : ℂ → V} (hG : MeromorphicAt G 0)
    {n : ℤ} (hn : meromorphicOrderAt G 0 = n) {w : ℝ} (hw : 0 < w)
    (r : ℂ) {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) (L : V) :
    Tendsto (logarithmicCuspBlock w r N G) (atImInftyInStrip a b) (𝓝 L) ↔
      (0 < ((n : ℂ) + r).re ∧ L = 0) ∨
        ((n : ℂ) + r = 0 ∧ N (meromorphicTrailingCoeffAt G 0) = 0 ∧
          L = meromorphicTrailingCoeffAt G 0) :=
  (logarithmicCuspBlock_limits hG hn hw r hN hab).2 L

/-- A finite-order logarithmic cusp block tends to zero precisely when `(n + r).re > 0`. -/
public theorem tendsto_logarithmicCuspBlock_zero_iff {G : ℂ → V} (hG : MeromorphicAt G 0)
    {n : ℤ} (hn : meromorphicOrderAt G 0 = n) {w : ℝ} (hw : 0 < w)
    (r : ℂ) {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (logarithmicCuspBlock w r N G) (atImInftyInStrip a b) (𝓝 0) ↔
      0 < ((n : ℂ) + r).re := by
  have hv := hG.meromorphicTrailingCoeffAt_ne_zero (by rw [hn]; exact WithTop.coe_ne_top)
  simp [tendsto_logarithmicCuspBlock_iff hG hn hw r hN hab, Ne.symm hv]

/-- A finite limit exists when `(n + r).re > 0`, or when `n + r = 0` and the
generator kills the trailing coefficient. -/
public theorem exists_tendsto_logarithmicCuspBlock_iff
    {G : ℂ → V} (hG : MeromorphicAt G 0) {n : ℤ} (hn : meromorphicOrderAt G 0 = n)
    {w : ℝ} (hw : 0 < w) (r : ℂ)
    {N : V →L[ℂ] V} (hN : IsNilpotent N) {a b : ℝ} (hab : a ≤ b) :
    (∃ L, Tendsto (logarithmicCuspBlock w r N G) (atImInftyInStrip a b) (𝓝 L)) ↔
      0 < ((n : ℂ) + r).re ∨
        ((n : ℂ) + r = 0 ∧ N (meromorphicTrailingCoeffAt G 0) = 0) := by
  simp only [tendsto_logarithmicCuspBlock_iff hG hn hw r hN hab, exists_or]
  exact or_congr
    ⟨fun ⟨_, hs, _⟩ ↦ hs, fun hs ↦ ⟨0, hs, rfl⟩⟩
    ⟨fun ⟨_, hs, hv, _⟩ ↦ ⟨hs, hv⟩,
      fun ⟨hs, hv⟩ ↦ ⟨meromorphicTrailingCoeffAt G 0, hs, hv, rfl⟩⟩

end

end TauCeti.UpperHalfPlane
