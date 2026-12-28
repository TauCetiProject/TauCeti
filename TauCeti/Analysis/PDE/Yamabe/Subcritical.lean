/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Sobolev
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.PowSign
import TauCeti.Analysis.Variational.MinimizingSequence
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import TauCeti.MeasureTheory.Integral.AbsRpow
import TauCeti.Order.Filter.Extr

/-!
# Subcritical Yamabe quotients and their infima

Let `(M, g)` be a closed smooth Riemannian manifold of dimension `n > 2`, with volume `V`, energy
form `E_g(w, w) = aₙ ∫ |∇w|² dV + ∫ Scal_g w² dV` on `H¹(M)` (`TauCeti.Yamabe.energyForm`) and
critical exponent `pₙ = 2 n / (n - 2)`. For an exponent `q`, the subcritical Yamabe quotient is

`Q^q(w) = E_g(w, w) / (∫ |w| ^ q dV) ^ (2 / q)`

(`TauCeti.Yamabe.subcriticalYamabeQuotient`), and its infimum over nonzero `w ∈ H¹(M)` is the
subcritical Yamabe constant `Y_q`. At `q = pₙ` these are the weak Yamabe quotient and the Yamabe
invariant `Y` of the conformal class of `g`. The subcritical problems `2 ≤ q < pₙ` approximate the
Yamabe problem from below. This file compares the constants `Y_q` across exponents, and shows that
below the critical exponent they are attained.

Hölder's inequality `(∫ |w| ^ q dV) ^ (2 / q) ≤ (∫ |w| ^ q' dV) ^ (2 / q') V ^ (2 / q - 2 / q')`
for `q ≤ q'` drives the comparison of the constants `Y_q`:

* For `2 ≤ q ≤ pₙ`, comparing with `q = 2` bounds the scalar-curvature term below, so
  `Q^q ≥ -K V ^ (1 - 2 / q)` whenever `Scal_g ≥ -K` with `K ≥ 0`, and the constants `Y_q` are finite
  (`TauCeti.Yamabe.bddBelow_image_subcriticalYamabeQuotient`).
* For unit volume, `Q^q(w)` decreases in `q` when `E_g(w, w) ≥ 0` and increases in `q` when
  `E_g(w, w) ≤ 0`. Hence `|Y_q|` is nonincreasing in `q ∈ [2, pₙ]`
  (`TauCeti.Yamabe.antitoneOn_abs_sInf_subcriticalYamabeQuotient`). Unit volume is needed: on the
  unit round `S³`, of volume `2π²`, the constant function has `Q^4(1) = 6 (2π²) ^ (1 / 2) ≈ 26.66`,
  below `|Y_6| = Y(S³) ≈ 43.82`.
* If `Y ≥ 0`, then `Y_q → Y` as `q` increases to `pₙ`, for any volume
  (`TauCeti.Yamabe.tendsto_sInf_subcriticalYamabeQuotient_nhdsLT`). Below, every quotient is at
  least `Y V ^ (2 / pₙ - 2 / q)`, since the energy is nonnegative; above, the quotient of a fixed
  `w` converges to `Q^{pₙ}(w)` because the moments of `w` depend continuously on the exponent.

The sign of `Y_q` does not depend on `q ∈ [2, pₙ]`
(`TauCeti.Yamabe.sign_sInf_subcriticalYamabeQuotient_eq`):

* `Y_q < 0` exactly when `E_g(w, w) < 0` for some `w`
  (`TauCeti.Yamabe.sInf_subcriticalYamabeQuotient_neg_iff`);
* on a nonempty `M`, `Y_q > 0` exactly when `E_g` is coercive on `H¹(M)`
  (`TauCeti.Yamabe.sInf_subcriticalYamabeQuotient_pos_iff_isCoercive`). Hölder's inequality turns
  `Y_q > 0` into a lower bound `E_g(w, w) ≥ μ ‖w‖²_{L²}` with `μ > 0`, which controls the Dirichlet
  energy since `Scal_g` is bounded; conversely the Sobolev embedding `H¹(M) → L^q(M)` bounds the
  denominator of `Q^q` by `‖w‖²_{H¹}`.

For `1 < q ≤ pₙ`, every local minimizer `w` of `Q^q_g` weakly solves its Euler–Lagrange equation
`E_g(w, v) = Q^q_g(w) (∫ |w| ^ q dV) ^ (2 / q - 1) ∫ |w| ^ (q - 2) w v dV` for every `v ∈ H¹(M)`,
where the integrand is read as `0` where `w = 0`
(`TauCeti.Yamabe.energyForm_eq_of_isLocalMin_subcriticalYamabeQuotient`).

For `2 ≤ q < pₙ` on a nonempty `M`, the subcritical Yamabe constant `Y_q` is attained:

* **Minimizers** (`TauCeti.Yamabe.exists_isMinOn_subcriticalYamabeQuotient`): there is a
  nonnegative `w ∈ H¹(M)` with `∫ w ^ q dV = 1` minimizing `Q^q_g` over the nonzero elements of
  `H¹(M)`. Unit-moment elements have `Q^q_g(w) = E_g(w, w)`
  (`TauCeti.Yamabe.subcriticalYamabeQuotient_eq_of_integral_eq_one`), and their `H¹` norms are
  bounded by their energies (`TauCeti.Yamabe.norm_sq_le_of_integral_eq_one`);
* **The subcritical Yamabe equation**
  (`TauCeti.Yamabe.exists_subcriticalYamabeQuotient_eq_sInf_and_energyForm_eq`): such a minimizer
  weakly solves `L_g w = Y_q w ^ (q - 1)`, that is `E_g(w, v) = Y_q ∫ w ^ (q - 1) v dV` for every
  `v ∈ H¹(M)`.

At `q = pₙ` the embedding `H¹(M) → L^q(M)` is not compact, and the existence of a minimizer is the
Yamabe problem itself. Regularity and positivity of the subcritical minimizers are not proved here.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §4,
  Theorem 4.1 and Lemma 4.3.
* H. Yamabe, *On a deformation of Riemannian structures on compact manifolds*, Osaka Math. J. 12
  (1960), 21–37.
-/

public section

open Bundle Filter MeasureTheory Module Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### Comparison of denominators -/

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Hölder comparison of the denominators.** For `0 < q ≤ q' ≤ pₙ` and `w ∈ H¹(M)`,
`(∫ |w| ^ q dV) ^ (2 / q) ≤ (∫ |w| ^ q' dV) ^ (2 / q') V ^ (2 / q - 2 / q')`. -/
private theorem rpow_integral_abs_toLp_rpow_le {q q' : ℝ} (hq : 0 < q) (hqq' : q ≤ q')
    (hq' : q' ≤ criticalExponent (finrank ℝ E)) (w : SobolevH1 I M) :
    (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) ≤
      (∫ x, |SobolevH1.toLp w x| ^ q' ∂riemannianVolume I M) ^ (2 / q') *
        riemannianTotalVolume I M ^ (2 / q - 2 / q') := by
  have hq'0 : 0 < q' := hq.trans_le hqq'
  have hn : 2 < finrank ℝ E := criticalExponent_pos_iff.1 (hq'0.trans_le hq')
  have h := (SobolevH1.memLp_toLp hn (ENNReal.ofReal_le_ofReal
    (hq'.trans (criticalExponent_def _).le)) w).integral_abs_rpow_le_mul_measureReal_univ_rpow
      hq hqq'
  rw [← riemannianTotalVolume_def] at h
  have hN' : 0 ≤ ∫ x, |SobolevH1.toLp w x| ^ q' ∂riemannianVolume I M :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hV := riemannianTotalVolume_nonneg (I := I) (M := M)
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) h
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hN' _) (Real.rpow_nonneg hV _), ← Real.rpow_mul hN',
    ← Real.rpow_mul hV]
  congr 2 <;> field_simp

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Under unit volume the denominators increase with the exponent: for `0 < q ≤ q' ≤ pₙ`,
`(∫ |w| ^ q dV) ^ (2 / q) ≤ (∫ |w| ^ q' dV) ^ (2 / q')`. -/
private theorem rpow_integral_abs_toLp_rpow_le_of_riemannianTotalVolume_eq_one
    (hV : riemannianTotalVolume I M = 1) {q q' : ℝ} (hq : 0 < q)
    (hqq' : q ≤ q') (hq' : q' ≤ criticalExponent (finrank ℝ E)) (w : SobolevH1 I M) :
    (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) ≤
      (∫ x, |SobolevH1.toLp w x| ^ q' ∂riemannianVolume I M) ^ (2 / q') := by
  simpa only [hV, Real.one_rpow, mul_one] using rpow_integral_abs_toLp_rpow_le hq hqq' hq' w

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Hölder comparison with the `L²` norm.** For `2 ≤ q ≤ pₙ` and `w ∈ H¹(M)`,
`‖w‖²_{L²} ≤ (∫ |w| ^ q dV) ^ (2 / q) V ^ (1 - 2 / q)`. -/
private theorem norm_toLp_sq_le {q : ℝ} (hq : 2 ≤ q) (hqp : q ≤ criticalExponent (finrank ℝ E))
    (w : SobolevH1 I M) :
    ‖SobolevH1.toLp w‖ ^ 2 ≤
      (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) *
        riemannianTotalVolume I M ^ (1 - 2 / q) := by
  have h := rpow_integral_abs_toLp_rpow_le two_pos hq hqp w
  rw [div_self two_ne_zero, Real.rpow_one] at h
  simpa only [Real.rpow_two, sq_abs, SobolevH1.integral_toLp_sq_eq_norm_sq] using h

/-- The denominator of a nonzero `w ∈ H¹(M)` is positive for `0 < q ≤ pₙ`. -/
private theorem rpow_integral_abs_toLp_rpow_pos {q : ℝ} (hq : 0 < q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) {w : SobolevH1 I M} (hw : w ≠ 0) :
    0 < (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) :=
  Real.rpow_pos_of_pos ((SobolevH1.integral_abs_toLp_rpow_pos_iff
    (criticalExponent_pos_iff.1 (hq.trans_le hqp)) hq
    (hqp.trans (criticalExponent_def _).le)).2 hw) _

/-! ### Lower bounds -/

/-- **Lower bound for the subcritical Yamabe quotient.** If `Scal_g ≥ -K` with `K ≥ 0`, then for
`2 ≤ q ≤ pₙ` every `w ∈ H¹(M)` satisfies `Q^q(w) ≥ -K V ^ (1 - 2 / q)`. -/
theorem neg_mul_rpow_le_subcriticalYamabeQuotient {q K : ℝ} (hq : 2 ≤ q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) (hK : 0 ≤ K)
    (hS : ∀ x, -K ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    (w : SobolevH1 I M) :
    -K * riemannianTotalVolume I M ^ (1 - 2 / q) ≤ subcriticalYamabeQuotient I q w := by
  have hV := riemannianTotalVolume_nonneg (I := I) (M := M)
  rcases eq_or_ne w 0 with rfl | hw
  · rw [subcriticalYamabeQuotient_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hK) (Real.rpow_nonneg hV _)
  set f := ⇑(SobolevH1.toLp w)
  -- Hölder's inequality compares `‖w‖²_{L²}` with the `q`-th moment.
  have h2 := norm_toLp_sq_le hq hqp w
  rw [subcriticalYamabeQuotient_def,
    le_div_iff₀ (rpow_integral_abs_toLp_rpow_pos (two_pos.trans_le hq) hqp hw)]
  calc -K * riemannianTotalVolume I M ^ (1 - 2 / q) *
        (∫ x, |f x| ^ q ∂riemannianVolume I M) ^ (2 / q) =
      -K * ((∫ x, |f x| ^ q ∂riemannianVolume I M) ^ (2 / q) *
        riemannianTotalVolume I M ^ (1 - 2 / q)) := by ring
    _ ≤ -K * ‖SobolevH1.toLp w‖ ^ 2 :=
      mul_le_mul_of_nonpos_left h2 (neg_nonpos.2 hK)
    _ ≤ energyForm I w w := neg_mul_norm_toLp_sq_le_energyForm hS w

/-- On a closed manifold of dimension `n > 2`, the subcritical Yamabe quotients of nonzero `H¹`
elements are bounded below for every exponent `2 ≤ q ≤ pₙ`. -/
theorem bddBelow_image_subcriticalYamabeQuotient {q : ℝ} (hq : 2 ≤ q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) :
    BddBelow (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}) := by
  obtain ⟨K, hK, hS⟩ :=
    (CovariantDerivative.leviCivitaConnection I M).exists_nonneg_forall_neg_le_scalarCurvature
  exact ⟨_, fun _ ⟨w, _, h⟩ ↦ h ▸ neg_mul_rpow_le_subcriticalYamabeQuotient hq hqp hK hS w⟩

/-- **Negative subcritical Yamabe constants.** For `2 ≤ q ≤ pₙ`, the constant
`Y_q = inf {Q^q(w) | w ≠ 0}` is negative exactly when `E_g(w, w) < 0` for some `w ∈ H¹(M)`. In
particular, whether `Y_q` is negative does not depend on `q`. -/
theorem sInf_subcriticalYamabeQuotient_neg_iff {q : ℝ} (hq : 2 ≤ q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) :
    sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}) < 0 ↔
      ∃ w : SobolevH1 I M, energyForm I w w < 0 := by
  constructor
  · intro h
    by_contra! hE
    refine h.not_ge (Real.sInf_nonneg fun _ ⟨w, _, hw⟩ ↦ hw ▸ ?_)
    rw [subcriticalYamabeQuotient_def]
    exact div_nonneg (hE w)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    refine (csInf_le (bddBelow_image_subcriticalYamabeQuotient hq hqp) ⟨w, hw0, rfl⟩).trans_lt ?_
    rw [subcriticalYamabeQuotient_def]
    exact div_neg_of_neg_of_pos hw (rpow_integral_abs_toLp_rpow_pos (two_pos.trans_le hq) hqp hw0)

/-! ### Monotonicity in the exponent under unit volume -/

/-- **Nonnegative energy makes the quotient decrease in the exponent.** For unit volume,
`0 < q ≤ q' ≤ pₙ` and `w ≠ 0` with `E_g(w, w) ≥ 0`, `Q^{q'}(w) ≤ Q^q(w)`. -/
theorem subcriticalYamabeQuotient_le_of_energyForm_nonneg
    (hV : riemannianTotalVolume I M = 1) {q q' : ℝ} (hq : 0 < q) (hqq' : q ≤ q')
    (hq' : q' ≤ criticalExponent (finrank ℝ E)) {w : SobolevH1 I M}
    (hE : 0 ≤ energyForm I w w) :
    subcriticalYamabeQuotient I q' w ≤ subcriticalYamabeQuotient I q w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rw [subcriticalYamabeQuotient_def, subcriticalYamabeQuotient_def]
  exact div_le_div_of_nonneg_left hE (rpow_integral_abs_toLp_rpow_pos hq (hqq'.trans hq') hw)
    (rpow_integral_abs_toLp_rpow_le_of_riemannianTotalVolume_eq_one hV hq hqq' hq' w)

/-- **Nonpositive energy makes the quotient increase in the exponent.** For unit volume,
`0 < q ≤ q' ≤ pₙ` and `w ≠ 0` with `E_g(w, w) ≤ 0`, `Q^q(w) ≤ Q^{q'}(w)`. -/
theorem subcriticalYamabeQuotient_le_of_energyForm_nonpos
    (hV : riemannianTotalVolume I M = 1) {q q' : ℝ} (hq : 0 < q) (hqq' : q ≤ q')
    (hq' : q' ≤ criticalExponent (finrank ℝ E)) {w : SobolevH1 I M}
    (hE : energyForm I w w ≤ 0) :
    subcriticalYamabeQuotient I q w ≤ subcriticalYamabeQuotient I q' w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rw [subcriticalYamabeQuotient_def, subcriticalYamabeQuotient_def, ← neg_le_neg_iff, ← neg_div,
    ← neg_div]
  exact div_le_div_of_nonneg_left (neg_nonneg.2 hE)
    (rpow_integral_abs_toLp_rpow_pos hq (hqq'.trans hq') hw)
    (rpow_integral_abs_toLp_rpow_le_of_riemannianTotalVolume_eq_one hV hq hqq' hq' w)

/-- **Monotonicity of the subcritical Yamabe constants.** On a closed manifold of dimension `n > 2`
and unit volume, `|Y_q| = |inf {Q^q(w) | w ≠ 0}|` is nonincreasing in `q ∈ [2, pₙ]`. -/
theorem antitoneOn_abs_sInf_subcriticalYamabeQuotient (hV : riemannianTotalVolume I M = 1) :
    AntitoneOn (fun q ↦ |sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0})|)
      (Icc 2 (criticalExponent (finrank ℝ E))) := by
  intro q hq q' hq' hqq'
  dsimp only
  have : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [riemannianTotalVolume_def, univ_eq_empty_iff.2 h, measureReal_empty] at hV
    exact zero_ne_one hV
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : SobolevH1 I M)
  have hq0 : 0 < q := two_pos.trans_le hq.1
  have hbdd := bddBelow_image_subcriticalYamabeQuotient (I := I) (M := M) hq.1 hq.2
  have hbdd' := bddBelow_image_subcriticalYamabeQuotient (I := I) (M := M) hq'.1 hq'.2
  have hne (r : ℝ) : (subcriticalYamabeQuotient I r '' {w : SobolevH1 I M | w ≠ 0}).Nonempty :=
    ⟨_, w₀, hw₀, rfl⟩
  have hpos {r : ℝ} (hr : r ∈ Icc 2 (criticalExponent (finrank ℝ E))) {w : SobolevH1 I M}
      (hw : w ≠ 0) :
      0 < (∫ x, |SobolevH1.toLp w x| ^ r ∂riemannianVolume I M) ^ (2 / r) :=
    rpow_integral_abs_toLp_rpow_pos (two_pos.trans_le hr.1) hr.2 hw
  by_cases hE : ∀ w : SobolevH1 I M, 0 ≤ energyForm I w w
  · -- Nonnegative energy: both constants are nonnegative and `Y_{q'} ≤ Y_q`.
    have h0 : 0 ≤ sInf (subcriticalYamabeQuotient I q' '' {w : SobolevH1 I M | w ≠ 0}) :=
      Real.sInf_nonneg fun _ ⟨w, hw, h⟩ ↦ h ▸ by
        rw [subcriticalYamabeQuotient_def]; exact div_nonneg (hE w) (hpos hq' hw).le
    refine (abs_of_nonneg h0).trans_le (le_trans ?_ (le_abs_self _))
    refine le_csInf (hne q) fun _ ⟨w, hw, h⟩ ↦ h ▸ (csInf_le hbdd' ⟨w, hw, rfl⟩).trans ?_
    exact subcriticalYamabeQuotient_le_of_energyForm_nonneg hV hq0 hqq' hq'.2 (hE w)
  · -- Some negative energy: both constants are negative and `Y_q ≤ Y_{q'}`.
    simp only [not_forall, not_le] at hE
    obtain ⟨w₁, hw₁⟩ := hE
    have hneg {r : ℝ} (hr : r ∈ Icc 2 (criticalExponent (finrank ℝ E))) :
        sInf (subcriticalYamabeQuotient I r '' {w : SobolevH1 I M | w ≠ 0}) < 0 :=
      (sInf_subcriticalYamabeQuotient_neg_iff hr.1 hr.2).2 ⟨w₁, hw₁⟩
    rw [abs_of_neg (hneg hq'), abs_of_neg (hneg hq), neg_le_neg_iff]
    refine le_csInf (hne q') fun _ ⟨w, hw, h⟩ ↦ h ▸ ?_
    rcases le_or_gt (energyForm I w w) 0 with hEw | hEw
    · exact (csInf_le hbdd ⟨w, hw, rfl⟩).trans
        (subcriticalYamabeQuotient_le_of_energyForm_nonpos hV hq0 hqq' hq'.2 hEw)
    · rw [subcriticalYamabeQuotient_def]
      exact (hneg hq).le.trans (div_pos hEw (hpos hq' hw)).le

/-! ### Left continuity at the critical exponent -/

/-- If the energy is nonnegative, then for `0 < q ≤ pₙ` the subcritical constant `Y_q` is at least
`Y / V ^ (2 / q - 2 / pₙ)`. -/
private theorem div_rpow_le_sInf_subcriticalYamabeQuotient [Nonempty M]
    (hE : ∀ w : SobolevH1 I M, 0 ≤ energyForm I w w) {q : ℝ} (hq : 0 < q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) /
        riemannianTotalVolume I M ^ (2 / q - 2 / criticalExponent (finrank ℝ E)) ≤
      sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}) := by
  have hn : 2 < finrank ℝ E := criticalExponent_pos_iff.1 (hq.trans_le hqp)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : SobolevH1 I M)
  have hVa : 0 < riemannianTotalVolume I M ^ (2 / q - 2 / criticalExponent (finrank ℝ E)) :=
    Real.rpow_pos_of_pos riemannianTotalVolume_pos _
  refine le_csInf ⟨_, w₀, hw₀, rfl⟩ fun _ ⟨w, hw, h⟩ ↦ h ▸ ?_
  calc sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) /
        riemannianTotalVolume I M ^ (2 / q - 2 / criticalExponent (finrank ℝ E)) ≤
      weakYamabeQuotient I w /
        riemannianTotalVolume I M ^ (2 / q - 2 / criticalExponent (finrank ℝ E)) :=
      div_le_div_of_nonneg_right
        (csInf_le (bddBelow_image_weakYamabeQuotient hn) ⟨w, hw, rfl⟩) hVa.le
    _ = energyForm I w w /
        ((∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
            (2 / criticalExponent (finrank ℝ E)) *
          riemannianTotalVolume I M ^ (2 / q - 2 / criticalExponent (finrank ℝ E))) := by
      rw [weakYamabeQuotient_def, div_div]
    _ ≤ subcriticalYamabeQuotient I q w := by
      rw [subcriticalYamabeQuotient_def]
      exact div_le_div_of_nonneg_left (hE w)
        (rpow_integral_abs_toLp_rpow_pos hq hqp hw)
        (rpow_integral_abs_toLp_rpow_le hq hqp le_rfl w)

/-- For a fixed nonzero `w ∈ H¹(M)`, `Q^q(w) → Q^{pₙ}(w)` as `q` increases to `pₙ`. -/
private theorem tendsto_subcriticalYamabeQuotient_nhdsLT (hn : 2 < finrank ℝ E)
    {w : SobolevH1 I M} (hw : w ≠ 0) :
    Tendsto (fun q ↦ subcriticalYamabeQuotient I q w) (𝓝[<] criticalExponent (finrank ℝ E))
      (𝓝 (weakYamabeQuotient I w)) := by
  have hp := criticalExponent_pos hn
  have hN : Tendsto (fun q ↦ ∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M)
      (𝓝[<] criticalExponent (finrank ℝ E))
      (𝓝 (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
        ∂riemannianVolume I M)) :=
    ((SobolevH1.memLp_toLp hn (ENNReal.ofReal_le_ofReal (criticalExponent_def _).le)
      w).continuousOn_integral_abs_rpow _ ⟨hp, le_rfl⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT hp) Ioo_subset_Ioc_self)
  have hN0 := (SobolevH1.integral_abs_toLp_rpow_pos_iff hn hp (criticalExponent_def _).le).2 hw
  have hD := hN.rpow ((tendsto_const_nhds (x := (2 : ℝ))).div tendsto_id hp.ne'
    |>.mono_left nhdsWithin_le_nhds) (Or.inl hN0.ne')
  rw [weakYamabeQuotient_def]
  refine (tendsto_const_nhds.div hD (Real.rpow_pos_of_pos hN0 _).ne').congr fun q ↦ ?_
  simp only [subcriticalYamabeQuotient_def, Pi.div_apply, id_eq]

/-- **Left continuity of the subcritical Yamabe constants at the critical exponent.** On a closed
manifold of dimension `n > 2` whose Yamabe invariant `Y = inf {Q^{pₙ}(w) | w ≠ 0}` is nonnegative,
`Y_q = inf {Q^q(w) | w ≠ 0}` tends to `Y` as `q` increases to `pₙ`. -/
theorem tendsto_sInf_subcriticalYamabeQuotient_nhdsLT (hn : 2 < finrank ℝ E)
    (hY : 0 ≤ sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0})) :
    Tendsto (fun q ↦ sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}))
      (𝓝[<] criticalExponent (finrank ℝ E))
      (𝓝 (sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}))) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · simp only [eq_empty_of_forall_notMem (s := {w : SobolevH1 I M | w ≠ 0})
      fun w hw ↦ hw (Subsingleton.elim w 0), image_empty]
    exact tendsto_const_nhds
  set Y := sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0})
  have hp := two_lt_criticalExponent hn
  have hIoo : Ioo 2 (criticalExponent (finrank ℝ E)) ∈ 𝓝[<] criticalExponent (finrank ℝ E) :=
    Ioo_mem_nhdsLT hp
  -- A nonnegative Yamabe invariant forces the energy to be nonnegative.
  have hE (w : SobolevH1 I M) : 0 ≤ energyForm I w w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hQ := hY.trans (csInf_le (bddBelow_image_weakYamabeQuotient hn) ⟨w, hw, rfl⟩)
    rwa [weakYamabeQuotient_def, le_div_iff₀ (rpow_integral_abs_toLp_rpow_pos
      (criticalExponent_pos hn) le_rfl hw), zero_mul] at hQ
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- From below: `Y_q ≥ Y / V ^ (2 / q - 2 / pₙ)`, which tends to `Y`.
    have hlim : Tendsto (fun q ↦ Y / riemannianTotalVolume I M ^
        (2 / q - 2 / criticalExponent (finrank ℝ E))) (𝓝[<] criticalExponent (finrank ℝ E))
        (𝓝 Y) := by
      have hc : ContinuousAt (fun q ↦ Y / riemannianTotalVolume I M ^
          (2 / q - 2 / criticalExponent (finrank ℝ E))) (criticalExponent (finrank ℝ E)) :=
        continuousAt_const.div ((Real.continuousAt_const_rpow riemannianTotalVolume_pos.ne').comp
          ((continuousAt_const.div continuousAt_id (criticalExponent_pos hn).ne').sub
            continuousAt_const))
          (Real.rpow_pos_of_pos riemannianTotalVolume_pos _).ne'
      simpa only [sub_self, Real.rpow_zero, div_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (lt_mem_nhds ha), hIoo] with q hq hq'
    exact hq.trans_le (div_rpow_le_sInf_subcriticalYamabeQuotient hE
      (two_pos.trans hq'.1) hq'.2.le)
  · -- From above: a fixed `w` with `Q^{pₙ}(w) < b` has `Q^q(w) < b` for `q` near `pₙ`.
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : SobolevH1 I M)
    obtain ⟨_, ⟨w, hw, rfl⟩, hwb⟩ := exists_lt_of_csInf_lt
      (s := weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) ⟨_, w₀, hw₀, rfl⟩ hb
    filter_upwards [(tendsto_subcriticalYamabeQuotient_nhdsLT hn hw).eventually (gt_mem_nhds hwb),
      hIoo] with q hq hq'
    exact (csInf_le (bddBelow_image_subcriticalYamabeQuotient hq'.1.le hq'.2.le)
      ⟨w, hw, rfl⟩).trans_lt hq

/-! ### The sign of the subcritical Yamabe constants -/

/-- If `Y_q > 0` for some `2 ≤ q ≤ pₙ`, then `E_g(w, w) ≥ μ ‖w‖²_{L²}` with
`μ = Y_q / V ^ (1 - 2 / q) > 0`. -/
private theorem forall_mul_norm_toLp_sq_le_energyForm [Nonempty M] {q : ℝ} (hq : 2 ≤ q)
    (hqp : q ≤ criticalExponent (finrank ℝ E))
    (hY : 0 < sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}))
    (w : SobolevH1 I M) :
    sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}) /
        riemannianTotalVolume I M ^ (1 - 2 / q) * ‖SobolevH1.toLp w‖ ^ 2 ≤
      energyForm I w w := by
  set Y := sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0})
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hden := rpow_integral_abs_toLp_rpow_pos (two_pos.trans_le hq) hqp hw
  have hQ : Y ≤ subcriticalYamabeQuotient I q w :=
    csInf_le (bddBelow_image_subcriticalYamabeQuotient hq hqp) ⟨w, hw, rfl⟩
  rw [subcriticalYamabeQuotient_def, le_div_iff₀ hden] at hQ
  -- Hölder's inequality compares `‖w‖²_{L²}` with the `q`-th moment.
  have h2 := norm_toLp_sq_le hq hqp w
  have hV : 0 < riemannianTotalVolume I M ^ (1 - 2 / q) :=
    Real.rpow_pos_of_pos riemannianTotalVolume_pos _
  calc Y / riemannianTotalVolume I M ^ (1 - 2 / q) * ‖SobolevH1.toLp w‖ ^ 2 ≤
      Y / riemannianTotalVolume I M ^ (1 - 2 / q) *
        ((∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) *
          riemannianTotalVolume I M ^ (1 - 2 / q)) :=
        mul_le_mul_of_nonneg_left h2 (div_pos hY hV).le
    _ = Y * (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) := by
      rw [mul_comm _ (riemannianTotalVolume I M ^ _), ← mul_assoc, div_mul_cancel₀ _ hV.ne']
    _ ≤ energyForm I w w := hQ

/-- A coercive energy form gives positive subcritical Yamabe constants: the Sobolev embedding
`H¹(M) → L^q(M)` bounds the denominator of `Q^q` by a multiple of `‖w‖²_{H¹}`. -/
private theorem sInf_subcriticalYamabeQuotient_pos_of_isCoercive [Nonempty M] {q : ℝ}
    (hq : 2 ≤ q) (hqp : q ≤ criticalExponent (finrank ℝ E))
    (hE : IsCoercive (energyForm I (M := M))) :
    0 < sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}) := by
  obtain ⟨C, hC, hcoer⟩ := hE
  have hq0 : 0 < q := two_pos.trans_le hq
  have hn : 2 < finrank ℝ E := criticalExponent_pos_iff.1 (hq0.trans_le hqp)
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 (one_le_two.trans hq)⟩
  have hqp' := ENNReal.ofReal_le_ofReal (hqp.trans (criticalExponent_def (finrank ℝ E)).le)
  set T := SobolevH1.toLpOfLE (I := I) (M := M) hn hqp'
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : SobolevH1 I M)
  refine (by positivity : 0 < C / (‖T‖ ^ 2 + 1)).trans_le
    (le_csInf ⟨_, w₀, hw₀, rfl⟩ fun _ ⟨w, hw, h⟩ ↦ h ▸ ?_)
  have hden : (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) = ‖T w‖ ^ 2 := by
    have h := SobolevH1.integral_abs_toLp_rpow_eq_norm_toLpOfLE_rpow hn hqp' w
    rw [ENNReal.toReal_ofReal hq0.le] at h
    rw [h, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  rw [subcriticalYamabeQuotient_def, le_div_iff₀ (rpow_integral_abs_toLp_rpow_pos hq0 hqp hw),
    hden]
  have hTw : ‖T w‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm w) 2
  have hE : C * ‖w‖ ^ 2 ≤ energyForm I w w := by simpa only [mul_assoc, ← sq] using hcoer w
  calc C / (‖T‖ ^ 2 + 1) * ‖T w‖ ^ 2 ≤ C / (‖T‖ ^ 2 + 1) * (‖T‖ ^ 2 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hTw (by positivity)
    _ ≤ C * ‖w‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hC.le (sq_nonneg ‖w‖)]
    _ ≤ energyForm I w w := hE

/-- **Positive subcritical Yamabe constants and coercivity.** On a nonempty closed manifold, for
`2 ≤ q ≤ pₙ` the constant `Y_q = inf {Q^q(w) | w ≠ 0}` is positive exactly when the energy form is
coercive on `H¹(M)`: `C ‖w‖²_{H¹} ≤ E_g(w, w)` for some `C > 0` and all `w`. In particular, whether
`Y_q` is positive does not depend on `q`. -/
theorem sInf_subcriticalYamabeQuotient_pos_iff_isCoercive [Nonempty M] {q : ℝ} (hq : 2 ≤ q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) :
    0 < sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}) ↔
      IsCoercive (energyForm I (M := M)) :=
  ⟨fun hY ↦ isCoercive_energyForm_of_forall_mul_norm_toLp_sq_le
      (criticalExponent_pos_iff.1 ((two_pos.trans_le hq).trans_le hqp))
      (div_pos hY (Real.rpow_pos_of_pos riemannianTotalVolume_pos _))
      (forall_mul_norm_toLp_sq_le_energyForm hq hqp hY),
    sInf_subcriticalYamabeQuotient_pos_of_isCoercive hq hqp⟩

/-- **The sign of the subcritical Yamabe constants does not depend on the exponent.** For
`q, q' ∈ [2, pₙ]`, the constants `Y_q` and `Y_{q'}` have the same sign. -/
theorem sign_sInf_subcriticalYamabeQuotient_eq {q q' : ℝ} (hq : 2 ≤ q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) (hq' : 2 ≤ q')
    (hq'p : q' ≤ criticalExponent (finrank ℝ E)) :
    SignType.sign (sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0})) =
      SignType.sign (sInf (subcriticalYamabeQuotient I q' '' {w : SobolevH1 I M | w ≠ 0})) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · simp only [eq_empty_of_forall_notMem (s := {w : SobolevH1 I M | w ≠ 0})
      fun w hw ↦ hw (Subsingleton.elim w 0), image_empty]
  set a := sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0})
  set b := sInf (subcriticalYamabeQuotient I q' '' {w : SobolevH1 I M | w ≠ 0})
  have hneg : a < 0 ↔ b < 0 := (sInf_subcriticalYamabeQuotient_neg_iff hq hqp).trans
    (sInf_subcriticalYamabeQuotient_neg_iff hq' hq'p).symm
  have hpos : 0 < a ↔ 0 < b := (sInf_subcriticalYamabeQuotient_pos_iff_isCoercive hq hqp).trans
    (sInf_subcriticalYamabeQuotient_pos_iff_isCoercive hq' hq'p).symm
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [sign_neg ha, sign_neg (hneg.1 ha)]
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact absurd (hneg.2 hb) ha.not_lt
    · rw [ha, hb]
    · exact absurd (hpos.2 hb) ha.not_gt
  · rw [sign_pos ha, sign_pos (hpos.1 ha)]

/-! ### Minimizers -/

omit [I.Boundaryless] in
/-- At unit `q`-th moment `∫ |w| ^ q dV = 1`, the subcritical Yamabe quotient of `w` is its
energy `E_g(w, w)`. -/
theorem subcriticalYamabeQuotient_eq_of_integral_eq_one {q : ℝ} {w : SobolevH1 I M}
    (hw : ∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M = 1) :
    subcriticalYamabeQuotient I q w = energyForm I w w := by
  rw [subcriticalYamabeQuotient_def, hw, Real.one_rpow, div_one]

omit [I.Boundaryless] in
/-- **Unit moment bounds the `H¹` norm by the energy.** In dimension `n > 2`, for `2 ≤ q`, if
`Scal_g ≥ -K` with `K ≥ 0` and `∫ |w| ^ q dV = 1`, then
`‖w‖²_{H¹} ≤ (E_g(w, w) + K V ^ (1 - 2 / q)) / aₙ + V ^ (1 - 2 / q)`. In particular, unit-moment
sequences with bounded energies, such as normalized minimizing sequences of `Q^q_g`, are bounded in
`H¹(M)`. -/
theorem norm_sq_le_of_integral_eq_one {q K : ℝ} (hn : 2 < finrank ℝ E) (hq : 2 ≤ q) (hK : 0 ≤ K)
    (hS : ∀ x, -K ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    {w : SobolevH1 I M} (hw : ∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M = 1) :
    ‖w‖ ^ 2 ≤ (energyForm I w w + K * riemannianTotalVolume I M ^ (1 - 2 / q)) /
        conformalCoefficient (finrank ℝ E) + riemannianTotalVolume I M ^ (1 - 2 / q) := by
  have hq0 : 0 < q := two_pos.trans_le hq
  have ha := conformalCoefficient_pos hn
  -- The unit moment makes `|w| ^ q` integrable, so `w ∈ L^q` and Hölder bounds `‖w‖_{L²}`.
  have hint : Integrable (fun x ↦ |SobolevH1.toLp w x| ^ q) (riemannianVolume I M) := by
    by_contra h
    rw [integral_undef h] at hw
    exact zero_ne_one hw
  have hmem : MemLp (SobolevH1.toLp w) (ENNReal.ofReal q) (riemannianVolume I M) :=
    (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top).1 (by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le])
  have h2 : ‖SobolevH1.toLp w‖ ^ 2 ≤ riemannianTotalVolume I M ^ (1 - 2 / q) := by
    have h := hmem.integral_abs_rpow_le_mul_measureReal_univ_rpow two_pos hq
    rw [← riemannianTotalVolume_def, hw, Real.one_rpow, one_mul] at h
    simpa only [Real.rpow_two, sq_abs, SobolevH1.integral_toLp_sq_eq_norm_sq] using h
  have hpot := neg_mul_norm_toLp_sq_le_integral_scalarCurvature_mul hS w
  have hD : SobolevH1.dirichletForm w w ≤
      (energyForm I w w + K * riemannianTotalVolume I M ^ (1 - 2 / q)) /
        conformalCoefficient (finrank ℝ E) := by
    rw [le_div_iff₀' ha, energyForm_apply]
    nlinarith [mul_le_mul_of_nonneg_left h2 hK]
  rw [SobolevH1.norm_sq_eq_dirichletForm_add]
  exact add_le_add hD h2

/-- On a nonempty closed manifold, for `2 ≤ q ≤ pₙ` there is a minimizing sequence of `Q^q_g` with
unit `q`-th moments. -/
theorem exists_seq_integral_eq_one_tendsto_sInf [Nonempty M] {q : ℝ} (hq : 2 ≤ q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) :
    ∃ w : ℕ → SobolevH1 I M,
      (∀ k, ∫ x, |SobolevH1.toLp (w k) x| ^ q ∂riemannianVolume I M = 1) ∧
      Tendsto (fun k ↦ subcriticalYamabeQuotient I q (w k)) atTop
        (𝓝 (sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}))) := by
  have hq0 : 0 < q := two_pos.trans_le hq
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : SobolevH1 I M)
  obtain ⟨y, -, hy, hyS⟩ := exists_seq_tendsto_sInf
    (⟨_, w₀, hw₀, rfl⟩ : (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}).Nonempty)
    (bddBelow_image_subcriticalYamabeQuotient hq hqp)
  choose u hu0 hu using hyS
  have hN (k : ℕ) := (SobolevH1.integral_abs_toLp_rpow_pos_iff (criticalExponent_pos_iff.1
    (hq0.trans_le hqp)) hq0 (hqp.trans (criticalExponent_def _).le)).2 (hu0 k)
  refine ⟨fun k ↦ (∫ x, |SobolevH1.toLp (u k) x| ^ q ∂riemannianVolume I M) ^ (-q⁻¹) • u k,
    fun k ↦ ?_, hy.congr fun k ↦ ?_⟩
  · rw [map_smul SobolevH1.toLp]
    exact (integral_congr_ae ((Lp.coeFn_smul _ _).fun_comp (fun y : ℝ ↦ |y| ^ q))).trans
      (integral_abs_rpow_neg_inv_smul_eq_one hq0.ne' (hN k))
  · rw [← hu k, subcriticalYamabeQuotient_smul hq0.ne' (Real.rpow_pos_of_pos (hN k) (-q⁻¹)).ne']

omit [I.Boundaryless] in
/-- In dimension `n > 2`, for `2 ≤ q`, a sequence in `H¹(M)` with unit `q`-th moments and
energies bounded above is bounded. -/
theorem isBounded_range_of_integral_eq_one {q : ℝ} (hn : 2 < finrank ℝ E) (hq : 2 ≤ q)
    {w : ℕ → SobolevH1 I M}
    (hw : ∀ k, ∫ x, |SobolevH1.toLp (w k) x| ^ q ∂riemannianVolume I M = 1)
    (hc : BddAbove (range fun k ↦ energyForm I (w k) (w k))) :
    Bornology.IsBounded (range w) := by
  obtain ⟨K, hK, hS⟩ :=
    (CovariantDerivative.leviCivitaConnection I M).exists_nonneg_forall_neg_le_scalarCurvature
  obtain ⟨C, hC⟩ := hc
  have ha := conformalCoefficient_pos hn
  set V := riemannianTotalVolume I M ^ (1 - 2 / q)
  refine isBounded_iff_forall_norm_le.2
    ⟨(C + K * V) / conformalCoefficient (finrank ℝ E) + V + 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 := norm_sq_le_of_integral_eq_one hn hq hK hS (hw k)
  have h2 : (energyForm I (w k) (w k) + K * V) / conformalCoefficient (finrank ℝ E) ≤
      (C + K * V) / conformalCoefficient (finrank ℝ E) :=
    div_le_div_of_nonneg_right (by linarith [hC (mem_range_self k)]) ha.le
  nlinarith [sq_nonneg (‖w k‖ - 1)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- For `1 ≤ q < pₙ`, the Rellich–Kondrachov theorem makes unit `q`-th moments pass to weak limits
in `H¹(M)`. -/
private theorem integral_abs_toLp_rpow_eq_one_of_tendsto {q : ℝ} (hq : 1 ≤ q)
    (hqp : q < criticalExponent (finrank ℝ E)) {w : ℕ → SobolevH1 I M} {z : SobolevH1 I M}
    (hw : ∀ k, ∫ x, |SobolevH1.toLp (w k) x| ^ q ∂riemannianVolume I M = 1)
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) z))) :
    ∫ x, |SobolevH1.toLp z x| ^ q ∂riemannianVolume I M = 1 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hn : 2 < finrank ℝ E := criticalExponent_pos_iff.1 (hq0.trans hqp)
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq⟩
  have hqc : ENNReal.ofReal q < ENNReal.ofReal (2 * finrank ℝ E / (finrank ℝ E - 2)) :=
    (ENNReal.ofReal_lt_ofReal_iff (hq0.trans (hqp.trans_eq (criticalExponent_def _)))).2
      (hqp.trans_eq (criticalExponent_def _))
  have hT := ContinuousLinearMap.isDunfordPettis_def.1
    (SobolevH1.isCompactOperator_toLpOfLE (I := I) (M := M) hn hqc).isDunfordPettis hz
  have hNT (v : SobolevH1 I M) : ∫ x, |SobolevH1.toLp v x| ^ q ∂riemannianVolume I M =
      ‖SobolevH1.toLpOfLE hn hqc.le v‖ ^ q := by
    simpa only [ENNReal.toReal_ofReal hq0.le] using
      SobolevH1.integral_abs_toLp_rpow_eq_norm_toLpOfLE_rpow hn hqc.le v
  rw [hNT]
  refine tendsto_nhds_unique (hT.norm.rpow_const (Or.inr hq0.le)) ?_
  simp only [← hNT, hw, tendsto_const_nhds_iff]

/-- **Existence of subcritical Yamabe minimizers.** On a nonempty closed manifold, for
`2 ≤ q < pₙ` the subcritical Yamabe quotient `Q^q_g` attains its infimum over the nonzero elements
of `H¹(M)` at a nonnegative `w` with `∫ |w| ^ q dV = 1`. -/
theorem exists_isMinOn_subcriticalYamabeQuotient [Nonempty M] {q : ℝ} (hq : 2 ≤ q)
    (hqp : q < criticalExponent (finrank ℝ E)) :
    ∃ w : SobolevH1 I M, (∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp w x) ∧
      ∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M = 1 ∧
      IsMinOn (subcriticalYamabeQuotient I q) {w : SobolevH1 I M | w ≠ 0} w := by
  have hq0 : 0 < q := two_pos.trans_le hq
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hn : 2 < finrank ℝ E := criticalExponent_pos_iff.1 (hq0.trans hqp)
  have hQ {v : SobolevH1 I M} := subcriticalYamabeQuotient_eq_of_integral_eq_one (I := I) (q := q)
    (w := v)
  obtain ⟨u, huN, hu⟩ := exists_seq_integral_eq_one_tendsto_sInf (I := I) (M := M) hq hqp.le
  -- Apply the direct method on the unit-moment constraint `T`, whose weak limits stay in `T` by
  -- Rellich–Kondrachov and along which the quotient is the weakly lower semicontinuous energy.
  obtain ⟨z, -, φ, -, hz, hmin, -⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_isMinOn (𝕜 := ℝ)
    (T := {w : SobolevH1 I M | ∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M = 1})
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    (bddBelow_image_subcriticalYamabeQuotient hq hqp.le)
    (fun _ _ hw hv ↦ (SobolevH1.integral_abs_toLp_rpow_pos_iff hn hq0
      (hqp.le.trans (criticalExponent_def _).le)).1
        (integral_abs_toLp_rpow_eq_one_of_tendsto hq1 hqp hw hv ▸ one_pos))
    (fun _ _ _ hw hv hr ↦ hQ (integral_abs_toLp_rpow_eq_one_of_tendsto hq1 hqp hw hv) ▸
      energyForm_self_le_of_tendsto hv (hr.congr fun k ↦ hQ (hw k)))
    huN (isBounded_range_of_integral_eq_one hn hq huN
      (hu.congr fun k ↦ hQ (huN k)).bddAbove_range) hu
  have hzN := integral_abs_toLp_rpow_eq_one_of_tendsto hq1 hqp (w := fun k ↦ u (φ k))
    (fun k ↦ huN (φ k)) hz
  -- The absolute value of `z` has the same moment and no larger energy, so it attains `Y_q`.
  obtain ⟨z', hz'abs, hz'D⟩ := SobolevH1.exists_toLp_eq_abs_and_dirichletForm_le z
  have hae : ⇑(SobolevH1.toLp z') =ᵐ[riemannianVolume I M] fun y ↦ |SobolevH1.toLp z y| :=
    hz'abs ▸ Lp.coeFn_abs _
  have hz'N : ∫ y, |SobolevH1.toLp z' y| ^ q ∂riemannianVolume I M = 1 :=
    hzN ▸ integral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy, abs_abs])
  refine ⟨z', hae.mono fun y hy ↦ hy ▸ abs_nonneg _, hz'N, isMinOn_iff.2 fun v hv ↦ ?_⟩
  rw [hQ hz'N]
  exact (energyForm_self_le_of_toLp_eq_abs hz'abs hz'D).trans (hQ hzN ▸ isMinOn_iff.1 hmin v hv)

/-- **The weak Euler–Lagrange equation of the subcritical Yamabe quotient.** For `1 < q ≤ pₙ`, a
local minimizer `w` of `Q^q_g` on `H¹(M)` satisfies
`E_g(w, v) = Q^q_g(w) N_q(w) ^ (2 / q - 1) ∫ |w| ^ (q - 2) w v dV` for every `v ∈ H¹(M)`, where
`N_q(w) = ∫ |w| ^ q dV` and `|w| ^ (q - 2) w` is read as `0` where `w = 0`. -/
theorem energyForm_eq_of_isLocalMin_subcriticalYamabeQuotient {q : ℝ} (hq : 1 < q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) {w : SobolevH1 I M}
    (hmin : IsLocalMin (subcriticalYamabeQuotient I q) w) (v : SobolevH1 I M) :
    energyForm I w v = subcriticalYamabeQuotient I q w *
      (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q - 1) *
        ∫ x, |SobolevH1.toLp w x| ^ (q - 2) * SobolevH1.toLp w x * SobolevH1.toLp v x
          ∂riemannianVolume I M := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hN := (SobolevH1.integral_abs_toLp_rpow_pos_iff (criticalExponent_pos_iff.1
    (hq0.trans_le hqp)) hq0 (hqp.trans (criticalExponent_def _).le)).2 hw
  -- Along the line `t ↦ w + t • v`, the quotient has a local minimum at `t = 0`.
  have hloc : IsLocalMin (fun t : ℝ ↦ subcriticalYamabeQuotient I q (w + t • v)) 0 := by
    have h : IsLocalMin (subcriticalYamabeQuotient I q) (w + (0 : ℝ) • v) := by simpa using hmin
    exact h.comp_continuous (g := fun t : ℝ ↦ w + t • v) (by fun_prop)
  have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_subcriticalYamabeQuotient_add_smul hq hqp hw v)
  have hsub := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left two_ne_zero)
  rw [div_eq_iff (Real.rpow_pos_of_pos hN _).ne'] at hsub
  rw [energyForm_comm, hsub, Real.rpow_sub_one hN.ne']
  ring

/-- **Subcritical Yamabe minimizers and their Euler–Lagrange equation.** On a nonempty closed
manifold, for `2 ≤ q < pₙ` there is a nonnegative `w ∈ H¹(M)` with `∫ w ^ q dV = 1` whose
subcritical Yamabe quotient is the subcritical Yamabe constant
`Y_q = inf {Q^q_g(v) | v ∈ H¹(M), v ≠ 0}` and which weakly solves the subcritical Yamabe equation
`L_g w = Y_q w ^ (q - 1)`: `E_g(w, v) = Y_q ∫ w ^ (q - 1) v dV` for every `v ∈ H¹(M)`. -/
theorem exists_subcriticalYamabeQuotient_eq_sInf_and_energyForm_eq [Nonempty M] {q : ℝ}
    (hq : 2 ≤ q) (hqp : q < criticalExponent (finrank ℝ E)) :
    ∃ w : SobolevH1 I M, (∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp w x) ∧
      ∫ x, SobolevH1.toLp w x ^ q ∂riemannianVolume I M = 1 ∧
      subcriticalYamabeQuotient I q w =
        sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}) ∧
      ∀ v : SobolevH1 I M, energyForm I w v =
        sInf (subcriticalYamabeQuotient I q '' {w : SobolevH1 I M | w ≠ 0}) *
          ∫ x, SobolevH1.toLp w x ^ (q - 1) * SobolevH1.toLp v x ∂riemannianVolume I M := by
  have hq0 : 0 < q := two_pos.trans_le hq
  have hn : 2 < finrank ℝ E := criticalExponent_pos_iff.1 (hq0.trans hqp)
  obtain ⟨w, hw0, hwN, hmin⟩ := exists_isMinOn_subcriticalYamabeQuotient (I := I) (M := M) hq hqp
  have hw : w ≠ 0 := (SobolevH1.integral_abs_toLp_rpow_pos_iff hn hq0
    (hqp.le.trans (criticalExponent_def _).le)).1 (hwN ▸ one_pos)
  have hY := (isMinOn_iff_eq_csInf hw (bddBelow_image_subcriticalYamabeQuotient hq hqp.le)).1 hmin
  refine ⟨w, hw0, ?_, hY, fun v ↦ ?_⟩
  · rw [← hwN]
    exact integral_congr_ae (hw0.mono fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx])
  rw [energyForm_eq_of_isLocalMin_subcriticalYamabeQuotient (one_lt_two.trans_le hq) hqp.le
    (hmin.isLocalMin (isOpen_ne.mem_nhds hw)) v, hwN, Real.one_rpow, mul_one, hY]
  congr 1
  refine integral_congr_ae (hw0.mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.abs_rpow_sub_two_mul_of_nonneg (one_lt_two.trans_le hq).ne' hx]

end TauCeti.Yamabe
