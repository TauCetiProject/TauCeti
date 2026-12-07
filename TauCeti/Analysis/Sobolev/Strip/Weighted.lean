/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Cutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Weighted estimates for invertible first-order operators on the strip and the cylinder

Let `p ≥ 1` and let `S` be a space of sections `ξ : ℝ × ℝ → V` over the strip `ℝ × [0, 1]` with
jets in `Lᵖ`, invariant under multiplication by `C²` functions of `s`
(`TauCeti.StripSobolev.IsCutoffInvariant`), and let `jetClosure p S` be the closure of its jets,
a Sobolev space `W^{1,p}`. The two examples are the strip with boundary values in two subspaces
`F₀` and `F₁`, such as totally real or Lagrangian subspaces
(`TauCeti.StripSobolev.W1p F₀ F₁ p`), and the cylinder `ℝ × S¹`
(`TauCeti.CylinderSobolev.W1p V p`). Let `D ξ = M (ξ, ∂s ξ, ∂t ξ)` be a first-order operator
with an essentially bounded coefficient field `M`, realized from `jetClosure p S` to
`Lᵖ(ℝ × [0, 1], W)` by `TauCeti.jetOperator p stripMeasure M`, and suppose that `D` is an
isomorphism. For instance, the Cauchy–Riemann operator `∂s + J ∂t` of the strip with boundary
values in two transverse Lagrangian subspaces is an isomorphism on `W^{1,2}`
(`TauCeti.StripSobolev.isInvertible_cauchyRiemann`), and so is the stationary cylinder operator
`∂s + i (∂t - S_t)` over a nondegenerate orbit (`TauCeti.Floer.stationarySobolevEquiv`), once
identified with an operator of the form `jetOperator`. This file shows that the inverse of `D`
stays bounded on spaces with exponential weights of small slope in `s`, and draws the consequence
that the inverse decays exponentially away from the support of the data.

* **The weighted estimate.** There are `δ > 0` and `C` such that for every `C²` weight `w(s)`
  with `w` and `w'` bounded and `|w'| ≤ δ w`, and every `ξ ∈ W^{1,p}`,
  `‖w ξ‖_{W^{1,p}} ≤ C ‖w D ξ‖_{Lᵖ}`
  (`TauCeti.StripSobolev.exists_pos_forall_norm_cutoffL_le`). Multiplication by `w` preserves
  `W^{1,p}` (`TauCeti.StripSobolev.cutoffL`), and it commutes with `D` up to a zeroth-order
  term: `D (w ξ) = w D ξ + w' M (0, ξ, 0)`. Since `|w'| ≤ δ w`, the error is at most `δ` times the
  norm of `M` times `‖w ξ‖`, and for `δ` small against the norm of `D⁻¹` it is absorbed.
* **Exponential decay of the inverse.** With the weights `w = e^{δ h}`, where
  `h(s) = R arctan (±(s - a) / R)` is bounded with `|h'| ≤ 1` and increases away from `a`, the
  weighted estimate becomes a decay estimate. There are `δ > 0` and `C` such that if `f ∈ Lᵖ`
  vanishes for `s > a`, then for every `b ≥ a` the `Lᵖ` norm of the jet of `D⁻¹ f` over the part
  `s ≥ b` of the strip is at most `C e^{-δ (b - a)} ‖f‖`; symmetrically, if `f` vanishes for
  `s < a`, the same bound holds over the part `s ≤ b` for every `b ≤ a`, with `e^{-δ (a - b)}`
  (`TauCeti.StripSobolev.exists_pos_forall_eLpNorm_inverse_restrict_le`). The constants do not
  depend on `a`, `b` or `f`.

The operator need not be translation invariant: only its invertibility and the essential
boundedness of `M` enter, and the boundary conditions, or the periodicity in `t`, are part of the
domain `jetClosure p S`. Splitting `f` into its pieces on the bands `[j, j + 1] × [0, 1]`, the
decay estimate controls the jet of `D⁻¹ f` on `[k, k + 1] × [0, 1]` by the pieces of `f` with
weights `e^{-δ |k - j|}`, which are summable in `j`. This is how the inverse on one Sobolev space
is compared, band by band along the strip or the cylinder, with norms that are local in `s`.

## Main results

* `TauCeti.StripSobolev.exists_pos_forall_norm_cutoffL_le`: the inverse of an invertible
  first-order operator on `jetClosure p S` is bounded for weights of small logarithmic slope.
* `TauCeti.StripSobolev.exists_pos_forall_eLpNorm_inverse_restrict_le`: the inverse decays
  exponentially away from the support of the data, towards both ends of the strip.

## References

* J. M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle
  Schrödinger operators*, Comm. Math. Phys. **34** (1973), 251–270, for the method of conjugating
  an invertible operator by exponential weights of small slope.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operators `∂s + J₀ ∂t + S(s, t)` on the cylinder.
-/

public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsCutoffInvariant S]
  {M : ℝ × ℝ → V × V × V →L[ℝ] W}

/-! ### Multiplication by a weight -/

/-- If `|w'| ≤ δ w` at a point, the jet `w v` is controlled by the jet of `w ξ`:
`‖w v‖ ≤ (1 + δ) ‖cutoffCoeff V w z v‖`. -/
private theorem norm_smul_le_mul_norm_cutoffCoeff {w : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {z : ℝ × ℝ} (hw : |deriv w z.1| ≤ δ * w z.1) (v : V × V × V) :
    ‖w z.1 • v‖ ≤ (1 + δ) * ‖cutoffCoeff V w z v‖ := by
  set x := cutoffCoeff V w z v with hx
  rw [cutoffCoeff_apply] at hx
  have h₁ : ‖w z.1 • v.1‖ ≤ ‖x‖ := by
    rw [show w z.1 • v.1 = x.1 by rw [hx]]; exact norm_fst_le x
  have h₂ : ‖w z.1 • v.2.1 + deriv w z.1 • v.1‖ ≤ ‖x‖ := by
    rw [show w z.1 • v.2.1 + deriv w z.1 • v.1 = x.2.1 by rw [hx]]
    exact (norm_fst_le x.2).trans (norm_snd_le x)
  have h₃ : ‖w z.1 • v.2.2‖ ≤ ‖x‖ := by
    rw [show w z.1 • v.2.2 = x.2.2 by rw [hx]]
    exact (norm_snd_le x.2).trans (norm_snd_le x)
  -- The derivative term is at most `δ ‖w v₁‖ ≤ δ ‖x‖`.
  have h₄ : ‖deriv w z.1 • v.1‖ ≤ δ * ‖x‖ := by
    calc ‖deriv w z.1 • v.1‖ = |deriv w z.1| * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (δ * |w z.1|) * ‖v.1‖ := by
          gcongr; exact hw.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hδ)
      _ = δ * ‖w z.1 • v.1‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
      _ ≤ δ * ‖x‖ := by gcongr
  have hx₀ : ‖x‖ ≤ (1 + δ) * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · rw [Prod.smul_fst]; exact h₁.trans hx₀
  · rw [Prod.smul_snd, Prod.smul_fst]
    calc ‖w z.1 • v.2.1‖
        = ‖(w z.1 • v.2.1 + deriv w z.1 • v.1) - deriv w z.1 • v.1‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x‖ + δ * ‖x‖ := (norm_sub_le _ _).trans (add_le_add h₂ h₄)
      _ = (1 + δ) * ‖x‖ := by ring
  · rw [Prod.smul_snd, Prod.smul_snd]; exact h₃.trans hx₀

/-- **Commuting the operator past a weight.** If `|w'| ≤ δ w`, the operator `D` of `M` applied
to `w ξ` differs from `w D ξ` by at most `δ` times the essential supremum of `M` times the norm of
`w ξ`: the difference is `w' M (0, ξ, 0)`. -/
private theorem norm_jetOperator_cutoffL_sub_le (hM : MemLp M ∞ stripMeasure) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) {B : ℝ} (hwB : ∀ s, |w s| ≤ B) (hw'B : ∀ s, |deriv w s| ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hwδ : ∀ s, |deriv w s| ≤ δ * w s) (y : jetClosure p S) :
    ‖jetOperator p stripMeasure M (cutoffL p hw hwB hw'B y : Lp (V × V × V) p stripMeasure) -
        jetOperator p stripMeasure (fun z ↦ w z.1 • M z) (y : Lp (V × V × V) p stripMeasure)‖ ≤
      δ * lpNorm M ∞ stripMeasure * ‖cutoffL p hw hwB hw'B y‖ := by
  have hwM : MemLp (fun z ↦ w z.1 • M z) ∞ stripMeasure :=
    (memLp_top_comp_fst hw.continuous.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by simpa using hwB s)).smul hM
  rw [← Submodule.norm_coe (cutoffL p hw hwB hw'B y)]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (jetOperator p stripMeasure M
        (cutoffL p hw hwB hw'B y : Lp (V × V × V) p stripMeasure))
      (jetOperator p stripMeasure (fun z ↦ w z.1 • M z) (y : Lp (V × V × V) p stripMeasure)),
    coeFn_jetOperator hM (cutoffL p hw hwB hw'B y : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator hwM (y : Lp (V × V × V) p stripMeasure), coeFn_cutoffL hw hwB hw'B y,
    ae_le_lpNorm_exponent_top hM] with z h₁ h₂ h₃ h₄ h₅
  set v := (y : Lp (V × V × V) p stripMeasure) z
  have h₀ : ‖((0 : V), v.1, (0 : V))‖ ≤ ‖v.1‖ := by simp [Prod.norm_def]
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄, smul_apply, (M z).apply_cutoffCoeff, add_sub_cancel_left]
  calc ‖deriv w z.1 • M z (0, v.1, 0)‖ = |deriv w z.1| * ‖M z (0, v.1, 0)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (δ * |w z.1|) * (lpNorm M ∞ stripMeasure * ‖v.1‖) := by
        gcongr
        · exact (hwδ z.1).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hδ)
        · exact ((M z).le_opNorm _).trans (mul_le_mul h₅ h₀ (norm_nonneg _) lpNorm_nonneg)
    _ = δ * lpNorm M ∞ stripMeasure * ‖w z.1 • v.1‖ := by
        rw [norm_smul, Real.norm_eq_abs]; ring
    _ ≤ δ * lpNorm M ∞ stripMeasure * ‖cutoffCoeff V w z v‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hδ lpNorm_nonneg)
        calc ‖w z.1 • v.1‖ = ‖(cutoffCoeff V w z v).1‖ := by rw [cutoffCoeff_apply]
          _ ≤ ‖cutoffCoeff V w z v‖ := norm_fst_le _

/-! ### The weighted estimate -/

/-- **The weighted estimate for an invertible first-order operator.** If the operator `D` of an
essentially bounded coefficient field `M` is an isomorphism from `W^{1,p} = jetClosure p S` onto
`Lᵖ`, there are `δ > 0` and `C ≥ 0` such that for every `C²` weight `w(s)` with `w` and `w'`
bounded and `|w'| ≤ δ w`, and every `ξ ∈ W^{1,p}`, the jet of `w ξ` is bounded by `C` times the
norm of `w D ξ`, the operator of the coefficient field `w(s) M`. -/
theorem exists_pos_forall_norm_cutoffL_le (hM : MemLp M ∞ stripMeasure)
    (hD : ((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).IsInvertible) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) {B : ℝ} (hwB : ∀ s, |w s| ≤ B)
      (hw'B : ∀ s, |deriv w s| ≤ B), (∀ s, |deriv w s| ≤ δ * w s) → ∀ y : jetClosure p S,
      ‖cutoffL p hw hwB hw'B y‖ ≤
        C * ‖jetOperator p stripMeasure (fun z ↦ w z.1 • M z)
          (y : Lp (V × V × V) p stripMeasure)‖ := by
  set D := (jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL
  set C₀ := ‖D.inverse‖
  set K := lpNorm M ∞ stripMeasure
  have hC₀ : 0 ≤ C₀ := norm_nonneg D.inverse
  have hK : 0 ≤ K := lpNorm_nonneg
  refine ⟨1 / (2 * (C₀ + 1) * (K + 1)), by positivity, 2 * C₀, by positivity, ?_⟩
  intro w hw B hwB hw'B hwδ y
  set δ := 1 / (2 * (C₀ + 1) * (K + 1)) with hδ
  set x := cutoffL p hw hwB hw'B y
  have hR := norm_jetOperator_cutoffL_sub_le hM hw hwB hw'B (by positivity) hwδ y
  -- Invert `D`: `‖w y‖ ≤ C₀ (‖w D y‖ + δ K ‖w y‖)`, and `C₀ δ K ≤ 1 / 2`.
  have hxD : ‖x‖ ≤ C₀ * ‖jetOperator p stripMeasure M (x : Lp (V × V × V) p stripMeasure)‖ := by
    calc ‖x‖ = ‖D.inverse (D x)‖ := by rw [hD.inverse_apply_self]
      _ ≤ C₀ * ‖D x‖ := D.inverse.le_opNorm _
      _ = C₀ * ‖jetOperator p stripMeasure M (x : Lp (V × V × V) p stripMeasure)‖ := by
          simp only [D, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have hδK : C₀ * (δ * K) ≤ 1 / 2 := by
    have h : C₀ * (δ * K) = C₀ * K / (2 * (C₀ + 1) * (K + 1)) := by rw [hδ]; ring
    rw [h, div_le_iff₀ (by positivity)]
    nlinarith
  have htri := norm_sub_norm_le (jetOperator p stripMeasure M (x : Lp (V × V × V) p stripMeasure))
    (jetOperator p stripMeasure (fun z ↦ w z.1 • M z) (y : Lp (V × V × V) p stripMeasure))
  have hmul := mul_le_mul_of_nonneg_right hδK (norm_nonneg x)
  nlinarith

/-! ### Exponential decay of the inverse -/

/-- The exponential weight `e^{δ h(s)}` with exponent `h(s) = R arctan (ε (s - a) / R)`, which is
bounded and has slope at most `|ε|`. -/
private def arctanWeight (δ R ε a s : ℝ) : ℝ :=
  Real.exp (δ * (R * arctan (ε * (s - a) / R)))

private theorem arctanWeight_pos (δ R ε a s : ℝ) : 0 < arctanWeight δ R ε a s :=
  Real.exp_pos _

private theorem contDiff_arctanWeight (δ R ε a : ℝ) : ContDiff ℝ 2 (arctanWeight δ R ε a) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const R).arctan)))

/-- For `|ε| = 1` the weight has logarithmic slope at most `δ`: `|w'| ≤ δ w`. -/
private theorem abs_deriv_arctanWeight_le {δ R ε : ℝ} (hδ : 0 ≤ δ) (hR : R ≠ 0) (hε : |ε| = 1)
    (a s : ℝ) : |deriv (arctanWeight δ R ε a) s| ≤ δ * arctanWeight δ R ε a s := by
  have hh : HasDerivAt (fun s ↦ R * arctan (ε * (s - a) / R))
      (ε / (1 + (ε * (s - a) / R) ^ 2)) s := by
    have h := ((((hasDerivAt_id' s).sub_const a).const_mul ε).div_const R).arctan.const_mul R
    convert h using 1
    field_simp
  have hslope : |ε / (1 + (ε * (s - a) / R) ^ 2)| ≤ 1 := by
    rw [abs_div, hε, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (ε * (s - a) / R)]) (by positivity)
  unfold arctanWeight
  rw [((hh.const_mul δ).exp).deriv, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hδ]
  calc Real.exp (δ * (R * arctan (ε * (s - a) / R))) * (δ * |ε / (1 + (ε * (s - a) / R) ^ 2)|)
      ≤ Real.exp (δ * (R * arctan (ε * (s - a) / R))) * (δ * 1) := by gcongr
    _ = δ * Real.exp (δ * (R * arctan (ε * (s - a) / R))) := by ring

/-- The weight is at most `e^{δ R π / 2}`. -/
private theorem arctanWeight_le {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) (ε a s : ℝ) :
    arctanWeight δ R ε a s ≤ Real.exp (δ * (R * (π / 2))) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le hR) hδ)

/-- The weight is at most `1` where `ε (s - a) ≤ 0`. -/
private theorem arctanWeight_le_one {δ R ε a s : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hs : ε * (s - a) ≤ 0) : arctanWeight δ R ε a s ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hδ (mul_nonpos_of_nonneg_of_nonpos hR
    ((arctan_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg hs hR)).trans_eq arctan_zero)))

/-- With `R = max d 1`, the weight is at least `e^{δ π (d - 1) / 4}` where `ε (s - a) ≥ d`. -/
private theorem exp_le_arctanWeight {δ ε a s d : ℝ} (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hs : d ≤ ε * (s - a)) :
    Real.exp (δ * (π / 4 * (d - 1))) ≤ arctanWeight δ (max d 1) ε a s := by
  have hR : 0 < max d 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hδ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (arctan_strictMono.monotone (div_le_div_of_nonneg_right hs hR.le)) hR.le)
  rcases le_total 1 d with h1 | h1
  · rw [max_eq_left h1, div_self (by linarith), arctan_one]
    nlinarith [pi_pos]
  · nlinarith [pi_pos, mul_nonneg hR.le (arctan_nonneg.2 (div_nonneg hd hR.le))]

/-- **From the weighted estimate to a decay estimate.** If `|w'| ≤ δ w` and `w ≥ c > 0` on a
measurable set `T`, the `Lᵖ` norm of the jet of `ξ` over `T` is at most `(1 + δ) / c` times the
norm of `w ξ`. -/
private theorem eLpNorm_restrict_le_of_le {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) {B : ℝ}
    (hwB : ∀ s, |w s| ≤ B) (hw'B : ∀ s, |deriv w s| ≤ B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hwδ : ∀ s, |deriv w s| ≤ δ * w s) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) {c : ℝ}
    (hc : 0 < c) (hcw : ∀ z ∈ T, c ≤ w z.1) (y : jetClosure p S) :
    eLpNorm (y : Lp (V × V × V) p stripMeasure) p (stripMeasure.restrict T) ≤
      ENNReal.ofReal ((1 + δ) / c * ‖cutoffL p hw hwB hw'B y‖) := by
  have hpt : ∀ᵐ z ∂stripMeasure.restrict T, ‖(y : Lp (V × V × V) p stripMeasure) z‖ ≤
      (1 + δ) / c * ‖(cutoffL p hw hwB hw'B y : Lp (V × V × V) p stripMeasure) z‖ := by
    filter_upwards [ae_restrict_of_ae (coeFn_cutoffL hw hwB hw'B y), ae_restrict_mem hT]
      with z h₁ h₂
    have hsm := norm_smul_le_mul_norm_cutoffCoeff (V := V) hδ (hwδ z.1)
      ((y : Lp (V × V × V) p stripMeasure) z)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc.trans_le (hcw z h₂)), ← h₁] at hsm
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [hcw z h₂, norm_nonneg ((y : Lp (V × V × V) p stripMeasure) z)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _).restrict hpt p).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ← Submodule.norm_coe (cutoffL p hw hwB hw'B y),
    Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  gcongr
  exact Measure.restrict_le_self

/-- If `0 < w ≤ 1` wherever `D ξ` does not vanish, then `‖w D ξ‖ ≤ ‖D ξ‖`. -/
private theorem norm_jetOperator_smul_le (hM : MemLp M ∞ stripMeasure) {w : ℝ → ℝ}
    (hw : Continuous w) {B : ℝ} (hwB : ∀ s, |w s| ≤ B) (hw₀ : ∀ s, 0 < w s)
    (y : Lp (V × V × V) p stripMeasure)
    (h : ∀ᵐ z ∂stripMeasure, 1 < w z.1 → jetOperator p stripMeasure M y z = 0) :
    ‖jetOperator p stripMeasure (fun z ↦ w z.1 • M z) y‖ ≤ ‖jetOperator p stripMeasure M y‖ := by
  have hwM : MemLp (fun z ↦ w z.1 • M z) ∞ stripMeasure :=
    (memLp_top_comp_fst hw.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by simpa using hwB s)).smul hM
  rw [← one_mul ‖jetOperator p stripMeasure M y‖]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_jetOperator hwM y, coeFn_jetOperator hM y, h] with z h₁ h₂ h₃
  rw [h₁, smul_apply, ← h₂, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (hw₀ z.1)]
  by_cases hz : 1 < w z.1
  · rw [h₃ hz, norm_zero, mul_zero]
  · exact mul_le_of_le_one_left (norm_nonneg _) (not_lt.1 hz)

/-- The core of the decay estimate, along the direction `ε = ±1`: if `f` vanishes where
`ε (s - a) > 0`, the jet of `D⁻¹ f` over the part `ε (s - a) ≥ d` of the strip is
exponentially small in `d`. -/
private theorem exists_pos_forall_eLpNorm_inverse_restrict_le_of_abs_eq_one
    (hM : MemLp M ∞ stripMeasure)
    (hD : ((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).IsInvertible) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {ε : ℝ}, |ε| = 1 → ∀ (f : Lp W p stripMeasure) (a : ℝ) {d : ℝ}, 0 ≤ d →
      (∀ᵐ z ∂stripMeasure, 0 < ε * (z.1 - a) → f z = 0) →
      eLpNorm (((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).inverse f :
          Lp (V × V × V) p stripMeasure) p
          (stripMeasure.restrict {z | d ≤ ε * (z.1 - a)}) ≤
        ENNReal.ofReal (C * Real.exp (-(δ * d)) * ‖f‖) := by
  obtain ⟨δ, hδ, C₀, hC₀, hest⟩ := exists_pos_forall_norm_cutoffL_le hM hD
  refine ⟨δ * (π / 4), by positivity, C₀ * (1 + δ) * Real.exp (δ * (π / 4)), by positivity, ?_⟩
  intro ε hε f a d hd hf
  -- The weight `w = e^{δ h}` with `h(s) = R arctan (ε (s - a) / R)` and `R = max d 1`.
  set R := max d 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set w := arctanWeight δ R ε a
  have hwδ := abs_deriv_arctanWeight_le hδ.le hR.ne' hε a
  set B := (1 + δ) * Real.exp (δ * (R * (π / 2)))
  have hwB : ∀ s, |w s| ≤ B := fun s ↦ by
    rw [abs_of_pos (arctanWeight_pos _ _ _ _ _)]
    exact (arctanWeight_le hδ.le hR.le ε a s).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  have hw'B : ∀ s, |deriv w s| ≤ B := fun s ↦ (hwδ s).trans <|
    (mul_le_mul_of_nonneg_left (arctanWeight_le hδ.le hR.le ε a s) hδ.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hw := contDiff_arctanWeight δ R ε a
  set y := ((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).inverse f
  have hDy : jetOperator p stripMeasure M (y : Lp (V × V × V) p stripMeasure) = f := by
    simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using
      hD.self_apply_inverse f
  -- The weighted norm of `D⁻¹ f` is at most `C₀ ‖w f‖ ≤ C₀ ‖f‖`, since `w ≤ 1` where `f ≠ 0`.
  have hJ := norm_jetOperator_smul_le hM hw.continuous hwB (arctanWeight_pos δ R ε a)
    (y : Lp (V × V × V) p stripMeasure) (by
      rw [hDy]
      exact hf.mono fun z hz h1 ↦ hz (not_le.1 fun h ↦
        (arctanWeight_le_one hδ.le hR.le h).not_gt h1))
  rw [hDy] at hJ
  have hxf := (hest hw hwB hw'B hwδ y).trans (mul_le_mul_of_nonneg_left hJ hC₀)
  -- On the part `ε (s - a) ≥ d` the weight is at least `e^{δ π (d - 1) / 4}`.
  refine (eLpNorm_restrict_le_of_le hw hwB hw'B hδ.le hwδ
    (measurableSet_le measurable_const (by fun_prop)) (Real.exp_pos (δ * (π / 4 * (d - 1))))
    (fun z hz ↦ exp_le_arctanWeight hδ.le hd hz) y).trans (ENNReal.ofReal_le_ofReal ?_)
  calc (1 + δ) / Real.exp (δ * (π / 4 * (d - 1))) * ‖cutoffL p hw hwB hw'B y‖
      ≤ (1 + δ) / Real.exp (δ * (π / 4 * (d - 1))) * (C₀ * ‖f‖) := by gcongr
    _ = C₀ * (1 + δ) * Real.exp (δ * (π / 4)) * Real.exp (-(δ * (π / 4) * d)) * ‖f‖ := by
        rw [div_eq_mul_inv, ← Real.exp_neg,
          show -(δ * (π / 4 * (d - 1))) = δ * (π / 4) + -(δ * (π / 4) * d) by ring, Real.exp_add]
        ring

/-- **Exponential decay of the inverse of an invertible first-order operator.**
If the operator `D` of an essentially bounded coefficient field `M` is an isomorphism from
`W^{1,p}` onto `Lᵖ`, there are `δ > 0` and `C ≥ 0` such that for all `f ∈ Lᵖ` and `a ≤ b`:

* if `f` vanishes almost everywhere where `s > a`, the jet of `D⁻¹ f` has `Lᵖ` norm at most
  `C e^{-δ (b - a)} ‖f‖` over the part `s ≥ b` of the strip;
* if `f` vanishes almost everywhere where `s < b`, the jet of `D⁻¹ f` has `Lᵖ` norm at most
  `C e^{-δ (b - a)} ‖f‖` over the part `s ≤ a` of the strip. -/
theorem exists_pos_forall_eLpNorm_inverse_restrict_le (hM : MemLp M ∞ stripMeasure)
    (hD : ((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).IsInvertible) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (f : Lp W p stripMeasure) {a b : ℝ}, a ≤ b →
      ((∀ᵐ z ∂stripMeasure, a < z.1 → f z = 0) →
        eLpNorm (((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).inverse f :
            Lp (V × V × V) p stripMeasure) p (stripMeasure.restrict {z | b ≤ z.1}) ≤
          ENNReal.ofReal (C * Real.exp (-(δ * (b - a))) * ‖f‖)) ∧
      ((∀ᵐ z ∂stripMeasure, z.1 < b → f z = 0) →
        eLpNorm (((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).inverse f :
            Lp (V × V × V) p stripMeasure) p (stripMeasure.restrict {z | z.1 ≤ a}) ≤
          ENNReal.ofReal (C * Real.exp (-(δ * (b - a))) * ‖f‖)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_pos_forall_eLpNorm_inverse_restrict_le_of_abs_eq_one hM hD
  refine ⟨δ, hδ, C, hC, fun f a b hab ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩⟩
  · have hset : {z : ℝ × ℝ | b - a ≤ 1 * (z.1 - a)} = {z | b ≤ z.1} := by
      ext z; simp only [mem_ofPred_eq, one_mul, sub_le_sub_iff_right]
    have := h (ε := 1) (by simp) f a (sub_nonneg.2 hab)
      (hf.mono fun z hz hpos ↦ hz (by linarith))
    rwa [hset] at this
  · have hset : {z : ℝ × ℝ | b - a ≤ -1 * (z.1 - b)} = {z | z.1 ≤ a} := by
      ext z; simp only [mem_ofPred_eq]; constructor <;> intro <;> linarith
    have := h (ε := -1) (by simp) f b (sub_nonneg.2 hab)
      (hf.mono fun z hz hpos ↦ hz (by linarith))
    rwa [hset] at this

end TauCeti.StripSobolev
