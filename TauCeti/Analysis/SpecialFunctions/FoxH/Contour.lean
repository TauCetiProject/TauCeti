/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Basic
public import TauCeti.Analysis.Contour.Residue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Compactness.Normed
import TauCeti.Analysis.MellinTransform.LineShift
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# The Fox H-function on a separating contour

In the logarithmic variable `w`, the Mellin–Barnes integral on any vertical line avoiding
the poles converges for `|Im w| < π Δ / 2`. The line can pass on the wrong side of finitely
many poles.
`TauCeti.FoxHParams.foxHContour` adds a residue for each left pole to the right of the line
and subtracts one for each right pole to its left. For disjoint pole families,
`TauCeti.FoxHParams.foxHLog_eq_foxHContour` identifies the result on every admissible line
with the same function of `w`.

The strict inequality leaves room to absorb the polynomial factors in the shifted Stirling
bounds into exponentials. Uniform decay on closed vertical strips then gives the line shift
by `TauCeti.mellinInv_eq_sum_residue_add` at argument one.

`TauCeti.FoxHParams.differentiableOn_foxHLog` gives holomorphy on the strip. As in
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.Barnes.Analyticity`, we use
`TauCeti.analyticOnNhd_integral_of_dominated` on the line and `TauCeti.analyticAt_circleIntegral`
around isolated poles. Here two values of the integrand at `w = ±iθ` suffice to dominate
the tails locally.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, §2.4,
  Lemma 2.4 and (2.4.6).
* A. P. Prudnikov, Yu. A. Brychkov and O. I. Marichev, *Integrals and Series*, vol. 3,
  8.3.1.1 and 8.3.2.5.
-/

public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped Real Topology

namespace TauCeti.FoxHParams

/-! ### Exponential decay on the tails -/

-- Use either shifted Stirling bound on one of the four parameter lists. A strict increase
-- in the rate absorbs all polynomial factors, including when the slope is negative.
private theorem eventually_group_le (u v : ℝ) (G : ℂ → ℂ) (k : ℝ)
    (hG : ∀ (z : ℂ) (a b : ℝ), ∃ C K T : ℝ, ∀ x ∈ Icc a b, ∀ t : ℝ, T ≤ |t| →
      ‖G (z + (x + t * I))‖ ≤ C * (1 + |t|) ^ K * Real.exp (k * |t|))
    (z : ℂ × ℝ → ℂ) (b : ℂ × ℝ → ℝ) (l : List (ℂ × ℝ))
    (hb : ∀ p ∈ l, |b p| = p.2 ∧ 0 < p.2) {r : ℝ} (hr : k * (l.map Prod.snd).sum < r) :
    ∀ᶠ t : ℝ in cocompact ℝ, ∀ x ∈ Icc u v,
      ‖(l.map fun p => G (z p + b p * (x + t * I))).prod‖ ≤ Real.exp (r * |t|) := by
  induction l generalizing r with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero] at hr
    exact Eventually.of_forall fun t _ _ => by
      simpa using Real.one_le_exp (mul_nonneg hr.le (abs_nonneg t))
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add] at hr
    obtain ⟨a, ha, ha'⟩ := exists_between (show k * p.2 < r - k * (l.map Prod.snd).sum by
      linarith)
    have ht := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq)) (r := r - a) (by linarith)
    obtain ⟨he, hp⟩ := hb p (by simp)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn
      (f := fun x => b p * x) (by fun_prop)
    obtain ⟨C, K, T, h⟩ := hG (z p) (-M) M
    have hlim := (tendsto_one_add_abs_rpow_mul_exp_neg_mul_abs K
      (sub_pos.mpr ((lt_div_iff₀ hp).2 ha))).const_mul C
    rw [mul_zero] at hlim
    have hmul := tendsto_cocompact_mul_left₀ (abs_pos.mp (he.symm ▸ hp : 0 < |b p|))
    filter_upwards [ht, hmul.eventually (hlim.eventually (gt_mem_nhds zero_lt_one)),
      (tendsto_abs_cocompact_atTop.comp hmul).eventually (eventually_ge_atTop T)]
      with t ht hsmall hlarge
    intro x hx
    have hx' : b p * x ∈ Icc (-M) M := abs_le.mp (by simpa using hM x hx)
    have hf : ‖G (z p + b p * (x + t * I))‖ ≤ Real.exp (a * |t|) := by
      have h₁ := h _ hx' (b p * t) hlarge
      push_cast at h₁
      rw [mul_add, ← mul_assoc]
      refine h₁.trans ?_
      calc
        _ = C * ((1 + |b p * t|) ^ K * Real.exp (-((a / p.2 - k) * |b p * t|))) *
            Real.exp (a * |t|) := by
          simp only [mul_assoc, ← Real.exp_add, abs_mul, he]
          congr 3
          field_simp
          ring
        _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le (le_of_lt hsmall)
    simp only [List.map_cons, List.prod_cons]
    refine (norm_mul_le_of_le hf (ht x hx)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

variable {P : FoxHParams} {w : ℂ} {c d : ℝ}

-- Allocate an equal part of the available slack to each parameter group.
private theorem eventually_kernel_le (P : FoxHParams) (u v : ℝ)
    {r : ℝ} (hr : -(π / 2) * P.delta < r) :
    ∀ᶠ t : ℝ in cocompact ℝ, ∀ x ∈ Icc u v,
      ‖P.foxHKernel (x + t * I)‖ ≤ Real.exp (r * |t|) := by
  let ε := (r - -(π / 2) * P.delta) / 4
  have he : 0 < ε := by unfold ε; linarith
  have hN := eventually_group_le u v Gamma (-(π / 2)) (fun z a b => by
    obtain ⟨C, _, h⟩ := exists_norm_Gamma_add_vertical_strip_le z a b
    exact ⟨C, h⟩)
  have hD := eventually_group_le u v (fun z => (Gamma z)⁻¹) (π / 2) (fun z a b => by
    obtain ⟨C, _, K, h⟩ := exists_norm_inv_Gamma_add_vertical_strip_le z a b
    exact ⟨C, K, 0, fun x hx t _ => h x hx t⟩)
  have h₁ := hN Prod.fst Prod.snd P.bTop (fun p hp =>
    ⟨abs_of_pos (P.bTop_pos hp), P.bTop_pos hp⟩) (lt_add_of_pos_right _ he)
  have h₂ := hN (1 - ·.1) (-·.2) P.aTop (fun p hp =>
    ⟨(abs_neg _).trans (abs_of_pos (P.aTop_pos hp)), P.aTop_pos hp⟩) (lt_add_of_pos_right _ he)
  have h₃ := hD (1 - ·.1) (-·.2) P.bBot (fun p hp =>
    ⟨(abs_neg _).trans (abs_of_pos (P.bBot_pos hp)), P.bBot_pos hp⟩) (lt_add_of_pos_right _ he)
  have h₄ := hD Prod.fst Prod.snd P.aBot (fun p hp =>
    ⟨abs_of_pos (P.aBot_pos hp), P.aBot_pos hp⟩) (lt_add_of_pos_right _ he)
  filter_upwards [h₁, h₂, h₃, h₄] with t h₁ h₂ h₃ h₄
  intro x hx
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at h₂ h₃
  rw [foxHKernel_def]
  have h₁₂ := norm_mul_le_of_le (h₁ x hx) (h₂ x hx)
  refine (norm_mul_le_of_le (norm_mul_le_of_le h₁₂ (h₃ x hx)) (h₄ x hx)).trans_eq ?_
  simp only [← Real.exp_add, ε, delta_def]
  congr 1
  ring

/-- Uniform exponential bound at both ends of a closed vertical strip. Every positive rate
strictly below the angular margin gives exponential decay. -/
theorem eventually_norm_foxHIntegrand_le (P : FoxHParams) (u v : ℝ) {a : ℝ}
    (ha : a < π / 2 * P.delta - |w.im|) :
    ∀ᶠ t : ℝ in cocompact ℝ, ∀ x ∈ Icc u v,
      ‖P.foxHIntegrand w (x + t * I)‖ ≤ Real.exp (-(a * |t|)) := by
  obtain ⟨r, hr, hr'⟩ := exists_between (show -(π / 2) * P.delta < -a - |w.im| by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn
    (f := fun x : ℝ => x * w.re) (by fun_prop)
  have hpos : 0 < -a - |w.im| - r := by linarith
  filter_upwards [P.eventually_kernel_le u v hr,
    tendsto_abs_cocompact_atTop.eventually (eventually_ge_atTop (M / (-a - |w.im| - r)))]
    with t ht ht'
  intro x hx
  rw [foxHIntegrand_def, norm_mul, norm_exp]
  refine (mul_le_mul_of_nonneg_right (ht x hx) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hx' := hM x hx
  rw [Real.norm_eq_abs] at hx'
  have him := le_abs_self (t * w.im)
  rw [abs_mul] at him
  rw [neg_re, mul_re]
  simp
  linarith [(div_le_iff₀ hpos).mp ht', (abs_le.mp hx').1]

/-- Absolute convergence on a vertical line missing all poles (Paris–Kaminski, Rule 1). -/
theorem integrable_foxHIntegrand_line (hw : |w.im| < π / 2 * P.delta)
    (hc : P.LineAvoidsPoles c) :
    Integrable fun t : ℝ => P.foxHIntegrand w (c + t * I) := by
  obtain ⟨a, ha, ha'⟩ := exists_between (sub_pos.mpr hw)
  refine (continuous_foxHIntegrand_line w hc).locallyIntegrable.integrable_of_isBigO_cocompact
    (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩) ((integrable_exp_neg_mul_abs ha).integrableAtFilter _)
  filter_upwards [P.eventually_norm_foxHIntegrand_le c c ha'] with t ht
  simpa using ht c ⟨le_rfl, le_rfl⟩

/-- The integrand tends to zero at both ends, uniformly on any closed vertical strip. -/
theorem tendsto_foxHIntegrand_vertical (hw : |w.im| < π / 2 * P.delta) (u v : ℝ) :
    Tendsto (fun q : ℝ × ℝ => P.foxHIntegrand w (q.2 + q.1 * I))
      (cocompact ℝ ×ˢ 𝓟 (Icc u v)) (𝓝 0) := by
  obtain ⟨a, ha, ha'⟩ := exists_between (sub_pos.mpr hw)
  have h : Tendsto (fun t : ℝ => Real.exp (-(a * |t|))) (cocompact ℝ) (𝓝 0) := by
    simpa using tendsto_one_add_abs_rpow_mul_exp_neg_mul_abs 0 ha
  refine squeeze_zero_norm' ?_ (h.comp tendsto_fst)
  exact mem_prod_principal.mpr (P.eventually_norm_foxHIntegrand_le u v ha')

/-! ### The separating contour -/

/-- The normalized line integral with detours around the finitely many poles on the wrong
side of the line. Each distinct point contributes once, whatever its pole order. -/
def foxHContour (P : FoxHParams) (c : ℝ) (w : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * (∫ t : ℝ, P.foxHIntegrand w (c + t * I)) +
    (∑ᶠ s ∈ P.leftPoles ∩ {s | c < s.re}, Contour.residue (P.foxHIntegrand w) s) -
    ∑ᶠ s ∈ P.rightPoles ∩ {s | s.re < c}, Contour.residue (P.foxHIntegrand w) s

theorem foxHContour_def (P : FoxHParams) (c : ℝ) (w : ℂ) :
    P.foxHContour c w =
      (2 * π : ℂ)⁻¹ * (∫ t : ℝ, P.foxHIntegrand w (c + t * I)) +
        (∑ᶠ s ∈ P.leftPoles ∩ {s | c < s.re}, Contour.residue (P.foxHIntegrand w) s) -
        ∑ᶠ s ∈ P.rightPoles ∩ {s | s.re < c}, Contour.residue (P.foxHIntegrand w) s := (rfl)

/-- An abscissa avoiding both families of poles. -/
def foxHAbscissa (P : FoxHParams) : ℝ := Classical.epsilon P.LineAvoidsPoles

/-- The chosen line meets no pole. -/
@[simp]
theorem lineAvoidsPoles_foxHAbscissa (P : FoxHParams) : P.LineAvoidsPoles P.foxHAbscissa :=
  Classical.epsilon_spec P.exists_lineAvoidsPoles

/-- The Fox H-function in the logarithmic variable, evaluated on a chosen separating contour.
Its contour-independent interpretation applies to separated parameters in the open strip
`|Im w| < π Δ / 2`. -/
def foxHLog (P : FoxHParams) (w : ℂ) : ℂ := P.foxHContour P.foxHAbscissa w

theorem foxHLog_def (P : FoxHParams) (w : ℂ) :
    P.foxHLog w = P.foxHContour P.foxHAbscissa w := (rfl)

private theorem integral_foxHIntegrand_eq_finsum_add (hw : |w.im| < π / 2 * P.delta)
    (hd : P.LineAvoidsPoles d) (hc : P.LineAvoidsPoles c) (hdc : d ≤ c) :
    (2 * π : ℂ)⁻¹ * (∫ t : ℝ, P.foxHIntegrand w (c + t * I)) =
      (∑ᶠ s ∈ (P.leftPoles ∪ P.rightPoles) ∩ {s | s.re ∈ Icc d c},
        Contour.residue (P.foxHIntegrand w) s) +
      (2 * π : ℂ)⁻¹ * (∫ t : ℝ, P.foxHIntegrand w (d + t * I)) := by
  have hfin := P.finite_poles_inter_re_mem_Icc d c
  have hint : ∀ s ∈ hfin.toFinset, d < s.re ∧ s.re < c := by
    intro s hs
    obtain ⟨hp, hds, hsc⟩ := hfin.mem_toFinset.mp hs
    exact ⟨hds.lt_of_ne (lineAvoidsPoles_iff.mp hd s hp).symm,
      hsc.lt_of_ne (lineAvoidsPoles_iff.mp hc s hp)⟩
  have hdiff : ∀ s : ℂ, d ≤ s.re → s.re ≤ c → s ∉ hfin.toFinset →
      DifferentiableAt ℂ (P.foxHIntegrand w) s := fun s h₁ h₂ hs =>
    differentiableAt_foxHIntegrand w fun hp => hs (hfin.mem_toFinset.mpr ⟨hp, h₁, h₂⟩)
  have h := mellinInv_eq_sum_residue_add hdc zero_le_one hfin.toFinset hint
    (fun s hs => (hdiff s hs.1.1 hs.1.2 hs.2).continuousAt.continuousWithinAt)
    (fun s hs => (hdiff s hs.1.1.le hs.1.2.le hs.2).differentiableWithinAt)
    (integrable_foxHIntegrand_line hw hc) (integrable_foxHIntegrand_line hw hd)
    (tendsto_foxHIntegrand_vertical hw d c)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simpa [mellinInv, Complex.real_smul] using h

private theorem foxHContour_eq_of_le (hP : P.Separated) (hw : |w.im| < π / 2 * P.delta)
    (hd : P.LineAvoidsPoles d) (hc : P.LineAvoidsPoles c) (hdc : d ≤ c) :
    P.foxHContour d w = P.foxHContour c w := by
  let S := {s : ℂ | s.re ∈ Icc d c}
  have hL : (P.leftPoles ∩ S).Finite :=
    (P.finite_leftPoles_inter_le_re d).subset (by grind)
  have hR : (P.rightPoles ∩ S).Finite :=
    (P.finite_rightPoles_inter_re_le c).subset (by grind)
  have hLc : (P.leftPoles ∩ {s | c < s.re}).Finite :=
    (P.finite_leftPoles_inter_le_re c).subset (by grind)
  have hRd : (P.rightPoles ∩ {s | s.re < d}).Finite :=
    (P.finite_rightPoles_inter_re_le d).subset (by grind)
  have eL : P.leftPoles ∩ {s | d < s.re} =
      (P.leftPoles ∩ S) ∪ (P.leftPoles ∩ {s | c < s.re}) := by
    ext s
    have h : s ∈ P.leftPoles → s.re ≠ d :=
      fun hp => lineAvoidsPoles_iff.mp hd s (Or.inl hp)
    grind
  have eR : P.rightPoles ∩ {s | s.re < c} =
      (P.rightPoles ∩ S) ∪ (P.rightPoles ∩ {s | s.re < d}) := by
    ext s
    have h : s ∈ P.rightPoles → s.re ≠ c :=
      fun hp => lineAvoidsPoles_iff.mp hc s (Or.inr hp)
    grind
  have hdis := separated_iff_disjoint.mp hP
  rw [foxHContour_def, foxHContour_def, integral_foxHIntegrand_eq_finsum_add hw hd hc hdc,
    union_inter_distrib_right,
    finsum_mem_union (hdis.mono inter_subset_left inter_subset_left) hL hR, eL, eR,
    finsum_mem_union (by grind) hL hLc,
    finsum_mem_union (by grind) hR hRd]
  abel

/-- **Independence of the separating contour.** For separated parameters in the convergence
strip the line integral converges absolutely and, with the residue corrections, gives the
Fox H-function on every line missing the poles. -/
theorem foxHLog_eq_foxHContour (hP : P.Separated) (hw : |w.im| < π / 2 * P.delta)
    (hc : P.LineAvoidsPoles c) :
    Integrable (fun t : ℝ => P.foxHIntegrand w (c + t * I)) ∧ P.foxHLog w = P.foxHContour c w := by
  refine ⟨integrable_foxHIntegrand_line hw hc, ?_⟩
  rw [foxHLog_def]
  rcases le_total P.foxHAbscissa c with h | h
  · exact foxHContour_eq_of_le hP hw P.lineAvoidsPoles_foxHAbscissa hc h
  · exact (foxHContour_eq_of_le hP hw hc P.lineAvoidsPoles_foxHAbscissa h).symm

/-- On a line strictly between the two pole families there are no residue corrections. -/
theorem foxHLog_eq_integral (hw : |w.im| < π / 2 * P.delta)
    (hl : ∀ p ∈ P.leftPoles, p.re < c) (hr : ∀ p ∈ P.rightPoles, c < p.re) :
    P.foxHLog w = (2 * π : ℂ)⁻¹ * ∫ t : ℝ, P.foxHIntegrand w (c + t * I) := by
  have h := foxHLog_eq_foxHContour (separated_of_forall_re_lt hl hr) hw
    (lineAvoidsPoles_of_forall_re_lt hl hr)
  have hL : P.leftPoles ∩ {s | c < s.re} = ∅ :=
    eq_empty_of_forall_notMem fun _ hs => (hl _ hs.1).not_gt hs.2
  have hR : P.rightPoles ∩ {s | s.re < c} = ∅ :=
    eq_empty_of_forall_notMem fun _ hs => (hr _ hs.1).not_gt hs.2
  simp [h.2, foxHContour_def, hL, hR]

/-! ### Holomorphy in the logarithmic variable -/

/-- A residue depends holomorphically on `w`, even at a multiple pole. -/
theorem differentiable_residue_foxHIntegrand (P : FoxHParams) (p : ℂ) :
    Differentiable ℂ fun w => Contour.residue (P.foxHIntegrand w) p := by
  have hav : ∀ᶠ s in 𝓝[≠] p, s ∉ P.leftPoles ∪ P.rightPoles := by
    have hf := P.finite_poles_inter_re_mem_Icc (p.re - 1) (p.re + 1)
    have hn := continuous_re.continuousAt (x := p) |>.eventually
      (Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _))
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
      hf.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite p)] with s hs h
    exact fun hp => h ⟨hp, hs⟩
  obtain ⟨r, hr, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_closedBall _).eventually_iff.1 hav
  have he (w : ℂ) := Contour.residue_eq_circleIntegral (f := P.foxHIntegrand w) hr
    (fun s hs => (differentiableAt_foxHIntegrand w (hball hs)).differentiableWithinAt)
  simp_rw [he, smul_eq_mul]
  intro w
  refine (analyticAt_const.mul (analyticAt_circleIntegral (c := p) (R := r) (p₀ := w)
    (f := fun q : ℂ × ℂ => P.foxHIntegrand q.1 q.2) fun s hs => ?_)).differentiableAt
  rw [abs_of_pos hr] at hs
  have hs' : s ∉ P.leftPoles ∪ P.rightPoles := by
    refine hball ⟨Metric.sphere_subset_closedBall hs, ?_⟩
    rintro (rfl : s = p)
    simp [hr.ne] at hs
  simp only [foxHIntegrand_def]
  exact ((P.analyticOnNhd_foxHKernel s hs').comp analyticAt_snd).mul
    (analyticAt_cexp.comp (analyticAt_snd.mul analyticAt_fst).neg)

/-- Holomorphy of the uncorrected line integral throughout the convergence strip. -/
theorem analyticOnNhd_integral_foxHIntegrand (hc : P.LineAvoidsPoles c) :
    AnalyticOnNhd ℂ (fun w => ∫ t : ℝ, P.foxHIntegrand w (c + t * I))
      {w : ℂ | |w.im| < π / 2 * P.delta} := by
  refine analyticOnNhd_integral_of_dominated
    (isOpen_lt continuous_im.abs continuous_const)
    (fun w _ => (continuous_foxHIntegrand_line w hc).aestronglyMeasurable) ?_ ?_
  · intro w hw
    obtain ⟨θ, hθ, hθ'⟩ := exists_between (mem_ofPred_eq.mp hw)
    let M := -(c * w.re) + 1
    let U := {z : ℂ | -(c * z.re) < M} ∩ {z : ℂ | |z.im| < θ}
    have hU : U ∈ 𝓝 w :=
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt continuous_im.abs continuous_const)).mem_nhds ⟨lt_add_one _, hθ⟩
    have hi (b : ℝ) (hb : |b| = θ) :=
      integrable_foxHIntegrand_line (w := b * I) (by simpa [hb] using hθ') hc
    have hθ₀ := (abs_nonneg _).trans hθ.le
    refine ⟨U, hU, _, ((hi θ (abs_of_nonneg hθ₀)).norm.add
      (hi (-θ) ((abs_neg θ).trans (abs_of_nonneg hθ₀))).norm).const_mul (Real.exp M), ?_⟩
    refine Eventually.of_forall fun t z hz => ?_
    have h₁ : -(c * z.re) < M := hz.1
    have h₂ : |z.im| < θ := hz.2
    have hnorm (y : ℂ) : ‖P.foxHIntegrand y (c + t * I)‖ =
        ‖P.foxHKernel (c + t * I)‖ * Real.exp (-(c * y.re) + t * y.im) := by
      rw [foxHIntegrand_def, norm_mul, norm_exp, neg_re, mul_re]
      simp [sub_eq_neg_add]
    simp only [Pi.add_apply, hnorm, mul_I_re, mul_I_im, ofReal_im, ofReal_re, mul_zero,
      neg_zero, zero_add]
    rw [← mul_add, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases le_total 0 t with ht | ht
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (add_le_add h₁.le
        (mul_le_mul_of_nonneg_left (abs_lt.mp h₂).2.le ht))) (Real.exp_pos _).le
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (add_le_add h₁.le
        (mul_le_mul_of_nonpos_left (abs_lt.mp h₂).1.le ht)))
  · refine Eventually.of_forall fun t => ?_
    simp only [foxHIntegrand_def]
    fun_prop

/-- Each corrected contour integral is holomorphic in the open convergence strip. -/
theorem differentiableOn_foxHContour (hc : P.LineAvoidsPoles c) :
    DifferentiableOn ℂ (P.foxHContour c) {w | |w.im| < π / 2 * P.delta} := by
  have hsum (S : Set ℂ) (hS : S.Finite) :
      Differentiable ℂ fun w => ∑ᶠ s ∈ S, Contour.residue (P.foxHIntegrand w) s := by
    simp_rw [finsum_mem_eq_finite_toFinset_sum _ hS]
    exact Differentiable.fun_sum fun s _ => P.differentiable_residue_foxHIntegrand s
  have hL : (P.leftPoles ∩ {s | c < s.re}).Finite :=
    (P.finite_leftPoles_inter_le_re c).subset (by grind)
  have hR : (P.rightPoles ∩ {s | s.re < c}).Finite :=
    (P.finite_rightPoles_inter_re_le c).subset (by grind)
  rw [funext (P.foxHContour_def c)]
  exact (((analyticOnNhd_integral_foxHIntegrand hc).differentiableOn.const_mul _).add
    (hsum _ hL).differentiableOn).sub (hsum _ hR).differentiableOn

/-- **Holomorphy of the Fox H-function.** On the logarithmic strip `|Im w| < π Δ / 2` the
chosen contour gives a holomorphic function. Separation is needed only for independence
of the contour. -/
theorem differentiableOn_foxHLog (P : FoxHParams) :
    DifferentiableOn ℂ P.foxHLog {w | |w.im| < π / 2 * P.delta} := by
  rw [funext P.foxHLog_def]
  exact differentiableOn_foxHContour P.lineAvoidsPoles_foxHAbscissa

end TauCeti.FoxHParams
