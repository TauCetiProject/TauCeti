/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spijker's lemma

For a complex rational function `r = p / q` of degree at most `N`, Spijker's lemma bounds the arc
length of the image of the unit circle (or any circle or line) under `r` by `2 * π * N` times its
maximum modulus on that curve, with equality for `r(z) = z ^ N` on the unit circle. No pole-free
hypothesis on `q` is needed: cancelling `gcd p q` rules out genuine poles under a uniform bound,
while removable singularities affect the derivative only on a finite set of measure zero.

The proof combines the planar Cauchy projection identity (`TauCeti.integral_abs_re_exp_neg_mul`),
a `C¹` Banach indicatrix bound over connected components of `{f' ≠ 0}`, and a degree `2 * N`
polynomial equation bounding each real-projection fiber by `2 * N`.

## Main results

* `TauCeti.integral_abs_re_exp_neg_mul`: planar Cauchy projection identity.
* `TauCeti.integral_norm_deriv_rational_arc_le`, `TauCeti.integral_norm_deriv_rational_le`,
  `TauCeti.integral_norm_deriv_rational_circleMap_le`,
  `TauCeti.integral_norm_deriv_rational_eval_circleMap_le`: Spijker's lemma on arcs and circles.
* `TauCeti.integral_norm_deriv_rational_line_Icc_le`,
  `TauCeti.integrable_norm_deriv_rational_line`, `TauCeti.integral_norm_deriv_rational_line_le`:
  Spijker's lemma on segments and full lines.

## References

* M. N. Spijker, *On a conjecture by LeVeque and Trefethen related to the Kreiss matrix theorem*,
  BIT 31 (1991), 551–555.
* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra*, Princeton University Press, 2005.
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set
open scoped ENNReal

namespace TauCeti

/-! ### Planar Cauchy projection formula -/

private lemma integral_abs_cos : ∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos α| = 4 := by
  have hper : Function.Periodic (fun α : ℝ => |Real.cos α|) Real.pi := fun α => by
    simp [Real.cos_add_pi]
  have hbase : ∫ α in (-(Real.pi / 2))..(-(Real.pi / 2) + Real.pi), |Real.cos α| = 2 := by
    rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
      intervalIntegral.integral_congr (g := Real.cos) fun α hα => abs_of_nonneg <|
        Real.cos_nonneg_of_mem_Icc <| by rwa [uIcc_of_le (by linarith [Real.pi_pos])] at hα,
      integral_cos, Real.sin_neg, Real.sin_pi_div_two]; ring
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (Real.continuous_cos.abs.intervalIntegrable 0 Real.pi)
    (Real.continuous_cos.abs.intervalIntegrable Real.pi (2 * Real.pi)),
    show ∫ α in (0 : ℝ)..Real.pi, |Real.cos α| = 2 by
      simpa using (hper.intervalIntegral_add_eq 0 (-(Real.pi / 2))).trans hbase,
    show ∫ α in Real.pi..(2 * Real.pi), |Real.cos α| = 2 by
      simpa [two_mul] using (hper.intervalIntegral_add_eq Real.pi (-(Real.pi / 2))).trans hbase]

/-- Planar Cauchy projection formula: averaging `|(exp (-α * I) * w).re|` over `α ∈ [0, 2π]`
yields `4 * ‖w‖`. -/
theorem integral_abs_re_exp_neg_mul (w : ℂ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), |(Complex.exp (-(α : ℂ) * I) * w).re| = 4 * ‖w‖ := by
  have hpoint : ∀ α : ℝ,
      |(Complex.exp (-(α : ℂ) * I) * w).re| = ‖w‖ * |Real.cos (α - Complex.arg w)| := fun α => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [show Complex.exp (-(α : ℂ) * I) * ((‖w‖ : ℂ) * Complex.exp (↑(Complex.arg w) * I)) =
        (‖w‖ : ℂ) * Complex.exp (((Complex.arg w - α : ℝ) : ℂ) * I) by
      rw [← mul_assoc, mul_comm (Complex.exp _) (‖w‖ : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, abs_mul, abs_of_nonneg (norm_nonneg w),
      ← Real.cos_neg (α - Complex.arg w), neg_sub]
  have hper : Function.Periodic (fun α : ℝ => |Real.cos α|) (2 * Real.pi) := fun α => by
    simp [Real.cos_add_two_pi]
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_right (fun α => |Real.cos α|) (Complex.arg w),
    show ∫ x in (0 - Complex.arg w)..(2 * Real.pi - Complex.arg w), |Real.cos x| =
        ∫ x in (0 : ℝ)..(2 * Real.pi), |Real.cos x| by
      simpa [sub_eq_add_neg, add_comm] using hper.intervalIntegral_add_eq (-Complex.arg w) 0,
    integral_abs_cos]; ring

private lemma integrable_proj_prod {a b : ℝ} {g : ℝ → ℂ} (hg : ContinuousOn g (Icc a b)) :
    Integrable (Function.uncurry fun (α : ℝ) (t : ℝ) => |(Complex.exp (-(α : ℂ) * I) * g t).re|)
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (Ioc a b))) := by
  refine ((integrable_const (1 : ℝ)).mul_prod
      ((hg.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self)).mono'
    (Complex.continuous_re.abs.comp_aestronglyMeasurable <|
      (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_fst).neg).mul
        continuous_const)).aestronglyMeasurable.mul
      ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).comp_snd)
    (Filter.Eventually.of_forall fun ⟨α, t⟩ => by
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_abs, one_mul]
      exact (Complex.abs_re_le_norm _).trans <| by
        rw [norm_mul, show -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])

private lemma integral_norm_le_of_projection_le {a b C : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b))
    (hproj : ∀ α : ℝ, ∫ t in a..b, |(Complex.exp (-(α : ℂ) * I) * g t).re| ≤ C) :
    ∫ t in a..b, ‖g t‖ ≤ Real.pi / 2 * C := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hF := integrable_proj_prod hg
  have h4 : 4 * ∫ t in a..b, ‖g t‖ = ∫ α in Ioc (0 : ℝ) (2 * Real.pi),
      ∫ t in a..b, |(Complex.exp (-(α : ℂ) * I) * g t).re| := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
      setIntegral_congr_fun measurableSet_Ioc fun t _ =>
        (integral_abs_re_exp_neg_mul (g t)).symm.trans (intervalIntegral.integral_of_le hpi),
      ← MeasureTheory.integral_integral_swap hF]
    simp_rw [intervalIntegral.integral_of_le hab]
  have hle : ∫ α in Ioc (0 : ℝ) (2 * Real.pi),
      ∫ t in a..b, |(Complex.exp (-(α : ℂ) * I) * g t).re| ≤ 2 * Real.pi * C :=
    (setIntegral_mono_on ((hF.integral_prod_left).congr
        (Filter.Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hab).symm))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc fun α _ => hproj α).trans_eq <| by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hpi, smul_eq_mul]
  linarith

/-! ### Banach indicatrix bound for continuously differentiable functions -/

private lemma open_component_eq_Ioo {U : Set ℝ} {a b x : ℝ} (hU : IsOpen U)
    (hUsub : U ⊆ Ioo a b) (hx : x ∈ U) :
    connectedComponentIn U x =
        Ioo (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) ∧
      a ≤ sInf (connectedComponentIn U x) ∧
      sInf (connectedComponentIn U x) < sSup (connectedComponentIn U x) ∧
      sSup (connectedComponentIn U x) ≤ b := by
  set C := connectedComponentIn U x; have hCne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hCsub : C ⊆ Ioo a b := (connectedComponentIn_subset U x).trans hUsub
  have hCeq : C = Ioo (sInf C) (sSup C) := by
    ext y; refine ⟨fun hy => ?_, fun ⟨hlo, hhi⟩ => ?_⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU.connectedComponentIn y hy
      have hm : ∀ s, |s| < ε → y + s ∈ C := fun s hs => hball <| by
        simpa [Metric.mem_ball, Real.dist_eq] using hs
      exact ⟨lt_of_le_of_lt (csInf_le ⟨a, fun _ h => (hCsub h).left.le⟩ (hm (-(ε / 2))
        (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith))) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup ⟨b, fun _ h => (hCsub h).right.le⟩ (hm (ε / 2)
          (by rw [abs_of_pos (half_pos hε)]; linarith)))⟩
    · obtain ⟨y₁, hy₁, hy₁lt⟩ := exists_lt_of_csInf_lt hCne hlo
      obtain ⟨y₂, hy₂, hy₂gt⟩ := exists_lt_of_lt_csSup hCne hhi
      exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).out
        hy₁ hy₂ ⟨hy₁lt.le, hy₂gt.le⟩
  have hxC : x ∈ Ioo (sInf C) (sSup C) := hCeq ▸ mem_connectedComponentIn hx
  exact ⟨hCeq, le_csInf hCne fun _ hy => (hCsub hy).left.le, hxC.left.trans hxC.right,
    csSup_le hCne fun _ hy => (hCsub hy).right.le⟩

private lemma setLIntegral_abs_deriv_Ioo_eq {f f' : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc u v))
    (hne : ∀ x ∈ Ioo u v, f' x ≠ 0) :
    ∫⁻ x in Ioo u v, ENNReal.ofReal |f' x| = ENNReal.ofReal |f v - f u| := by
  have hftc : ∫ x in u..v, f' x = f v - f u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hf x (uIcc_of_le huv.le ▸ hx)) (hf'.intervalIntegrable_of_Icc huv.le)
  have hsign : (∀ x ∈ Ioo u v, 0 < f' x) ∨ (∀ x ∈ Ioo u v, f' x < 0) := by
    have hmid : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) ∉ f' '' Ioo u v := fun ⟨x, hx, hx0⟩ => hne x hx hx0
    have hord := isPreconnected_iff_ordConnected.mp
      (isPreconnected_Ioo.image f' (hf'.mono Ioo_subset_Icc_self))
    rcases lt_or_gt_of_ne (hne _ hmid) with hneg | hpos
    · exact Or.inr fun x hx => (lt_or_gt_of_ne (hne x hx)).resolve_right fun h =>
        h0 (hord.out ⟨_, hmid, rfl⟩ ⟨_, hx, rfl⟩ ⟨hneg.le, h.le⟩)
    · exact Or.inl fun x hx => (lt_or_gt_of_ne (hne x hx)).resolve_left fun h =>
        h0 (hord.out ⟨_, hx, rfl⟩ ⟨_, hmid, rfl⟩ ⟨h.le, hpos.le⟩)
  have hInt : ∫ x in Ioo u v, |f' x| = |f v - f u| := by
    have hnn : 0 ≤ ∫ x in Ioo u v, |f' x| :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => abs_nonneg _
    rcases hsign with hpos | hneg
    · have h1 : ∫ x in Ioo u v, |f' x| = f v - f u := by
        rw [setIntegral_congr_fun measurableSet_Ioo fun x hx => abs_of_pos (hpos x hx),
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le huv.le, hftc]
      rw [h1, abs_of_nonneg (h1 ▸ hnn)]
    · have h1 : ∫ x in Ioo u v, |f' x| = -(f v - f u) := by
        rw [setIntegral_congr_fun measurableSet_Ioo fun x hx => abs_of_neg (hneg x hx),
          integral_neg, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le huv.le, hftc]
      rw [h1, abs_of_nonpos (by linarith)]
  rw [← hInt, ofReal_integral_eq_lintegral_ofReal
    ((hf'.abs.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)]

private lemma exists_mem_Ioo_eq_of_mem_Ioo_min_max {f : ℝ → ℝ} {u v y : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Icc u v)) (hy : y ∈ Ioo (min (f u) (f v)) (max (f u) (f v))) :
    ∃ z ∈ Ioo u v, f z = y := by
  rcases le_total (f u) (f v) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hy
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc huv.le hcont ⟨hy.left.le, hy.right.le⟩
    exact ⟨z, ⟨lt_of_le_of_ne hz.left fun h => hy.left.ne (h ▸ hfz),
      lt_of_le_of_ne hz.right fun h => hy.right.ne' (h ▸ hfz)⟩, hfz⟩
  · rw [min_eq_right hle, max_eq_left hle] at hy
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' huv.le hcont ⟨hy.left.le, hy.right.le⟩
    exact ⟨z, ⟨lt_of_le_of_ne hz.left fun h => hy.right.ne' (h ▸ hfz),
      lt_of_le_of_ne hz.right fun h => hy.left.ne (h ▸ hfz)⟩, hfz⟩

private lemma tsum_indicator_components_le {f : ℝ → ℝ} {a b : ℝ} {K : ℕ} {U : Set ℝ}
    (hU : IsOpen U) (hUsub : U ⊆ Ioo a b) (hcont : ContinuousOn f (Icc a b))
    (hcard : ∀ y : ℝ, ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ Ioo a b →
      (∀ x ∈ s, f x = y) → s.card ≤ K)
    (𝒞 : Set (Set ℝ)) (h𝒞 : 𝒞 = (fun x => connectedComponentIn U x) '' U) (y : ℝ) :
    (∑' C : 𝒞, indicator (Ioo (min (f (sInf C.val)) (f (sSup C.val)))
        (max (f (sInf C.val)) (f (sSup C.val)))) (fun _ => (1 : ℝ≥0∞)) y) ≤ (K : ℝ≥0∞) := by
  classical
  rw [tsum_eq_iSup_sum]; refine iSup_le fun F => ?_
  let I : 𝒞 → Set ℝ := fun C =>
    Ioo (min (f (sInf C.val)) (f (sSup C.val))) (max (f (sInf C.val)) (f (sSup C.val)))
  let Fy : Finset 𝒞 := F.filter fun C => y ∈ I C
  rw [show ∑ C ∈ F, indicator (I C) (fun _ => (1 : ℝ≥0∞)) y = (Fy.card : ℝ≥0∞) by
    simp only [indicator_apply, Finset.sum_boole, Fy]]
  suffices hle : Fy.card ≤ K by exact_mod_cast hle
  have hex : ∀ C : 𝒞, C ∈ Fy → ∃ z ∈ C.val, f z = y := fun C hC => by
    obtain ⟨x, hxU, hxC⟩ : ∃ x ∈ U, connectedComponentIn U x = C.val := h𝒞 ▸ C.property
    obtain ⟨hCeq, hau, huv, hvb⟩ := open_component_eq_Ioo hU hUsub hxU; rw [hxC] at hCeq hau huv hvb
    obtain ⟨z, hz, hfz⟩ := exists_mem_Ioo_eq_of_mem_Ioo_min_max huv
      (hcont.mono (Icc_subset_Icc hau hvb)) (Finset.mem_filter.mp hC).right
    exact ⟨z, hCeq ▸ hz, hfz⟩
  choose g hgC hgf using hex
  let pts : Finset ℝ := Fy.attach.image fun C => g C.val C.property
  rw [← show pts.card = Fy.card by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hEq
    obtain ⟨x₁, _, hEq₁⟩ : ∃ x ∈ U, connectedComponentIn U x = C₁.val := h𝒞 ▸ C₁.property
    obtain ⟨x₂, _, hEq₂⟩ : ∃ x ∈ U, connectedComponentIn U x = C₂.val := h𝒞 ▸ C₂.property
    exact Subtype.ext (Subtype.ext (by
      rw [← hEq₁, ← hEq₂, connectedComponentIn_eq (hEq₁ ▸ hgC C₁ hC₁),
        ← connectedComponentIn_eq (hEq₂ ▸ (show g C₁ hC₁ = g C₂ hC₂ from hEq).symm ▸
          hgC C₂ hC₂)]))]
  exact hcard y pts (fun _ hz => by
      obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x, _, hEq⟩ : ∃ x ∈ U, connectedComponentIn U x = C.val := h𝒞 ▸ C.property
      exact hUsub (connectedComponentIn_subset U x (hEq ▸ hgC C hC)))
    fun _ hz => let ⟨⟨C, hC⟩, _, h⟩ := Finset.mem_image.mp hz; h ▸ hgf C hC

private lemma lintegral_support_and_component {f f' : ℝ → ℝ} {a b m M : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b))
    (hbounds : ∀ x ∈ Icc a b, f x ∈ Icc m M) (hUopen : IsOpen {x ∈ Ioo a b | f' x ≠ 0}) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal |f' x| =
        ∫⁻ x in {x ∈ Ioo a b | f' x ≠ 0}, ENNReal.ofReal |f' x| ∧
      ∀ {C : Set ℝ} {x : ℝ}, x ∈ {x ∈ Ioo a b | f' x ≠ 0} →
        connectedComponentIn {x ∈ Ioo a b | f' x ≠ 0} x = C →
        ∫⁻ z in C, ENNReal.ofReal |f' z| =
          ∫⁻ y in Icc m M, indicator (Ioo (min (f (sInf C)) (f (sSup C)))
            (max (f (sInf C)) (f (sSup C)))) (fun _ => (1 : ℝ≥0∞)) y := by
  refine ⟨?_, fun {C x} hxU hEq => ?_⟩
  · rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator hUopen.measurableSet]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ Ioo a b ∧ f' x ≠ 0
    · rw [indicator_of_mem h.left, indicator_of_mem (show x ∈ {x ∈ Ioo a b | f' x ≠ 0} from h)]
    · rw [indicator_of_notMem (show x ∉ {x ∈ Ioo a b | f' x ≠ 0} from h)]
      by_cases hx : x ∈ Ioo a b
      · rw [indicator_of_mem hx, not_not.mp fun h0 => h ⟨hx, h0⟩, abs_zero, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem hx]
  · set U : Set ℝ := {x ∈ Ioo a b | f' x ≠ 0}
    obtain ⟨hCeq, hau, huv, hvb⟩ := open_component_eq_Ioo hUopen (fun _ h => h.left) hxU
    rw [hEq] at hCeq hau huv hvb; have hsub := Icc_subset_Icc hau hvb
    have hy₁ := hbounds _ (hsub ⟨le_rfl, huv.le⟩); have hy₂ := hbounds _ (hsub ⟨huv.le, le_rfl⟩)
    have hsubI : Ioo (min (f (sInf C)) (f (sSup C))) (max (f (sInf C)) (f (sSup C))) ⊆ Icc m M :=
      fun _ hy => ⟨(le_min hy₁.left hy₂.left).trans hy.left.le,
        hy.right.le.trans (max_le hy₁.right hy₂.right)⟩
    conv_lhs => rw [hCeq]
    rw [setLIntegral_abs_deriv_Ioo_eq huv (fun z hz => hf z (hsub hz)) (hf'.mono hsub)
      (fun z hz => (connectedComponentIn_subset U x (hEq.symm ▸ hCeq.symm ▸ hz)).right),
      lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsubI, Real.volume_Ioo]
    congr 1; rcases le_total (f (sInf C)) (f (sSup C)) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

private lemma integral_abs_deriv_le_of_card_preimage_le {f f' : ℝ → ℝ} {a b m M : ℝ} {K : ℕ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Icc a b)) (hbounds : ∀ x ∈ Icc a b, f x ∈ Icc m M)
    (hcard : ∀ y : ℝ, ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ Ioo a b →
      (∀ x ∈ s, f x = y) → s.card ≤ K) : ∫ x in a..b, |f' x| ≤ K * (M - m) := by
  have hmM : 0 ≤ M - m := by have := hbounds a ⟨le_rfl, hab⟩; linarith [this.left, this.right]
  let U : Set ℝ := {x ∈ Ioo a b | f' x ≠ 0}
  have hUo : IsOpen U := (hf'.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_ne
  obtain ⟨hsupp, hcomp_aux⟩ := lintegral_support_and_component hf hf' hbounds hUo
  let 𝒞 : Set (Set ℝ) := (fun x => connectedComponentIn U x) '' U
  have h𝒞disj : 𝒞.PairwiseDisjoint id := by
    rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩ hne; rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂; dsimp only [id] at hz₁ hz₂
    exact hne (by dsimp only; rw [connectedComponentIn_eq hz₁, ← connectedComponentIn_eq hz₂])
  have : Countable 𝒞 := (h𝒞disj.countable_of_isOpen
    (by rintro _ ⟨x, _, rfl⟩; exact hUo.connectedComponentIn)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, mem_connectedComponentIn hx⟩)).to_subtype
  have hUeq : U = ⋃ C : 𝒞, C.val := by
    ext x; simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun hx => ⟨connectedComponentIn U x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩,
      fun ⟨_, ⟨y, _, rfl⟩, hx⟩ => connectedComponentIn_subset U y hx⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal ((hf'.abs.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _),
    hsupp, ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  change ∫⁻ x in U, ENNReal.ofReal |f' x| ≤ _
  rw [hUeq, lintegral_iUnion (s := fun C : 𝒞 => C.val)
    (fun C => let ⟨_, _, hEq⟩ := C.property; (by exact hEq : connectedComponentIn U _ = C.val) ▸
      hUo.connectedComponentIn.measurableSet)
    (fun C₁ C₂ hne => h𝒞disj C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne))]
  simp_rw [fun C : 𝒞 => let ⟨_, hxU, hEq⟩ := C.property; hcomp_aux hxU hEq]
  rw [← lintegral_tsum fun C => (measurable_const.indicator measurableSet_Ioo).aemeasurable]
  exact (setLIntegral_mono' measurableSet_Icc fun y _ =>
    tsum_indicator_components_le hUo (fun _ h => h.left)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) hcard 𝒞 rfl y).trans_eq <| by
    rw [setLIntegral_const, Real.volume_Icc]

private lemma integral_norm_deriv_le_of_card_preimage_re_le {γ γ' : ℝ → ℂ} {a b M : ℝ} {K : ℕ}
    (hab : a ≤ b) (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b)) (hM : ∀ t ∈ Icc a b, ‖γ t‖ ≤ M)
    (hcard : ∀ α : ℝ, (∀ c : ℝ, ∃ t ∈ Icc a b, (Complex.exp (-(α : ℂ) * I) * γ t).re ≠ c) →
      ∀ y : ℝ, ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ Ioo a b →
        (∀ t ∈ s, (Complex.exp (-(α : ℂ) * I) * γ t).re = y) → s.card ≤ K) :
    ∫ t in a..b, ‖deriv γ t‖ ≤ Real.pi * K * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hproj : ∀ α : ℝ,
      ∫ t in a..b, |(Complex.exp (-(α : ℂ) * I) * γ' t).re| ≤ 2 * K * M := fun α => by
    let f : ℝ → ℝ := fun s => (Complex.exp (-(α : ℂ) * I) * γ s).re
    let f' : ℝ → ℝ := fun t => (Complex.exp (-(α : ℂ) * I) * γ' t).re
    have hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t := fun t htm =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hderiv t htm).const_mul _)
    by_cases hconst : ∃ c : ℝ, ∀ t ∈ Icc a b, f t = c
    · obtain ⟨c, hc⟩ := hconst
      rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) fun x hxo => by
          have hev : f =ᶠ[nhds x] fun _ => c := Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds hxo) fun s hs => hc s (Ioo_subset_Icc_self hs)
          change |f' x| = 0
          rw [← (hf x (Ioo_subset_Icc_self hxo)).deriv, hev.deriv_eq, deriv_const, abs_zero],
        integral_zero]; positivity
    · push Not at hconst
      linarith [integral_abs_deriv_le_of_card_preimage_le hab hf
        (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hγ'_cont))
        (fun t htm => abs_le.mp <| (Complex.abs_re_le_norm _).trans <| by
          rw [norm_mul, show -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]; exact hM t htm) (hcard α hconst)]
  rw [intervalIntegral.integral_congr fun t htm => by rw [(hderiv t (uIcc_of_le hab ▸ htm)).deriv]]
  linarith [integral_norm_le_of_projection_le hab hγ'_cont hproj]

/-! ### Polynomial algebra, fiber bounds, and removable singularities -/

private def conjReflect (N : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (N + 1), C (starRingEnd ℂ (P.coeff k)) * X ^ (N - k)

private lemma natDegree_conjReflect_le (N : ℕ) (P : Polynomial ℂ) :
    (conjReflect N P).natDegree ≤ N := (Polynomial.natDegree_sum_le _ _).trans <| by
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le N, fun k _ => (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le (N - k)).trans (Nat.sub_le N k))⟩

private lemma eval_conjReflect_exp (N : ℕ) {P : Polynomial ℂ} (hP : P.natDegree ≤ N) (θ : ℝ) :
    (conjReflect N P).eval (Complex.exp (θ * I)) =
      Complex.exp (θ * I) ^ N * starRingEnd ℂ (P.eval (Complex.exp (θ * I))) := by
  set z : ℂ := Complex.exp (θ * I)
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [show starRingEnd ℂ z = Complex.exp (-(θ * I)) by simp [z, ← Complex.exp_conj],
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  change (Polynomial.evalRingHom z) (conjReflect N P) = z ^ N * starRingEnd ℂ (P.eval z)
  rw [conjReflect, map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, map_mul, map_pow]
  rw [← show z ^ N * (starRingEnd ℂ z) ^ k = z ^ (N - k) by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [pow_add, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]]; ring

private lemma natDegree_comp_affine_le {P : Polynomial ℂ} {N : ℕ} (hP : P.natDegree ≤ N)
    (a b : ℂ) : (P.comp (C a + C b * X)).natDegree ≤ N :=
  (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ <|
    ((Polynomial.natDegree_add_le _ _).trans <| max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) :
      (C a + C b * X).natDegree ≤ 1))).trans (by simpa using hP)

private lemma levelPoly_props {p q pS qS : Polynomial ℂ} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (hpS : pS.natDegree ≤ N) (hqS : qS.natDegree ≤ N) (w : ℂ) (y : ℝ) :
    let Q : Polynomial ℂ :=
      C w * p * qS + C (starRingEnd ℂ w) * pS * q - C ((2 * y : ℝ) : ℂ) * q * qS
    Q.natDegree ≤ 2 * N ∧ ∀ (z φ : ℂ), q.eval z ≠ 0 →
      pS.eval z = φ * starRingEnd ℂ (p.eval z) → qS.eval z = φ * starRingEnd ℂ (q.eval z) →
      Q.eval z = φ * ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) *
        ((2 * ((w * (p.eval z / q.eval z)).re - y) : ℝ) : ℂ) := by
  intro Q; refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by linarith [natDegree_C_mul_le w p]))
      (natDegree_mul_le.trans (by linarith [natDegree_C_mul_le (starRingEnd ℂ w) pS]))))
    (natDegree_mul_le.trans (by linarith [natDegree_C_mul_le ((2 * y : ℝ) : ℂ) q]))), ?_⟩
  intro z φ hqz hpSe hqSe
  have hre : (2 : ℂ) * ((w * (p.eval z / q.eval z)).re : ℂ) =
      w * (p.eval z / q.eval z) + starRingEnd ℂ (w * (p.eval z / q.eval z)) := by
    simpa using (Complex.add_conj (w * (p.eval z / q.eval z))).symm
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    hpSe, hqSe]; push_cast
  rw [mul_sub, hre, ← Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', map_mul,
    map_div₀]; field_simp [hqz, star_ne_zero.mpr hqz]

private lemma card_preimage_re_rational_le {p q pS qS : Polynomial ℂ} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (hpS : pS.natDegree ≤ N) (hqS : qS.natDegree ≤ N)
    {γ φ : ℝ → ℂ} {a b : ℝ} (hinj : InjOn γ (Ioo a b)) (hφ : ∀ t ∈ Icc a b, φ t ≠ 0)
    (hpS_eq : ∀ t ∈ Icc a b, pS.eval (γ t) = φ t * starRingEnd ℂ (p.eval (γ t)))
    (hqS_eq : ∀ t ∈ Icc a b, qS.eval (γ t) = φ t * starRingEnd ℂ (q.eval (γ t)))
    (hq0 : ∀ t ∈ Icc a b, q.eval (γ t) ≠ 0) (α : ℝ)
    (hnc : ∀ c : ℝ, ∃ t ∈ Icc a b,
      (Complex.exp (-(α : ℂ) * I) * (p.eval (γ t) / q.eval (γ t))).re ≠ c)
    (y : ℝ) (s : Finset ℝ) (hs : (↑s : Set ℝ) ⊆ Ioo a b)
    (hfy : ∀ t ∈ s, (Complex.exp (-(α : ℂ) * I) * (p.eval (γ t) / q.eval (γ t))).re = y) :
    s.card ≤ 2 * N := by
  classical
  let w : ℂ := Complex.exp (-(α : ℂ) * I)
  let Q : Polynomial ℂ :=
    C w * p * qS + C (starRingEnd ℂ w) * pS * q - C ((2 * y : ℝ) : ℂ) * q * qS
  obtain ⟨hQdeg, hQeval⟩ := levelPoly_props hp hq hpS hqS w y
  have hQne : Q ≠ 0 := fun h0 => by
    obtain ⟨t, ht, hne⟩ := hnc y
    have hev : Q.eval (γ t) = _ := hQeval (γ t) (φ t) (hq0 t ht) (hpS_eq t ht) (hqS_eq t ht)
    rw [h0, Polynomial.eval_zero] at hev
    have h3 : 2 * ((w * (p.eval (γ t) / q.eval (γ t))).re - y) = 0 := by
      exact_mod_cast (mul_eq_zero.mp hev.symm).resolve_left <| mul_ne_zero (hφ t ht) <| by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (hq0 t ht))
    exact hne (by linarith)
  refine (Finset.card_le_card_of_injOn γ (fun t ht => ?_) (hinj.mono hs)).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQdeg))
  have htIcc := Ioo_subset_Icc_self (hs ht)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def,
    hQeval (γ t) (φ t) (hq0 t htIcc) (hpS_eq t htIcc) (hqS_eq t htIcc), hfy t ht]; simp

private lemma exp_injOn_Ioo {θ₁ θ₂ : ℝ} (hspan : θ₂ - θ₁ ≤ 2 * Real.pi) :
    InjOn (fun θ : ℝ => Complex.exp (θ * I)) (Ioo θ₁ θ₂) := by
  intro s hs t ht heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hreal : s = t + k * (2 * Real.pi) := by
    have h := congrArg (fun z : ℂ => (z / I).re) hk
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re] at h
    rwa [show ((t : ℂ) * I + (k : ℂ) * (2 * (Real.pi : ℂ) * I)) / I =
        ((t + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) by push_cast; field_simp [Complex.I_ne_zero],
      Complex.ofReal_re] at h
  have hk0 : k = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hs.left, ht.right, Real.pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hs.right, ht.left, Real.pi_pos]
  rw [hreal, hk0]; ring

private lemma finite_eval_exp_eq_zero {P : Polynomial ℂ} (hP : P ≠ 0) (u v : ℝ) :
    {t ∈ Icc u v | P.eval (Complex.exp (t * I)) = 0}.Finite := by
  let S : Finset ℤ := Finset.Icc (⌊u / Real.pi⌋ - 1) ⌈v / Real.pi⌉
  have hsub : {t ∈ Icc u v | P.eval (Complex.exp (t * I)) = 0} ⊆
      ⋃ n ∈ S, {t ∈ Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 2) * Real.pi) |
        P.eval (Complex.exp (t * I)) = 0} := fun t ⟨ht, h0⟩ => by
    let n : ℤ := ⌊t / Real.pi⌋ - 1
    refine mem_biUnion (x := n) (Finset.mem_Icc.mpr ⟨by
      linarith [Int.floor_mono (div_le_div_of_nonneg_right ht.left Real.pi_pos.le)], by
      have : ⌊t / Real.pi⌋ ≤ ⌈v / Real.pi⌉ := by
        exact_mod_cast (Int.floor_le (t / Real.pi)).trans
          ((div_le_div_of_nonneg_right ht.right Real.pi_pos.le).trans (Int.le_ceil (v / Real.pi)))
      omega⟩) ⟨⟨by have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (t / Real.pi))
                   push_cast [n]; linarith [Real.pi_pos],
        by have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (t / Real.pi))
           push_cast [n]; linarith [Real.pi_pos]⟩, h0⟩
  refine (S.finite_toSet.biUnion fun n _ => ?_).subset hsub
  refine Set.Finite.of_finite_image (P.roots.toFinset.finite_toSet.subset ?_)
    ((exp_injOn_Ioo (by ring_nf; linarith)).mono fun _ h => h.left)
  rintro _ ⟨t, ⟨_, h0⟩, rfl⟩; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h0)

private lemma exists_coprime_factorization {p q : Polynomial ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ g p₁ q₁ : Polynomial ℂ, g ≠ 0 ∧ p = g * p₁ ∧ q = g * q₁ ∧
      p₁.natDegree ≤ p.natDegree ∧ q₁.natDegree ≤ q.natDegree ∧
      (∀ z : ℂ, p₁.eval z = 0 → q₁.eval z ≠ 0) := by
  let g := EuclideanDomain.gcd p q
  have hg0 : g ≠ 0 := fun h => hq ((EuclideanDomain.gcd_eq_zero_iff.mp h).right)
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  refine ⟨g, p₁, q₁, hg0, hp₁, hq₁,
    by rw [hp₁, Polynomial.natDegree_mul hg0 fun h => hp (by rw [hp₁, h, mul_zero])]
       exact Nat.le_add_left _ _,
    by rw [hq₁, Polynomial.natDegree_mul hg0 fun h => hq (by rw [hq₁, h, mul_zero])]
       exact Nat.le_add_left _ _, fun z hpz hqz => ?_⟩
  have heval := congrArg (Polynomial.eval z) <| mul_left_cancel₀ hg0 <| show g * 1 =
      g * (p₁ * EuclideanDomain.gcdA p q + q₁ * EuclideanDomain.gcdB p q) by
    rw [mul_one, mul_add, ← mul_assoc, ← hp₁, ← mul_assoc, ← hq₁, ← EuclideanDomain.gcd_eq_gcd_ab]
  simp [hpz, hqz] at heval

private lemma exists_near_notMem {S : Set ℝ} (hS : S.Finite) {u v t₀ δ : ℝ} (huv : u < v)
    (ht₀ : t₀ ∈ Icc u v) (hδ : 0 < δ) : ∃ t ∈ Icc u v, |t - t₀| < δ ∧ t ∉ S := by
  by_cases hlt : t₀ < v
  · obtain ⟨t, ht, htS⟩ :=
      ((Set.Ioo_infinite (lt_min hlt (show t₀ < t₀ + δ by linarith))).sdiff hS).nonempty
    exact ⟨t, ⟨ht₀.left.trans ht.left.le, ht.right.le.trans (min_le_left _ _)⟩,
      by rw [abs_of_pos (sub_pos.mpr ht.left)]; linarith [ht.right.trans_le (min_le_right _ _)],
      htS⟩
  · have htv : t₀ = v := le_antisymm ht₀.right (not_lt.mp hlt)
    obtain ⟨t, ht, htS⟩ :=
      ((Set.Ioo_infinite (max_lt (htv ▸ huv) (show t₀ - δ < t₀ by linarith))).sdiff hS).nonempty
    exact ⟨t, ⟨(le_max_left _ _).trans ht.left.le, ht.right.le.trans ht₀.right⟩,
      by rw [abs_of_neg (sub_neg.mpr ht.right), neg_sub]
         linarith [lt_of_le_of_lt (le_max_right _ _) ht.left], htS⟩

private lemma coprime_den_ne_zero_and_bound {g p₁ q₁ : Polynomial ℂ} {γ : ℝ → ℂ} {u v M : ℝ}
    (huv : u < v) (hγ : Continuous γ) (hcop : ∀ z : ℂ, p₁.eval z = 0 → q₁.eval z ≠ 0)
    (hS : {t ∈ Icc u v | (g * q₁).eval (γ t) = 0}.Finite)
    (hM : ∀ t ∈ Icc u v, ‖(g * p₁).eval (γ t) / (g * q₁).eval (γ t)‖ ≤ M) :
    (∀ t₀ ∈ Icc u v, q₁.eval (γ t₀) ≠ 0) ∧
      (∀ t₀ ∈ Icc u v, ‖p₁.eval (γ t₀) / q₁.eval (γ t₀)‖ ≤ M) := by
  have hneBot : ∀ t₀ ∈ Icc u v,
      (nhdsWithin t₀ (Icc u v \ {t ∈ Icc u v | (g * q₁).eval (γ t) = 0})).NeBot := fun t₀ ht₀ => by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro δ hδ
    obtain ⟨t, htIcc, htδ, htS⟩ := exists_near_notMem hS huv ht₀ hδ
    exact ⟨t, ⟨htIcc, htS⟩, by rwa [Real.dist_eq, abs_sub_comm]⟩
  have hrat : ∀ t ∈ Icc u v \ {t ∈ Icc u v | (g * q₁).eval (γ t) = 0},
      ‖p₁.eval (γ t) / q₁.eval (γ t)‖ ≤ M ∧ q₁.eval (γ t) ≠ 0 := fun t ⟨htIcc, htS⟩ => by
    have hne : (g * q₁).eval (γ t) ≠ 0 := fun h => htS ⟨htIcc, h⟩
    have hle := hM t htIcc
    rw [Polynomial.eval_mul, Polynomial.eval_mul,
      mul_div_mul_left _ _ fun h => hne (by simp [h])] at hle
    exact ⟨hle, fun h => hne (by simp [h])⟩
  have hq₁_ne : ∀ t₀ ∈ Icc u v, q₁.eval (γ t₀) ≠ 0 := fun t₀ ht₀ h0 => by
    have := hneBot t₀ ht₀
    have hle : ‖p₁.eval (γ t₀)‖ ≤ M * ‖q₁.eval (γ t₀)‖ := le_of_tendsto_of_tendsto
      ((p₁.continuous.comp hγ).norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((q₁.continuous.comp hγ).norm.const_mul M).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        obtain ⟨hM', hqt⟩ := hrat t ht; dsimp only [Function.comp_apply]
        have := mul_le_mul_of_nonneg_right hM' (norm_nonneg (q₁.eval (γ t)))
        rwa [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hqt)] at this)
    rw [h0, norm_zero, mul_zero] at hle; exact hcop (γ t₀) (norm_le_zero_iff.mp hle) h0
  refine ⟨hq₁_ne, fun t₀ ht₀ => by
    have := hneBot t₀ ht₀
    exact le_of_tendsto (((p₁.continuous.comp hγ).continuousAt.div
      (q₁.continuous.comp hγ).continuousAt (hq₁_ne t₀ ht₀)).norm.tendsto.mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t ht => (hrat t ht).left)⟩

private lemma removable_singularity_reduction {p q : Polynomial ℂ} {γ : ℝ → ℂ} {u v M : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (huv : u < v) (hγ : Continuous γ)
    (hfin : ∀ P : Polynomial ℂ, P ≠ 0 → {t ∈ Icc u v | P.eval (γ t) = 0}.Finite)
    (hM : ∀ t ∈ Icc u v, ‖p.eval (γ t) / q.eval (γ t)‖ ≤ M) :
    ∃ g p₁ q₁ : Polynomial ℂ, g ≠ 0 ∧ p = g * p₁ ∧ q = g * q₁ ∧
      p₁.natDegree ≤ p.natDegree ∧ q₁.natDegree ≤ q.natDegree ∧
      (∀ t ∈ Icc u v, q₁.eval (γ t) ≠ 0) ∧
      (∀ t ∈ Icc u v, ‖p₁.eval (γ t) / q₁.eval (γ t)‖ ≤ M) ∧
      (∀ᵐ t ∂volume.restrict (Ioc u v),
        deriv (fun s => p.eval (γ s) / q.eval (γ s)) t =
          deriv (fun s => p₁.eval (γ s) / q₁.eval (γ s)) t) := by
  obtain ⟨g, p₁, q₁, hg0, hp₁, hq₁, hdp, hdq, hcop⟩ := exists_coprime_factorization hp hq
  obtain ⟨hq₁_ne, hM₁⟩ := coprime_den_ne_zero_and_bound huv hγ hcop
    (hfin (g * q₁) (mul_ne_zero hg0 fun h => hq (by rw [hq₁, h, mul_zero])))
    (by simpa [← hp₁, ← hq₁] using hM)
  refine ⟨g, p₁, q₁, hg0, hp₁, hq₁, hdp, hdq, hq₁_ne, hM₁, ?_⟩
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr ((hfin g hg0).measure_zero volume)),
    ae_restrict_mem measurableSet_Ioc] with t ht htmem
  exact Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [(g.continuous.comp hγ).continuousAt.eventually_ne
      fun h0 => ht ⟨Ioc_subset_Icc_self htmem, h0⟩] with s hs
    dsimp only [Function.comp_apply] at hs
    rw [hp₁, hq₁, Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_left _ _ hs]

private lemma spijker_of_curve_ne_zero {p q : Polynomial ℂ} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {γ γd φ : ℝ → ℂ} {u v M : ℝ} (huv : u ≤ v)
    (hγd : ∀ t, HasDerivAt γ (γd t) t) (hγd_cont : Continuous γd) (hinj : InjOn γ (Ioo u v))
    (hφ : ∀ t ∈ Icc u v, φ t ≠ 0) (conjOp : Polynomial ℂ → Polynomial ℂ)
    (hconj_deg : ∀ P, P.natDegree ≤ N → (conjOp P).natDegree ≤ N)
    (hconj_eval : ∀ P, P.natDegree ≤ N → ∀ t ∈ Icc u v,
      (conjOp P).eval (γ t) = φ t * starRingEnd ℂ (P.eval (γ t)))
    (hq0 : ∀ t ∈ Icc u v, q.eval (γ t) ≠ 0)
    (hM : ∀ t ∈ Icc u v, ‖p.eval (γ t) / q.eval (γ t)‖ ≤ M) :
    IntegrableOn (fun t : ℝ => ‖deriv (fun s => p.eval (γ s) / q.eval (γ s)) t‖) (Ioc u v) volume ∧
      ∫ t in u..v, ‖deriv (fun s => p.eval (γ s) / q.eval (γ s)) t‖ ≤ 2 * Real.pi * N * M := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγd t).continuousAt
  let d : ℝ → ℂ := fun t => (γd t * p.derivative.eval (γ t) * q.eval (γ t) -
    p.eval (γ t) * (γd t * q.derivative.eval (γ t))) / q.eval (γ t) ^ 2
  have hderiv : ∀ t ∈ Icc u v, HasDerivAt (fun s => p.eval (γ s) / q.eval (γ s)) (d t) t :=
    fun t h => ((p.hasDerivAt _).scomp t (hγd t)).div ((q.hasDerivAt _).scomp t (hγd t)) (hq0 t h)
  have hd_cont : ContinuousOn d (Icc u v) := ContinuousOn.div
    ((((hγd_cont.mul (p.derivative.continuous.comp hγc)).mul (q.continuous.comp hγc)).sub
      ((p.continuous.comp hγc).mul (hγd_cont.mul (q.derivative.continuous.comp hγc)))).continuousOn)
    ((q.continuous.comp hγc).pow 2).continuousOn fun t h => pow_ne_zero 2 (hq0 t h)
  refine ⟨((hd_cont.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun
    (fun t h => by rw [(hderiv t (Ioc_subset_Icc_self h)).deriv]) measurableSet_Ioc, ?_⟩
  have h := integral_norm_deriv_le_of_card_preimage_re_le huv hderiv hd_cont hM fun α hnc =>
    card_preimage_re_rational_le hp hq (hconj_deg p hp) (hconj_deg q hq) hinj hφ
      (hconj_eval p hp) (hconj_eval q hq) hq0 α hnc
  push_cast at h; linarith

private lemma spijker_of_curve {p q : Polynomial ℂ} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {γ γd φ : ℝ → ℂ} {u v M : ℝ} (huv : u ≤ v)
    (hγd : ∀ t, HasDerivAt γ (γd t) t) (hγd_cont : Continuous γd) (hinj : InjOn γ (Ioo u v))
    (hfin : ∀ P : Polynomial ℂ, P ≠ 0 → {t ∈ Icc u v | P.eval (γ t) = 0}.Finite)
    (hφ : ∀ t ∈ Icc u v, φ t ≠ 0) (conjOp : Polynomial ℂ → Polynomial ℂ)
    (hconj_deg : ∀ P, P.natDegree ≤ N → (conjOp P).natDegree ≤ N)
    (hconj_eval : ∀ P, P.natDegree ≤ N → ∀ t ∈ Icc u v,
      (conjOp P).eval (γ t) = φ t * starRingEnd ℂ (P.eval (γ t)))
    (hM : ∀ t ∈ Icc u v, ‖p.eval (γ t) / q.eval (γ t)‖ ≤ M) :
    IntegrableOn (fun t : ℝ => ‖deriv (fun s => p.eval (γ s) / q.eval (γ s)) t‖) (Ioc u v) volume ∧
      ∫ t in u..v, ‖deriv (fun s => p.eval (γ s) / q.eval (γ s)) t‖ ≤ 2 * Real.pi * N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u ⟨le_rfl, huv⟩)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact ⟨by simp, by rw [intervalIntegral.integral_same]; positivity⟩
  by_cases hpq : p = 0 ∨ q = 0
  · rcases hpq with rfl | rfl <;> exact ⟨by simp, by
      simp only [Polynomial.eval_zero, zero_div, div_zero, deriv_const', norm_zero,
        intervalIntegral.integral_zero]; positivity⟩
  push Not at hpq
  obtain ⟨_, p₁, q₁, _, _, _, hdp, hdq, hq₁_ne, hM₁, hae⟩ := removable_singularity_reduction
    hpq.left hpq.right hlt (continuous_iff_continuousAt.mpr fun t => (hγd t).continuousAt) hfin hM
  obtain ⟨hint₁, hle₁⟩ := spijker_of_curve_ne_zero (hdp.trans hp) (hdq.trans hq) hlt.le
    hγd hγd_cont hinj hφ conjOp hconj_deg hconj_eval hq₁_ne hM₁
  refine ⟨hint₁.congr_fun_ae (hae.mono fun _ h => congrArg norm h.symm), ?_⟩
  rwa [intervalIntegral.integral_of_le hlt.le, setIntegral_congr_ae measurableSet_Ioc (by
    filter_upwards [ae_imp_of_ae_restrict hae] with t h hmem using congrArg norm (h hmem)),
    ← intervalIntegral.integral_of_le hlt.le]

/-! ### Spijker's lemma on circles -/

/-- Spijker's lemma on an arc of the unit circle: a rational function `p / q` with degree at most
`N` bounded by `M` on `[θ₁, θ₂]` (`θ₂ - θ₁ ≤ 2π`) maps it to a curve of length `≤ 2π N M`. -/
theorem integral_norm_deriv_rational_arc_le (p q : Polynomial ℂ) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {θ₁ θ₂ M : ℝ}
    (hθ : θ₁ ≤ θ₂) (hspan : θ₂ - θ₁ ≤ 2 * Real.pi)
    (hM : ∀ θ ∈ Icc θ₁ θ₂, ‖p.eval (Complex.exp (θ * I)) / q.eval (Complex.exp (θ * I))‖ ≤ M) :
    ∫ θ in θ₁..θ₂, ‖deriv (fun s : ℝ => p.eval (Complex.exp (s * I)) /
        q.eval (Complex.exp (s * I))) θ‖ ≤ 2 * Real.pi * N * M :=
  (spijker_of_curve hp hq hθ
    (fun θ => (by simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I :
      HasDerivAt (fun s : ℝ => (s : ℂ) * I) I θ).cexp)
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      continuous_const)
    (exp_injOn_Ioo hspan) (fun P hP => finite_eval_exp_eq_zero hP θ₁ θ₂)
    (fun _ _ => pow_ne_zero N (Complex.exp_ne_zero _)) (conjReflect N)
    (fun _ _ => natDegree_conjReflect_le _ _) (fun _ h θ _ => eval_conjReflect_exp N h θ) hM).right

/-- Spijker's lemma: the image of the unit circle under a rational function `p / q` of degree at
most `N` bounded by `M` on the circle has arc length at most `2π N M`. -/
theorem integral_norm_deriv_rational_le (p q : Polynomial ℂ) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (Complex.exp (θ * I)) / q.eval (Complex.exp (θ * I))‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun s : ℝ => p.eval (Complex.exp (s * I)) /
        q.eval (Complex.exp (s * I))) θ‖ ≤ 2 * Real.pi * N * M :=
  integral_norm_deriv_rational_arc_le p q hp hq (by positivity) (by linarith) fun θ _ => hM θ

/-- Spijker's lemma on an arbitrary circle `circleMap c R`: a rational function `p / q` of degree
at most `N` bounded by `M` on the circle maps it to a curve of length at most `2π N M`. -/
theorem integral_norm_deriv_rational_circleMap_le (p q : Polynomial ℂ) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (c : ℂ) (R : ℝ) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (circleMap c R θ) / q.eval (circleMap c R θ)‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun s : ℝ => p.eval (circleMap c R s) /
        q.eval (circleMap c R s)) θ‖ ≤ 2 * Real.pi * N * M := by
  let A : Polynomial ℂ := C c + C (R : ℂ) * X
  have heval : ∀ (P : Polynomial ℂ) (s : ℝ), (P.comp A).eval (Complex.exp (s * I)) =
      P.eval (circleMap c R s) := fun _ _ => by simp [A, Polynomial.eval_comp, circleMap]
  simpa only [heval] using integral_norm_deriv_rational_le (p.comp A) (q.comp A)
    (natDegree_comp_affine_le hp c R) (natDegree_comp_affine_le hq c R)
    (fun θ => by simpa only [heval] using hM θ)

private lemma finite_eval_circleMap_eq_zero {P : Polynomial ℂ} (hP : P ≠ 0) (c : ℂ) {R : ℝ}
    (hR : R ≠ 0) : {t ∈ Icc (0 : ℝ) (2 * Real.pi) | P.eval (circleMap c R t) = 0}.Finite := by
  let A : Polynomial ℂ := C c + C (R : ℂ) * X
  have hPA : P.comp A ≠ 0 := fun h0 => hP <| by
    rw [← Polynomial.comp_X (p := P), ← show A.comp (C (-(c / (R : ℂ))) + C ((R : ℂ)⁻¹) * X) = X
      by apply Polynomial.funext; intro z; simp [A]; field_simp [ofReal_ne_zero.mpr hR]; ring,
      ← Polynomial.comp_assoc, h0, Polynomial.zero_comp]
  exact (show {t ∈ Icc (0 : ℝ) (2 * Real.pi) | P.eval (circleMap c R t) = 0} =
      {t ∈ Icc (0 : ℝ) (2 * Real.pi) | (P.comp A).eval (Complex.exp (t * I)) = 0} by
    ext t; simp [A, Polynomial.eval_comp, circleMap]) ▸ finite_eval_exp_eq_zero hPA 0 (2 * Real.pi)

/-- Spijker's lemma on an arbitrary circle (complex-derivative form): the contour arc-length
integral `∫ θ in 0..2π, |R| * ‖deriv (fun z => p.eval z / q.eval z) (circleMap c R θ)‖` is at
most `2π N M`. -/
theorem integral_norm_deriv_rational_eval_circleMap_le (p q : Polynomial ℂ) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (c : ℂ) (R : ℝ) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (circleMap c R θ) / q.eval (circleMap c R θ)‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |R| * ‖deriv (fun z : ℂ => p.eval z / q.eval z) (circleMap c R θ)‖ ≤
      2 * Real.pi * N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  by_cases hR : R = 0
  · subst hR; simp only [abs_zero, zero_mul, intervalIntegral.integral_zero]; positivity
  by_cases hpq : p = 0 ∨ q = 0
  · rcases hpq with rfl | rfl <;> (simp only [Polynomial.eval_zero, zero_div, div_zero,
      deriv_const', norm_zero, mul_zero, intervalIntegral.integral_zero]; positivity)
  push Not at hpq
  obtain ⟨g, p₁, q₁, hg0, hp₁, hq₁, _, _, hq₁_ne, _, _⟩ :=
    removable_singularity_reduction hpq.left hpq.right (by positivity : (0 : ℝ) < 2 * Real.pi)
      (continuous_circleMap c R) (fun P hP => finite_eval_circleMap_eq_zero hP c hR)
      (fun t _ => hM t)
  rw [intervalIntegral.integral_congr_ae (g := fun θ =>
    ‖deriv (fun s : ℝ => p.eval (circleMap c R s) / q.eval (circleMap c R s)) θ‖) ?_]
  · exact integral_norm_deriv_rational_circleMap_le p q hp hq c R hM
  filter_upwards
    [compl_mem_ae_iff.mpr ((finite_eval_circleMap_eq_zero hg0 c hR).measure_zero volume)]
    with θ hθ hmem
  have hθIcc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    Ioc_subset_Icc_self (uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hmem)
  have hev_z : (fun z => p.eval z / q.eval z) =ᶠ[nhds (circleMap c R θ)]
      (fun z => p₁.eval z / q₁.eval z) := by
    filter_upwards [g.continuous.continuousAt.eventually_ne fun h0 => hθ ⟨hθIcc, h0⟩] with z hz
    rw [hp₁, hq₁, Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_left _ _ hz]
  have hev_s : (fun s => p.eval (circleMap c R s) / q.eval (circleMap c R s)) =ᶠ[nhds θ]
      (fun s => p₁.eval (circleMap c R s) / q₁.eval (circleMap c R s)) :=
    hev_z.comp_tendsto (continuous_circleMap c R).continuousAt
  have hchain : HasDerivAt (fun s => p₁.eval (circleMap c R s) / q₁.eval (circleMap c R s))
      ((circleMap 0 R θ * I) * deriv (fun z => p₁.eval z / q₁.eval z) (circleMap c R θ)) θ :=
    ((p₁.hasDerivAt _).div (q₁.hasDerivAt _) (hq₁_ne θ hθIcc)).differentiableAt.hasDerivAt.scomp
      θ (hasDerivAt_circleMap c R θ)
  rw [hev_z.deriv_eq, hev_s.deriv_eq, hchain.deriv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    norm_circleMap_zero]

/-! ### Spijker's lemma on lines -/

private lemma integrableOn_and_integral_line_Icc (p q : Polynomial ℂ) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (a b : ℂ) {t₁ t₂ M : ℝ} (ht : t₁ ≤ t₂)
    (hM : ∀ t ∈ Icc t₁ t₂, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    IntegrableOn (fun t : ℝ =>
        ‖deriv (fun s : ℝ => p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖)
        (Ioc t₁ t₂) volume ∧
      ∫ t in t₁..t₂,
          ‖deriv (fun s : ℝ => p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖ ≤
        2 * Real.pi * N * M := by
  have heval : ∀ (P : Polynomial ℂ) (s : ℝ), (P.comp (C a + C b * X)).eval (s : ℂ) =
      P.eval (a + b * (s : ℂ)) := fun _ _ => by simp [Polynomial.eval_comp]
  simpa only [heval] using spijker_of_curve (γ := fun t : ℝ => (t : ℂ))
    (natDegree_comp_affine_le hp a b) (natDegree_comp_affine_le hq a b) ht
    (fun t => (hasDerivAt_id t).ofReal_comp) continuous_const Complex.ofReal_injective.injOn
    (fun P hP => (P.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset
      fun _ ⟨_, h0⟩ => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h0))
    (fun _ _ => one_ne_zero) (Polynomial.map (starRingEnd ℂ))
    (fun _ hP => Polynomial.natDegree_map_le.trans hP)
    (fun P _ t _ => by conv_lhs => rw [← Complex.conj_ofReal t]
                       rw [Polynomial.eval_map_apply, one_mul])
    (fun t htm => by rw [heval p t, heval q t]; exact hM t htm)

/-- Spijker's lemma on a segment of a complex line `t ↦ a + b * t`: a rational function `p / q`
of degree at most `N` bounded by `M` on `[t₁, t₂]` maps it to a curve of length `≤ 2π N M`. -/
theorem integral_norm_deriv_rational_line_Icc_le (p q : Polynomial ℂ) {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (a b : ℂ) {t₁ t₂ M : ℝ} (ht : t₁ ≤ t₂)
    (hM : ∀ t ∈ Icc t₁ t₂, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    ∫ t in t₁..t₂, ‖deriv (fun s : ℝ => p.eval (a + b * (s : ℂ)) /
        q.eval (a + b * (s : ℂ))) t‖ ≤ 2 * Real.pi * N * M :=
  (integrableOn_and_integral_line_Icc p q hp hq a b ht hM).right

private lemma natDegree_le_of_forall_norm_div_le {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {M : ℝ} (hM : ∀ t : ℝ, ‖P.eval (t : ℂ) / Q.eval (t : ℂ)‖ ≤ M) :
    P.natDegree ≤ Q.natDegree := by
  by_contra hlt; push Not at hlt; have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set d := P.natDegree; let CP := ∑ k ∈ Finset.range d, ‖P.coeff k‖
  let CQ := ∑ k ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff k‖; let R := ∑ z ∈ Q.roots.toFinset, ‖z‖
  let t : ℝ := max 1 (max (R + 1) ((CP + M * CQ) / ‖P.leadingCoeff‖ + 1))
  have ht1 : 1 ≤ t := le_max_left _ _; have htpos : 0 < t := zero_lt_one.trans_le ht1
  have hR : R + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hQt : Q.eval (t : ℂ) ≠ 0 := fun h0 => by
    have hle : ‖(t : ℂ)‖ ≤ R := Finset.single_le_sum (f := fun z : ℂ => ‖z‖)
      (fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr h0))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos] at hle; linarith
  have hsum : ∀ (A : Polynomial ℂ) (m : ℕ), m ≤ d →
      ‖∑ k ∈ Finset.range m, A.coeff k * (t : ℂ) ^ k‖ ≤
        (∑ k ∈ Finset.range m, ‖A.coeff k‖) * t ^ (d - 1) := fun A m hm => by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1
      (Nat.le_sub_one_of_lt ((Finset.mem_range.mp hk).trans_le hm))) (norm_nonneg _)
  have hQle : ‖Q.eval (t : ℂ)‖ ≤ CQ * t ^ (d - 1) :=
    (Polynomial.eval_eq_sum_range (p := Q) (t : ℂ)).symm ▸ hsum Q (Q.natDegree + 1) hlt
  have hPtail : _ ≤ CP * t ^ (d - 1) := hsum P d le_rfl
  have hdiv : ‖P.eval (t : ℂ)‖ ≤ M * ‖Q.eval (t : ℂ)‖ := by
    have := mul_le_mul_of_nonneg_right (hM t) (norm_nonneg (Q.eval (t : ℂ)))
    rwa [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hQt)] at this
  have htri : ‖P.leadingCoeff‖ * t * t ^ (d - 1) ≤
      ‖P.eval (t : ℂ)‖ + ‖∑ k ∈ Finset.range d, P.coeff k * (t : ℂ) ^ k‖ := by
    have h := norm_sub_le (P.eval (t : ℂ)) (∑ k ∈ Finset.range d, P.coeff k * (t : ℂ) ^ k)
    rw [show P.eval (t : ℂ) - ∑ k ∈ Finset.range d, P.coeff k * (t : ℂ) ^ k =
        P.leadingCoeff * (t : ℂ) ^ d by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff]; ring,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos,
      show t ^ d = t * t ^ (d - 1) by conv_lhs =>
        rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hlt)), pow_succ'],
      ← mul_assoc] at h; exact h
  have hmul := le_of_mul_le_mul_right (show ‖P.leadingCoeff‖ * t * t ^ (d - 1) ≤
    (CP + M * CQ) * t ^ (d - 1) by nlinarith) (pow_pos htpos (d - 1))
  have hlc : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  linarith [(div_lt_iff₀' hlc).mp (show (CP + M * CQ) / ‖P.leadingCoeff‖ < t from
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _)))]

private lemma lintegral_norm_deriv_rational_line_le (p q : Polynomial ℂ) {N : ℕ}
    (hq : q.natDegree ≤ N) (a b : ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    ∫⁻ t : ℝ, ENNReal.ofReal
        ‖deriv (fun s : ℝ => p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖ ≤
      ENNReal.ofReal (2 * Real.pi * N * M) := by
  set P := p.comp (C a + C b * X); set Q := q.comp (C a + C b * X)
  have heval : ∀ (R : Polynomial ℂ) (s : ℝ), (R.comp (C a + C b * X)).eval (s : ℂ) =
      R.eval (a + b * (s : ℂ)) := fun _ _ => by simp [Polynomial.eval_comp]
  simp_rw [← heval p, ← heval q]
  by_cases hPQ : P = 0 ∨ Q = 0
  · rcases hPQ with h0 | h0 <;> simp [P, Q, h0]
  push Not at hPQ
  have hQdeg := natDegree_comp_affine_le hq a b
  have hPdeg := (natDegree_le_of_forall_norm_div_le hPQ.left hPQ.right fun t => by
    simpa only [P, Q, heval] using hM t).trans hQdeg
  let f : ℝ → ℝ := fun t => ‖deriv (fun s : ℝ => P.eval (s : ℂ) / Q.eval (s : ℂ)) t‖
  refine le_of_tendsto (MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
    (f := fun n : ℕ => indicator (Ioc (-(n : ℝ)) (n : ℝ)) fun t => ENNReal.ofReal (f t))
    (F := fun t => ENNReal.ofReal (f t))
    (fun n => ((measurable_deriv _).norm.ennreal_ofReal.indicator measurableSet_Ioc).aemeasurable)
    (Filter.Eventually.of_forall fun t m n hmn => indicator_le_indicator_of_subset
      (Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)) (fun _ => bot_le) t)
    (Filter.Eventually.of_forall fun t => tendsto_const_nhds.congr' <| by
      filter_upwards [Filter.eventually_gt_atTop (Nat.ceil |t|)] with n hn
      have hlt : |t| < n := lt_of_le_of_lt (Nat.le_ceil |t|) (Nat.cast_lt.mpr hn)
      simp [show t ∈ Ioc (-(n : ℝ)) (n : ℝ) from
        ⟨by linarith [(abs_lt.mp hlt).left], (abs_lt.mp hlt).right.le⟩]))
    (Filter.Eventually.of_forall fun n => ?_)
  have hnle : -(n : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hint, hle⟩ := integrableOn_and_integral_line_Icc P Q hPdeg hQdeg 0 1 hnle fun t _ => by
    simpa only [zero_add, one_mul, P, Q, heval] using hM t
  simp only [zero_add, one_mul] at hint hle; rw [lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => norm_nonneg _),
    ← intervalIntegral.integral_of_le hnle]; exact ENNReal.ofReal_le_ofReal hle

/-- A complex rational function bounded on `t ↦ a + b * t` has integrable derivative norm there. -/
theorem integrable_norm_deriv_rational_line (p q : Polynomial ℂ) (a b : ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    Integrable (fun t : ℝ =>
      ‖deriv (fun s : ℝ => p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖) := by
  refine ⟨(measurable_deriv _).norm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  exact (lintegral_norm_deriv_rational_line_le p q le_rfl a b hM).trans_lt ENNReal.ofReal_lt_top

/-- Spijker's lemma on a complex line `t ↦ a + b * t`: if `q.natDegree ≤ N` and
`‖p(a + b t) / q(a + b t)‖ ≤ M` for all `t : ℝ`, then the total arc length is at most `2π N M`. -/
theorem integral_norm_deriv_rational_line_le (p q : Polynomial ℂ) {N : ℕ}
    (hq : q.natDegree ≤ N) (a b : ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, ‖p.eval (a + b * (t : ℂ)) / q.eval (a + b * (t : ℂ))‖ ≤ M) :
    ∫ t : ℝ, ‖deriv (fun s : ℝ => p.eval (a + b * (s : ℂ)) / q.eval (a + b * (s : ℂ))) t‖ ≤
      2 * Real.pi * N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_deriv_rational_line p q a b hM)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  exact lintegral_norm_deriv_rational_line_le p q hq a b hM

/-! ### Sharpness and boundary examples -/

private lemma integral_norm_deriv_exp_real_mul_I (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (fun s : ℝ => Complex.exp (((c : ℂ) * I) * (s : ℂ))) θ‖ = 2 * Real.pi * |c| := by
  rw [intervalIntegral.integral_congr (g := fun _ => |c|) fun θ _ => by
    rw [((by simpa using (hasDerivAt_id θ).ofReal_comp.const_mul ((c : ℂ) * I) :
        HasDerivAt (fun s : ℝ => ((c : ℂ) * I) * (s : ℂ)) ((c : ℂ) * I) θ).cexp).deriv,
      norm_mul, show ((c : ℂ) * I) * (θ : ℂ) = ((c * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs], intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Equality is attained in Spijker's lemma for `r(z) = z ^ N` on the unit circle. -/
example (N : ℕ) : ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖deriv (fun s : ℝ => (X ^ N : Polynomial ℂ).eval (Complex.exp (s * I)) /
      (1 : Polynomial ℂ).eval (Complex.exp (s * I))) θ‖ = 2 * Real.pi * N * 1 := by
  rw [show (fun s : ℝ => (X ^ N : Polynomial ℂ).eval (Complex.exp (s * I)) /
      (1 : Polynomial ℂ).eval (Complex.exp (s * I))) =
      fun s : ℝ => Complex.exp ((((N : ℝ) : ℂ) * I) * (s : ℂ)) by
    ext s; simp [← Complex.exp_natCast_mul]; ring_nf,
    integral_norm_deriv_exp_real_mul_I, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), mul_one]

/-- The bound `hp : p.natDegree ≤ N` is necessary: `p = X ^ 2, q = 1, N = 1, M = 1` gives `4π`. -/
example : ¬ (∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖deriv (fun s : ℝ => (X ^ 2 : Polynomial ℂ).eval (Complex.exp (s * I)) /
      (1 : Polynomial ℂ).eval (Complex.exp (s * I))) θ‖ ≤ 2 * Real.pi * (1 : ℕ) * 1) := by
  rw [show (fun s : ℝ => (X ^ 2 : Polynomial ℂ).eval (Complex.exp (s * I)) /
      (1 : Polynomial ℂ).eval (Complex.exp (s * I))) =
      fun s : ℝ => Complex.exp ((((2 : ℝ) : ℂ) * I) * (s : ℂ)) by
    ext s; simp [sq, ← Complex.exp_add]; ring_nf, integral_norm_deriv_exp_real_mul_I]
  norm_num; linarith [Real.pi_pos]

/-- The bound `hq : q.natDegree ≤ N` is necessary: `p = 1, q = X ^ 2, N = 1, M = 1` gives `4π`. -/
example : ¬ (∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖deriv (fun s : ℝ => (1 : Polynomial ℂ).eval (Complex.exp (s * I)) /
      (X ^ 2 : Polynomial ℂ).eval (Complex.exp (s * I))) θ‖ ≤ 2 * Real.pi * (1 : ℕ) * 1) := by
  rw [show (fun s : ℝ => (1 : Polynomial ℂ).eval (Complex.exp (s * I)) /
      (X ^ 2 : Polynomial ℂ).eval (Complex.exp (s * I))) =
      fun s : ℝ => Complex.exp ((((-2 : ℝ) : ℂ) * I) * (s : ℂ)) by
    ext s; simp [sq, ← Complex.exp_add, ← Complex.exp_neg]; ring_nf,
    integral_norm_deriv_exp_real_mul_I]
  norm_num; linarith [Real.pi_pos]

end TauCeti
