/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linear substitutions in the improper Laplace transform

The Laplace integral `∫₀^∞ e^{-st} f(t) dt`, read as the limit of the truncated integrals, obeys the
same four substitution rules as the absolutely convergent one. Each rule is an equivalence: the
improper integral on one side converges exactly when the one on the other side does.

* Dilation: for `a > 0`, the transform of `f(at)` at `s` is `a⁻¹ F(s / a)`.
* Damping: the transform of `e^{wt} f(t)` at `s` is `F(s - w)`.
* Delay: for `b ≥ 0`, the transform of `1_{[b, ∞)}(t) f(t - b)` at `s` is `e^{-sb} F(s)`.
* Advance: if `f` is integrable between `0` and `b`, the transform of `f(t + b)` at `s` is
  `e^{sb} (F(s) - ∫₀^b e^{-st} f(t) dt)`. Here `b` may be negative.

The advance rule needs the integrability of `f` between `0` and `b`: without it `t ↦ f(t + b)` can
have a convergent Laplace integral while `f` is not locally integrable on `[0, ∞)`.

## Main results

* `TauCeti.hasImproperLaplace_comp_mul_left_iff`, `TauCeti.hasImproperLaplace_cexp_mul_smul_iff`,
  `TauCeti.hasImproperLaplace_indicator_comp_sub_iff`,
  `IntervalIntegrable.hasImproperLaplace_comp_add_iff`:
  the four rules for a given value of the transform.
* `TauCeti.improperLaplaceConvergent_comp_mul_left_iff`,
  `TauCeti.improperLaplaceConvergent_cexp_mul_smul_iff`,
  `TauCeti.improperLaplaceConvergent_indicator_comp_sub_iff`,
  `IntervalIntegrable.improperLaplaceConvergent_comp_add_iff`: the equivalences of convergence.
* `TauCeti.improperLaplace_comp_mul_left`, `TauCeti.improperLaplace_cexp_mul_smul`,
  `TauCeti.improperLaplace_indicator_comp_sub`: the first three rules for the function
  `TauCeti.improperLaplace`, also where the integrals diverge and both sides are `0`.
* `TauCeti.ImproperLaplaceConvergent.improperLaplace_comp_add`: the advance rule for
  `TauCeti.improperLaplace`, at a point of convergence.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 7.1, p. 31, Theorem 7.2, p. 32, Theorem 7.5, p. 35, and Theorem 7.7, p. 36.
* Adapted from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Laplace/Substitution.lean`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f g : ℝ → E} {s s' w : ℂ} {F : E} {a b : ℝ}

/-- A rule that holds as an equivalence for every value of the transform, the value of one side
being a surjective function of the value of the other, is an equivalence of convergence. -/
private theorem improperLaplaceConvergent_iff_of_forall_iff {φ : E → E} (hφ : φ.Surjective)
    (h : ∀ F : E, HasImproperLaplace g s (φ F) ↔ HasImproperLaplace f s' F) :
    ImproperLaplaceConvergent g s ↔ ImproperLaplaceConvergent f s' := by
  rw [improperLaplaceConvergent_iff, improperLaplaceConvergent_iff, hφ.exists]
  exact exists_congr h

/-- A rule `𝓛g(s) = c 𝓛f(s')` with `c ≠ 0` that holds as an equivalence for every value of the
transform holds for `improperLaplace`, also where the integrals diverge. -/
private theorem improperLaplace_eq_smul_of_forall_iff {c : ℂ} (hc : c ≠ 0)
    (h : ∀ F : E, HasImproperLaplace g s (c • F) ↔ HasImproperLaplace f s' F) :
    improperLaplace g s = c • improperLaplace f s' := by
  by_cases hf : ImproperLaplaceConvergent f s'
  · exact ((h _).2 hf.hasImproperLaplace).improperLaplace_eq
  · have hg : ¬ ImproperLaplaceConvergent g s := by
      rwa [improperLaplaceConvergent_iff_of_forall_iff (MulAction.surjective₀ hc) h]
    rw [improperLaplace_of_not_improperLaplaceConvergent hf,
      improperLaplace_of_not_improperLaplaceConvergent hg, smul_zero]

/-! ### Dilation -/

/-- **Dilation rule.** For `a > 0`, the improper Laplace integral of `t ↦ f(at)` converges at `s`
to `a⁻¹ F` if and only if that of `f` converges at `s / a` to `F`. -/
theorem hasImproperLaplace_comp_mul_left_iff (ha : 0 < a) :
    HasImproperLaplace (fun t : ℝ ↦ f (a * t)) s ((a⁻¹ : ℂ) • F) ↔
      HasImproperLaplace f (s / a) F := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  -- the truncation at `T` on the left is the truncation at `a * T` on the right
  have htrunc (T : ℝ) : ∫ t in (0 : ℝ)..T, cexp (-s * t) • f (a * t) =
      (a⁻¹ : ℂ) • ∫ u in (0 : ℝ)..a * T, cexp (-(s / a) * u) • f u := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := T)
      (fun u : ℝ ↦ cexp (-(s / a) * u) • f u) ha.ne'
    rw [mul_zero, ← coe_smul, ofReal_inv] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : -(s / a) * ((a * t : ℝ) : ℂ) = -s * t := by
      rw [ofReal_mul, ← mul_assoc, neg_mul, div_mul_cancel₀ _ ha']
    simp only [hexp]
  have hT (G : ℝ → E) : Tendsto (fun T ↦ G (a * T)) atTop (𝓝 F) ↔ Tendsto G atTop (𝓝 F) := by
    conv_rhs => rw [← (OrderIso.mulLeft₀ a ha).map_atTop, tendsto_map'_iff]
    simp only [Function.comp_def, OrderIso.mulLeft₀_apply]
  rw [hasImproperLaplace_iff, hasImproperLaplace_iff]
  refine and_congr ?_ ?_
  · simpa only [smul_eq_mul, mul_zero] using
      locallyIntegrableOn_Ici_comp_smul_iff (μ := volume) (f := f) (a := 0) ha
  simp only [htrunc, tendsto_const_smul_iff₀ (inv_ne_zero ha')]
  rw [hT fun T ↦ ∫ u in (0 : ℝ)..T, cexp (-(s / a) * u) • f u]

/-- For `a > 0`, the improper Laplace integral of `t ↦ f(at)` converges at `s` if and only if that
of `f` converges at `s / a`. -/
theorem improperLaplaceConvergent_comp_mul_left_iff (ha : 0 < a) :
    ImproperLaplaceConvergent (fun t : ℝ ↦ f (a * t)) s ↔ ImproperLaplaceConvergent f (s / a) :=
  improperLaplaceConvergent_iff_of_forall_iff
    (MulAction.surjective₀ (inv_ne_zero (ofReal_ne_zero.2 ha.ne'))) fun _ ↦
    hasImproperLaplace_comp_mul_left_iff ha

/-- For `a > 0`, the improper Laplace transform of `t ↦ f(at)` at `s` is `a⁻¹` times that of `f` at
`s / a`. Where the integrals diverge both sides are `0`. -/
theorem improperLaplace_comp_mul_left (ha : 0 < a) :
    improperLaplace (fun t : ℝ ↦ f (a * t)) s = (a⁻¹ : ℂ) • improperLaplace f (s / a) :=
  improperLaplace_eq_smul_of_forall_iff (inv_ne_zero (ofReal_ne_zero.2 ha.ne')) fun _ ↦
    hasImproperLaplace_comp_mul_left_iff ha

/-! ### Damping -/

/-- **Damping rule.** The improper Laplace integral of `t ↦ e^{wt} f(t)` converges at `s` to `F` if
and only if that of `f` converges at `s - w` to `F`. -/
theorem hasImproperLaplace_cexp_mul_smul_iff :
    HasImproperLaplace (fun t : ℝ ↦ cexp (w * t) • f t) s F ↔ HasImproperLaplace f (s - w) F := by
  have hmul (z : ℂ) {h : ℝ → E} (hh : LocallyIntegrableOn h (Ici 0)) :
      LocallyIntegrableOn (fun t : ℝ ↦ cexp (z * t) • h t) (Ici 0) :=
    hh.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ cexp (w * t) • f t) (Ici 0) ↔
      LocallyIntegrableOn f (Ici 0) := by
    refine ⟨fun h ↦ ?_, hmul w⟩
    simpa only [smul_smul, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
      one_smul] using hmul (-w) h
  have hexp (t : ℝ) : cexp (-s * t) • cexp (w * t) • f t = cexp (-(s - w) * t) • f t := by
    rw [smul_smul, ← Complex.exp_add]
    congr 2
    ring
  simp only [hasImproperLaplace_iff, hloc, hexp]

/-- The improper Laplace integral of `t ↦ e^{wt} f(t)` converges at `s` if and only if that of `f`
converges at `s - w`. -/
theorem improperLaplaceConvergent_cexp_mul_smul_iff :
    ImproperLaplaceConvergent (fun t : ℝ ↦ cexp (w * t) • f t) s ↔
      ImproperLaplaceConvergent f (s - w) :=
  improperLaplaceConvergent_iff_of_forall_iff Function.surjective_id fun _ ↦
    hasImproperLaplace_cexp_mul_smul_iff

/-- The improper Laplace transform of `t ↦ e^{wt} f(t)` at `s` is that of `f` at `s - w`. Where the
integrals diverge both sides are `0`. -/
theorem improperLaplace_cexp_mul_smul :
    improperLaplace (fun t : ℝ ↦ cexp (w * t) • f t) s = improperLaplace f (s - w) := by
  simpa only [one_smul] using improperLaplace_eq_smul_of_forall_iff (one_ne_zero (α := ℂ))
    fun F : E ↦ by rw [one_smul, hasImproperLaplace_cexp_mul_smul_iff (f := f) (w := w)]

/-! ### Advance -/

/-- **Advance rule.** If `f` is integrable between `0` and `b`, the improper Laplace integral of
`t ↦ f(t + b)` converges at `s` to `e^{sb} (F - ∫₀^b e^{-st} f(t) dt)` if and only if that of `f`
converges at `s` to `F`. The shift `b` may be negative. -/
theorem _root_.IntervalIntegrable.hasImproperLaplace_comp_add_iff
    (hf : IntervalIntegrable f volume 0 b) :
    HasImproperLaplace (fun t : ℝ ↦ f (t + b)) s
        (cexp (s * b) • (F - ∫ t in (0 : ℝ)..b, cexp (-s * t) • f t)) ↔
      HasImproperLaplace f s F := by
  rw [hasImproperLaplace_iff, hasImproperLaplace_iff, locallyIntegrableOn_Ici_comp_add_right_iff,
    zero_add, ← hf.locallyIntegrableOn_Ici_iff]
  refine and_congr_right fun hl ↦ ?_
  -- the truncation at `T` on the left is the truncation at `T + b` on the right, up to the
  -- fixed integral over `[0, b]`
  have htrunc : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f (t + b)) =ᶠ[atTop]
      fun T ↦ cexp (s * b) • ((∫ u in (0 : ℝ)..T + b, cexp (-s * u) • f u) -
        ∫ u in (0 : ℝ)..b, cexp (-s * u) • f u) := by
    filter_upwards [eventually_ge_atTop (-b)] with T hT
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := T)
      (fun u : ℝ ↦ cexp (s * b) • cexp (-s * u) • f u) b
    rw [zero_add] at h
    rw [intervalIntegral.integral_interval_sub_left
      (hl.intervalIntegrable_cexp_neg_mul_smul s (neg_le_iff_add_nonneg.1 hT))
      ((intervalIntegrable_cexp_neg_mul_smul_iff s).2 hf), ← intervalIntegral.integral_smul, ← h]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : s * b + -s * ((t + b : ℝ) : ℂ) = -s * t := by
      push_cast
      ring
    simp only [smul_smul, ← Complex.exp_add, hexp]
  have hT (G : ℝ → E) : Tendsto (fun T ↦ G (T + b)) atTop (𝓝 F) ↔ Tendsto G atTop (𝓝 F) := by
    conv_rhs => rw [← (OrderIso.addRight b).map_atTop, tendsto_map'_iff]
    simp only [Function.comp_def, OrderIso.addRight_apply]
  rw [tendsto_congr' htrunc, tendsto_const_smul_iff₀ (Complex.exp_ne_zero _),
    tendsto_sub_const_iff, hT fun T ↦ ∫ u in (0 : ℝ)..T, cexp (-s * u) • f u]

/-- If `f` is integrable between `0` and `b`, the improper Laplace integral of `t ↦ f(t + b)`
converges at `s` if and only if that of `f` does. -/
theorem _root_.IntervalIntegrable.improperLaplaceConvergent_comp_add_iff
    (hf : IntervalIntegrable f volume 0 b) :
    ImproperLaplaceConvergent (fun t : ℝ ↦ f (t + b)) s ↔ ImproperLaplaceConvergent f s :=
  improperLaplaceConvergent_iff_of_forall_iff
    ((MulAction.surjective₀ (Complex.exp_ne_zero (s * b))).comp
      (Equiv.subRight (∫ t in (0 : ℝ)..b, cexp (-s * t) • f t)).surjective) fun _ ↦
    hf.hasImproperLaplace_comp_add_iff

/-- If `f` is integrable between `0` and `b` and its improper Laplace integral converges at `s`,
the improper Laplace transform of `t ↦ f(t + b)` at `s` is
`e^{sb} (𝓛f(s) - ∫₀^b e^{-st} f(t) dt)`. -/
theorem ImproperLaplaceConvergent.improperLaplace_comp_add (h : ImproperLaplaceConvergent f s)
    (hf : IntervalIntegrable f volume 0 b) :
    improperLaplace (fun t : ℝ ↦ f (t + b)) s =
      cexp (s * b) • (improperLaplace f s - ∫ t in (0 : ℝ)..b, cexp (-s * t) • f t) :=
  (hf.hasImproperLaplace_comp_add_iff.2 h.hasImproperLaplace).improperLaplace_eq

/-! ### Delay -/

/-- **Delay rule.** For `b ≥ 0`, the improper Laplace integral of the delayed function
`t ↦ 1_{[b, ∞)}(t) f(t - b)` converges at `s` to `e^{-sb} F` if and only if that of `f` converges at
`s` to `F`. -/
theorem hasImproperLaplace_indicator_comp_sub_iff (hb : 0 ≤ b) :
    HasImproperLaplace ((Ici b).indicator fun t ↦ f (t - b)) s (cexp (-s * b) • F) ↔
      HasImproperLaplace f s F := by
  set g : ℝ → E := (Ici b).indicator fun t ↦ f (t - b) with hg
  -- `g` vanishes almost everywhere on `(0, b]`, and its advance by `b` is `f` on `(0, ∞)`
  have hg₀ : ∀ᵐ t, t ∈ Ι 0 b → g t = 0 := by
    filter_upwards [volume.ae_ne b] with t htb ht
    rw [uIoc_of_le hb] at ht
    exact indicator_of_notMem (notMem_Ici.2 (ht.2.lt_of_ne htb)) _
  have hgi : IntervalIntegrable g volume 0 b :=
    (intervalIntegrable_const (c := (0 : E))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (hg₀.mono fun t h ht ↦ (h ht).symm))
  have hgI : ∫ t in (0 : ℝ)..b, cexp (-s * t) • g t = 0 :=
    intervalIntegral.integral_zero_ae (hg₀.mono fun t h ht ↦ by rw [h ht, smul_zero])
  have hgf : (fun t ↦ g (t + b)) =ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hg, indicator_of_mem (mem_Ici.2 (le_add_of_nonneg_left (mem_Ioi.1 ht).le)),
      add_sub_cancel_right]
  rw [← hgi.hasImproperLaplace_comp_add_iff, hgI, sub_zero]
  simp only [neg_mul, Complex.exp_neg, smul_inv_smul₀ (Complex.exp_ne_zero _)]
  exact ⟨fun h ↦ h.congr_ae hgf, fun h ↦ h.congr_ae hgf.symm⟩

/-- For `b ≥ 0`, the improper Laplace integral of the delayed function
`t ↦ 1_{[b, ∞)}(t) f(t - b)` converges at `s` if and only if that of `f` does. -/
theorem improperLaplaceConvergent_indicator_comp_sub_iff (hb : 0 ≤ b) :
    ImproperLaplaceConvergent ((Ici b).indicator fun t ↦ f (t - b)) s ↔
      ImproperLaplaceConvergent f s :=
  improperLaplaceConvergent_iff_of_forall_iff
    (MulAction.surjective₀ (Complex.exp_ne_zero (-s * b))) fun _ ↦
    hasImproperLaplace_indicator_comp_sub_iff hb

/-- For `b ≥ 0`, the improper Laplace transform of the delayed function
`t ↦ 1_{[b, ∞)}(t) f(t - b)` at `s` is `e^{-sb}` times that of `f`. Where the integrals diverge both
sides are `0`. -/
theorem improperLaplace_indicator_comp_sub (hb : 0 ≤ b) :
    improperLaplace ((Ici b).indicator fun t ↦ f (t - b)) s =
      cexp (-s * b) • improperLaplace f s :=
  improperLaplace_eq_smul_of_forall_iff (Complex.exp_ne_zero _) fun _ ↦
    hasImproperLaplace_indicator_comp_sub_iff hb

end TauCeti
