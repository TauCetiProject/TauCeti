/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The Weyl fractional integral

For `a > 0` and a function `g` on a half-line `[c₀, ∞)` whose support is bounded above, the
Weyl fractional integral of order `a` is

`W^a g(c) = Γ(a)⁻¹ ∫_c^∞ (w - c)^(a - 1) g(w) dw`,

the fractional integral taken from `+∞`. It is the integral operator behind the Abel transform
of the rank-one symmetric spaces: with `G(u) = F(arcosh u)`, the Abel transform of a radial
function `F` on the real hyperbolic space `ℍ^{m+1}` is a multiple of `W^{m/2} G` read at
`u = cosh s`, and in the same way the Abel transform of the Jacobi analysis with parameters
`(α, -1/2)` is a multiple of `W^{α + 1/2} G`. Inverting `W^a` inverts those transforms.
Riemann–Liouville's fractional integral `TauCeti.fractionalIntegral` is taken from the base
point `0` instead; for `g` vanishing to the right of `M` the two are related by the reflection
`w ↦ M - w`, which depends on the choice of `M`, so `W^a` gets its own definition here.

This file develops `W^a` on the functions continuous on `[c₀, ∞)` that vanish to the right of
some `M`. Such a function is integrated against the kernel only over `(c, ∞)`, so `W^a g(c)` for
`c ≥ c₀` sees `g` only on `[c₀, ∞)`, and `W^a g` again vanishes to the right of `M`. Euler's
beta integral gives the semigroup law `W^a W^b = W^{a + b}`, and `W^1 g(c) = ∫_c^∞ g` is a
primitive of `-g`; together they give `-(d/dc) W^{a + 1} g = W^a g`, so `n` derivatives invert
`W^n` and, for `a < n`, `(-d/dc)^n W^{n - a}` inverts `W^a`. On smooth functions `W^a` commutes
with differentiation, so `W^a` is a bijection of the smooth functions on `[c₀, ∞)` that vanish to
the right of `M`.

## Main definitions

* `TauCeti.weylFractionalIntegral a g c`: the Weyl fractional integral `W^a g(c)`.

## Main results

* `TauCeti.weylFractionalIntegral_eq_zero_of_le`: `W^a g` vanishes to the right of `M` when `g`
  does.
* `TauCeti.integrableOn_Ioi_rpow_sub_smul`: the integral defining `W^a g(c)` converges
  absolutely.
* `TauCeti.weylFractionalIntegral_weylFractionalIntegral`: the semigroup law
  `W^a W^b = W^{a + b}` on `[c₀, ∞)`.
* `TauCeti.continuousOn_weylFractionalIntegral`: `W^a g` is continuous on `[c₀, ∞)`.
* `TauCeti.hasDerivWithinAt_weylFractionalIntegral_one`,
  `TauCeti.hasDerivWithinAt_weylFractionalIntegral_add_one`: the derivative of `W^1 g` is `-g`,
  and that of `W^{a + 1} g` is `-W^a g`.
* `TauCeti.hasDerivWithinAt_weylFractionalIntegral`, `TauCeti.contDiffOn_weylFractionalIntegral`,
  `TauCeti.iteratedDerivWithin_weylFractionalIntegral`: `W^a` commutes with differentiation and
  preserves the classes `C^n` on `[c₀, ∞)`.
* `TauCeti.iteratedDerivWithin_weylFractionalIntegral_natCast`: `(-d/dc)^n W^n g = g`.
* `TauCeti.eqOn_of_eqOn_weylFractionalIntegral`, `TauCeti.exists_weylFractionalIntegral_eqOn`:
  `W^a` is injective on the continuous functions and maps the smooth functions onto themselves.

## References

* S. G. Samko, A. A. Kilbas and O. I. Marichev, *Fractional integrals and derivatives: theory
  and applications*, Gordon and Breach, 1993 (the Weyl and Liouville fractional integrals).
* G. Heckman and H. Schlichtkrull, *Harmonic analysis and special functions on symmetric spaces*,
  Academic Press, 1994, Part I, §5.4 (the Abel transform).
* NIST Digital Library of Mathematical Functions, §1.15(vi) (fractional integrals) and 5.12.1
  (the beta integral).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Weyl fractional integral** of order `a`,
`W^a g(c) = Γ(a)⁻¹ ∫_c^∞ (w - c)^(a - 1) g(w) dw`. It is meant for `a > 0`, `g` continuous on
`[c₀, ∞)` with support bounded above, and `c ≥ c₀`, where the integral converges absolutely
(`TauCeti.integrableOn_Ioi_rpow_sub_smul`). -/
def weylFractionalIntegral (a : ℝ) (g : ℝ → E) (c : ℝ) : E :=
  (Real.Gamma a)⁻¹ • ∫ w in Ioi c, (w - c) ^ (a - 1) • g w

/-- The defining formula of `TauCeti.weylFractionalIntegral`. -/
theorem weylFractionalIntegral_def (a : ℝ) (g : ℝ → E) (c : ℝ) :
    weylFractionalIntegral a g c = (Real.Gamma a)⁻¹ • ∫ w in Ioi c, (w - c) ^ (a - 1) • g w :=
  (rfl)

/-- `W^a g(c)` depends only on the values of `g` on `(c, ∞)`. -/
theorem weylFractionalIntegral_congr {g₁ g₂ : ℝ → E} {c : ℝ} (h : EqOn g₁ g₂ (Ioi c)) (a : ℝ) :
    weylFractionalIntegral a g₁ c = weylFractionalIntegral a g₂ c := by
  rw [weylFractionalIntegral_def, weylFractionalIntegral_def]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by simp only [h hw]

/-- `W^a` maps the zero function to zero. -/
@[simp]
theorem weylFractionalIntegral_zero (a c : ℝ) : weylFractionalIntegral a (0 : ℝ → E) c = 0 := by
  simp [weylFractionalIntegral_def]

/-- `W^a` commutes with negation. -/
@[simp]
theorem weylFractionalIntegral_neg (a : ℝ) (g : ℝ → E) (c : ℝ) :
    weylFractionalIntegral a (-g) c = -weylFractionalIntegral a g c := by
  simp [weylFractionalIntegral_def, integral_neg]

/-- `W^a` commutes with multiplication by a real scalar. -/
@[simp]
theorem weylFractionalIntegral_smul (a r : ℝ) (g : ℝ → E) (c : ℝ) :
    weylFractionalIntegral a (r • g) c = r • weylFractionalIntegral a g c := by
  simp only [weylFractionalIntegral_def, Pi.smul_apply, smul_comm _ r, integral_smul]

/-- `W^a` is additive on functions for which both defining integrals converge. -/
theorem weylFractionalIntegral_add {g₁ g₂ : ℝ → E} {a c : ℝ}
    (hg₁ : IntegrableOn (fun w ↦ (w - c) ^ (a - 1) • g₁ w) (Ioi c))
    (hg₂ : IntegrableOn (fun w ↦ (w - c) ^ (a - 1) • g₂ w) (Ioi c)) :
    weylFractionalIntegral a (g₁ + g₂) c =
      weylFractionalIntegral a g₁ c + weylFractionalIntegral a g₂ c := by
  simp only [weylFractionalIntegral_def, Pi.add_apply, smul_add, integral_add hg₁ hg₂]

/-- `W^a` is additive on functions for which both defining integrals converge, so it commutes
with subtraction on them. -/
theorem weylFractionalIntegral_sub {g₁ g₂ : ℝ → E} {a c : ℝ}
    (hg₁ : IntegrableOn (fun w ↦ (w - c) ^ (a - 1) • g₁ w) (Ioi c))
    (hg₂ : IntegrableOn (fun w ↦ (w - c) ^ (a - 1) • g₂ w) (Ioi c)) :
    weylFractionalIntegral a (g₁ - g₂) c =
      weylFractionalIntegral a g₁ c - weylFractionalIntegral a g₂ c := by
  simp only [weylFractionalIntegral_def, Pi.sub_apply, smul_sub, integral_sub hg₁ hg₂]

/-- `W^1 g(c) = ∫_c^∞ g`. -/
theorem weylFractionalIntegral_one (g : ℝ → E) (c : ℝ) :
    weylFractionalIntegral 1 g c = ∫ w in Ioi c, g w := by
  simp [weylFractionalIntegral_def]

/-- If `g` vanishes to the right of `M`, so does `W^a g`. -/
theorem weylFractionalIntegral_eq_zero_of_le {g : ℝ → E} {M c : ℝ}
    (hgM : ∀ w, M < w → g w = 0) (hc : M ≤ c) (a : ℝ) : weylFractionalIntegral a g c = 0 := by
  rw [weylFractionalIntegral_def, setIntegral_congr_fun (g := fun _ ↦ (0 : E)) measurableSet_Ioi
    fun w hw ↦ by simp [hgM w (hc.trans_lt hw)], integral_zero, smul_zero]

variable {g : ℝ → E} {a b c₀ M c : ℝ}

/-- The integral defining `W^a g(c)` converges absolutely: for `a > 0`, `g` continuous on
`[c₀, ∞)` and vanishing to the right of `M`, and `c ≥ c₀`, the integrand
`(w - c)^(a - 1) g(w)` is integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_rpow_sub_smul (ha : 0 < a) (hg : ContinuousOn g (Ici c₀))
    (hgM : ∀ w, M < w → g w = 0) (hc : c₀ ≤ c) :
    IntegrableOn (fun w ↦ (w - c) ^ (a - 1) • g w) (Ioi c) := by
  set d := max M c
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_right M c), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hk : IntegrableOn (fun w : ℝ ↦ (w - c) ^ (a - 1)) (Icc c d) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d - c)
        (by linarith : -1 < a - 1)).comp_sub_right c
      rw [zero_add, sub_add_cancel, intervalIntegrable_iff_integrableOn_Icc_of_le
        (le_max_right M c)] at this
      exact this
    exact (hk.smul_continuousOn (hg.mono (Icc_subset_Ici_iff (le_max_right M c) |>.2 hc))
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  · exact integrableOn_zero.congr_fun (fun w hw ↦ by
      simp [hgM w ((le_max_left M c).trans_lt hw)]) measurableSet_Ioi

/-! ### The semigroup law -/

section Semigroup

/-- The integrand of the double integral behind the semigroup law,
`(v, w) ↦ 1_{v < w} (v - c)^(a - 1) (w - v)^(b - 1) g(w)`. -/
private def kernel (a b c : ℝ) (g : ℝ → E) (v w : ℝ) : E :=
  {p : ℝ × ℝ | p.1 < p.2}.indicator
    (fun p ↦ ((p.1 - c) ^ (a - 1) * (p.2 - p.1) ^ (b - 1)) • g p.2) (v, w)

/-- Integrating the kernel in `v ∈ (c, w)` is Euler's beta integral. -/
private theorem integral_kernel_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (ha : 0 < a) (hb : 0 < b) {w : ℝ} (hw : c < w) (x : F) :
    ∫ v in Ioi c, (Iio w).indicator (fun v ↦ ((v - c) ^ (a - 1) * (w - v) ^ (b - 1)) • x) v =
      (beta a b * (w - c) ^ (a + b - 1)) • x := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, integral_smul_const, integral_Ioo_sub_rpow_mul_sub_rpow ha hb hw]

/-- The `v`-sections of the kernel. -/
private theorem kernel_apply_left (a b c : ℝ) (g : ℝ → E) (v w : ℝ) :
    kernel a b c g v w =
      (Iio w).indicator (fun v ↦ ((v - c) ^ (a - 1) * (w - v) ^ (b - 1)) • g w) v := by
  simp only [kernel, indicator_apply, mem_ofPred_eq, mem_Iio]

/-- The `w`-sections of the kernel. -/
private theorem kernel_apply_right (a b c : ℝ) (g : ℝ → E) (v w : ℝ) :
    kernel a b c g v w =
      (Ioi v).indicator (fun w ↦ ((v - c) ^ (a - 1) * (w - v) ^ (b - 1)) • g w) w := by
  simp only [kernel, indicator_apply, mem_ofPred_eq, mem_Ioi]

/-- The kernel is integrable on `(c, ∞)²`: its `v`-integral is a beta integral times `‖g(w)‖`,
which is integrable in `w` by `TauCeti.integrableOn_Ioi_rpow_sub_smul`. -/
private theorem integrable_kernel (ha : 0 < a) (hb : 0 < b) (hg : ContinuousOn g (Ici c₀))
    (hgM : ∀ w, M < w → g w = 0) (hc : c₀ ≤ c) :
    Integrable (Function.uncurry (kernel a b c g))
      ((volume.restrict (Ioi c)).prod (volume.restrict (Ioi c))) := by
  have hgm : AEStronglyMeasurable g (volume.restrict (Ioi c)) :=
    (hg.mono (Ioi_subset_Ici hc)).aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (Function.uncurry (kernel a b c g))
      ((volume.restrict (Ioi c)).prod (volume.restrict (Ioi c))) := by
    have : Function.uncurry (kernel a b c g) = {p : ℝ × ℝ | p.1 < p.2}.indicator
        (fun p ↦ ((p.1 - c) ^ (a - 1) * (p.2 - p.1) ^ (b - 1)) • g p.2) := by
      ext ⟨v, w⟩
      simp only [Function.uncurry_apply_pair, kernel]
    rw [this]
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
    refine AEStronglyMeasurable.smul ?_ hgm.comp_snd
    exact (((measurable_fst.sub_const c).pow_const _).mul
      ((measurable_snd.sub measurable_fst).pow_const _)).aestronglyMeasurable
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · refine Eventually.of_forall fun w ↦ ?_
    simp only [Function.uncurry_apply_pair, kernel_apply_left]
    rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact (integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hb c w).smul_const (g w)
  · have hnorm := (integrableOn_Ioi_rpow_sub_smul (M := M) (add_pos ha hb) hg.norm
      (fun w hw ↦ by simp [hgM w hw]) hc).const_mul (beta a b)
    refine hnorm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hsec : ∀ v ∈ Ioi c, ‖Function.uncurry (kernel a b c g) (v, w)‖ =
        (Iio w).indicator (fun v ↦ ((v - c) ^ (a - 1) * (w - v) ^ (b - 1)) • ‖g w‖) v := by
      intro v hv
      simp only [Function.uncurry_apply_pair, kernel_apply_left, indicator_apply, mem_Iio]
      split_ifs with hvw
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (sub_pos.2 hv).le _) (Real.rpow_nonneg (sub_pos.2 hvw).le _)),
          smul_eq_mul]
      · exact norm_zero
    rw [setIntegral_congr_fun measurableSet_Ioi hsec, integral_kernel_left ha hb hw,
      smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **The semigroup law** of the Weyl fractional integral: for `a, b > 0`, `g` continuous on
`[c₀, ∞)` and vanishing to the right of `M`, and `c ≥ c₀`, `W^a (W^b g)(c) = W^{a + b} g(c)`. -/
theorem weylFractionalIntegral_weylFractionalIntegral [CompleteSpace E] (ha : 0 < a) (hb : 0 < b)
    (hg : ContinuousOn g (Ici c₀)) (hgM : ∀ w, M < w → g w = 0) (hc : c₀ ≤ c) :
    weylFractionalIntegral a (weylFractionalIntegral b g) c =
      weylFractionalIntegral (a + b) g c := by
  have hint := integrable_kernel ha hb hg hgM hc
  -- integrating the kernel in `w` gives the inner integral `W^b g(v)`
  have hleft : ∀ v ∈ Ioi c, ∫ w in Ioi c, kernel a b c g v w =
      (v - c) ^ (a - 1) • ∫ w in Ioi v, (w - v) ^ (b - 1) • g w := by
    intro v hv
    simp only [kernel_apply_right]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left (le_of_lt hv), ← integral_smul]
    simp only [mul_smul]
  -- integrating the kernel in `v` is Euler's beta integral
  have hright : ∀ w ∈ Ioi c, ∫ v in Ioi c, kernel a b c g v w =
      (beta a b * (w - c) ^ (a + b - 1)) • g w := by
    intro w hw
    simp only [kernel_apply_left]
    exact integral_kernel_left ha hb hw (g w)
  have hΓa := (Real.Gamma_pos_of_pos ha).ne'
  have hΓb := (Real.Gamma_pos_of_pos hb).ne'
  calc weylFractionalIntegral a (weylFractionalIntegral b g) c
      = ((Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) •
          ∫ v in Ioi c, ∫ w in Ioi c, kernel a b c g v w := by
        rw [weylFractionalIntegral_def, mul_smul]
        congr 1
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
        rw [hleft v hv, weylFractionalIntegral_def, smul_comm]
    _ = ((Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) •
          ∫ w in Ioi c, ∫ v in Ioi c, kernel a b c g v w := by
        rw [integral_integral_swap hint]
    _ = weylFractionalIntegral (a + b) g c := by
        rw [setIntegral_congr_fun measurableSet_Ioi hright, weylFractionalIntegral_def]
        simp only [mul_smul]
        rw [integral_smul, ← mul_smul, ← mul_smul, beta]
        congr 1
        field_simp

end Semigroup

/-! ### Continuity -/

/-- `W^a g` is continuous on `[c₀, ∞)` for `a > 0` and `g` continuous on `[c₀, ∞)` and
vanishing to the right of `M`. -/
theorem continuousOn_weylFractionalIntegral (ha : 0 < a) (hg : ContinuousOn g (Ici c₀))
    (hgM : ∀ w, M < w → g w = 0) : ContinuousOn (weylFractionalIntegral a g) (Ici c₀) := by
  -- in the variable `s = w - c` the kernel is `s^(a - 1)`, independent of `c`, and the
  -- integrand is dominated by `s^(a - 1) sup ‖g‖` on a bounded range
  have hsub : ∀ c, weylFractionalIntegral a g c =
      (Real.Gamma a)⁻¹ • ∫ s in Ioi 0, s ^ (a - 1) • g (s + c) := by
    intro c
    rw [weylFractionalIntegral_def]
    congr 1
    have h := (measurePreserving_add_right volume c).setIntegral_preimage_emb
      (measurableEmbedding_addRight c) (fun w ↦ (w - c) ^ (a - 1) • g w) (Ioi c)
    rw [preimage_add_const_Ioi, sub_self] at h
    simpa only [add_sub_cancel_right] using h.symm
  -- `g` is bounded on `[c₀, ∞)`: by compactness on `[c₀, M]`, and it vanishes beyond `M`
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (Icc_subset_Ici_self : Icc c₀ M ⊆ Ici c₀))
  have hB : ∀ w ∈ Ici c₀, ‖g w‖ ≤ max B₀ 0 := fun w hw ↦ by
    by_cases hwM : w ≤ M
    · exact (hB₀ w ⟨hw, hwM⟩).trans (le_max_left _ _)
    · rw [hgM w (not_le.1 hwM), norm_zero]
      exact le_max_right _ _
  set B := max B₀ 0
  set L := max M c₀ - c₀
  have hcont : ContinuousOn (fun c ↦ ∫ s in Ioi 0, s ^ (a - 1) • g (s + c)) (Ici c₀) := by
    refine continuousOn_of_dominated (bound := (Ioc 0 L).indicator fun s ↦ s ^ (a - 1) * B)
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) ?_ ?_
    · refine (ContinuousOn.smul (continuousOn_id.rpow_const fun s hs ↦ Or.inl (ne_of_gt hs))
        (hg.comp (continuousOn_id.add continuousOn_const) fun s hs ↦ ?_)).aestronglyMeasurable
        measurableSet_Ioi
      exact (le_add_of_nonneg_left (le_of_lt hs)).trans' hc
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hs) _), indicator_apply]
      split_ifs with hsL
      · exact mul_le_mul_of_nonneg_left (hB _ ((le_add_of_nonneg_left (le_of_lt hs)).trans' hc))
          (Real.rpow_nonneg (le_of_lt hs) _)
      · have hLs : L < s := by
          simp only [mem_Ioc, not_and, not_le] at hsL
          exact hsL hs
        have hMs : M < s + c := by linarith [le_max_left M c₀, mem_Ici.1 hc]
        rw [hgM _ hMs, norm_zero, mul_zero]
    · rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi, max_self]
      have hL : 0 ≤ L := sub_nonneg.2 (le_max_right M c₀)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mul_const B
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact continuousOn_const.smul (hg.comp (continuousOn_const.add continuousOn_id)
        fun c hc ↦ (le_add_of_nonneg_left (le_of_lt hs)).trans' hc)
  exact (hcont.const_smul (Real.Gamma a)⁻¹).congr fun c _ ↦ hsub c

/-! ### Derivatives -/

/-- For `x ≤ d` with `g` vanishing to the right of `M ≤ d`, `W^1 g(x) = ∫_x^d g`. -/
private theorem weylFractionalIntegral_one_eq_intervalIntegral {d x : ℝ}
    (hgM : ∀ w, M < w → g w = 0) (hMd : M ≤ d) (hxd : x ≤ d) :
    weylFractionalIntegral 1 g x = ∫ w in x..d, g w := by
  rw [weylFractionalIntegral_one, intervalIntegral.integral_of_le hxd]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self fun w hw ↦ hgM w (hMd.trans_lt (not_le.1 fun h ↦ hw.2 ⟨hw.1, h⟩))

/-- **The derivative of `W^1 g`.** `W^1 g(c) = ∫_c^∞ g` has derivative `-g(c)` within
`[c₀, ∞)` at every `c ≥ c₀`. -/
theorem hasDerivWithinAt_weylFractionalIntegral_one [CompleteSpace E]
    (hg : ContinuousOn g (Ici c₀)) (hgM : ∀ w, M < w → g w = 0) (hc : c₀ ≤ c) :
    HasDerivWithinAt (weylFractionalIntegral 1 g) (-g c) (Ici c₀) c := by
  set d := max M c + 1
  have hcd : c < d := by linarith [le_max_right M c]
  have hMd : M ≤ d := by linarith [le_max_left M c]
  have : Fact (c ∈ Icc c₀ d) := ⟨⟨hc, hcd.le⟩⟩
  have hgd : ContinuousOn g (Icc c₀ d) := hg.mono Icc_subset_Ici_self
  have hd : HasDerivWithinAt (fun x ↦ ∫ w in x..d, g w) (-g c) (Icc c₀ d) c :=
    intervalIntegral.integral_hasDerivWithinAt_left
      ((hg.mono (by rw [uIcc_of_le hcd.le]; exact Icc_subset_Ici_iff hcd.le |>.2 hc)
        ).intervalIntegrable)
      (hgd.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc c) (hgd c ⟨hc, hcd.le⟩)
  refine (hd.congr (fun x hx ↦ weylFractionalIntegral_one_eq_intervalIntegral hgM hMd hx.2)
    (weylFractionalIntegral_one_eq_intervalIntegral hgM hMd hcd.le)).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds hcd)

/-- **The derivative of `W^{a + 1} g`.** For `a > 0`, `W^{a + 1} g` has derivative `-W^a g(c)`
within `[c₀, ∞)` at every `c ≥ c₀`. -/
theorem hasDerivWithinAt_weylFractionalIntegral_add_one [CompleteSpace E] (ha : 0 < a)
    (hg : ContinuousOn g (Ici c₀)) (hgM : ∀ w, M < w → g w = 0) (hc : c₀ ≤ c) :
    HasDerivWithinAt (weylFractionalIntegral (a + 1) g) (-weylFractionalIntegral a g c)
      (Ici c₀) c := by
  refine (hasDerivWithinAt_weylFractionalIntegral_one (continuousOn_weylFractionalIntegral ha hg
    hgM) (fun w hw ↦ weylFractionalIntegral_eq_zero_of_le hgM hw.le a) hc).congr
    (fun x hx ↦ ?_) ?_
  · rw [weylFractionalIntegral_weylFractionalIntegral one_pos ha hg hgM hx, add_comm]
  · rw [weylFractionalIntegral_weylFractionalIntegral one_pos ha hg hgM hc, add_comm]

/-- **`W^a` commutes with differentiation.** For `a > 0` and `g` differentiable on `[c₀, ∞)`
with continuous derivative, vanishing to the right of `M`, the derivative of `W^a g` within
`[c₀, ∞)` is `W^a g'`. -/
theorem hasDerivWithinAt_weylFractionalIntegral [CompleteSpace E] (ha : 0 < a)
    (hg : DifferentiableOn ℝ g (Ici c₀)) (hg' : ContinuousOn (derivWithin g (Ici c₀)) (Ici c₀))
    (hgM : ∀ w, M < w → g w = 0) (hc : c₀ ≤ c) :
    HasDerivWithinAt (weylFractionalIntegral a g)
      (weylFractionalIntegral a (derivWithin g (Ici c₀)) c) (Ici c₀) c := by
  set g' := derivWithin g (Ici c₀)
  have hg'M : ∀ w, M < w → g' w = 0 := fun w hw ↦ derivWithin_eq_zero_of_lt hgM _ hw
  -- `g = -W^1 g'` on `[c₀, ∞)`, by the fundamental theorem of calculus
  have hrep : ∀ x ∈ Ici c₀, g x = -weylFractionalIntegral 1 g' x := by
    intro x hx
    set d := max M x + 1
    have hxd : x ≤ d := by linarith [le_max_right M x]
    have hMd : M < d := by linarith [le_max_left M x]
    rw [weylFractionalIntegral_one_eq_intervalIntegral hg'M hMd.le hxd,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxd
        (hg.continuousOn.mono (Icc_subset_Ici_iff hxd |>.2 hx))
        (fun y hy ↦ (hg y (mem_Ici.2 (hx.trans hy.1.le))).hasDerivWithinAt.hasDerivAt
          (Ici_mem_nhds (lt_of_le_of_lt hx hy.1)))
        ((hg'.mono (Icc_subset_Ici_iff hxd |>.2 hx)).intervalIntegrable_of_Icc hxd),
      hgM d hMd, zero_sub, neg_neg]
  have hW : ∀ x ∈ Ici c₀, weylFractionalIntegral a g x =
      -weylFractionalIntegral (a + 1) g' x := by
    intro x hx
    rw [weylFractionalIntegral_congr (g₂ := -weylFractionalIntegral 1 g')
      (fun w hw ↦ hrep w (mem_Ici.2 (hx.trans (le_of_lt hw)))), weylFractionalIntegral_neg,
      weylFractionalIntegral_weylFractionalIntegral ha one_pos hg' hg'M hx]
  simpa using ((hasDerivWithinAt_weylFractionalIntegral_add_one ha hg' hg'M hc).neg).congr hW
    (hW c hc)

/-- Under the hypotheses of `TauCeti.hasDerivWithinAt_weylFractionalIntegral`, the derivative of
`W^a g` within `[c₀, ∞)` is `W^a` of the derivative of `g` there. -/
private theorem eqOn_derivWithin_weylFractionalIntegral [CompleteSpace E] (ha : 0 < a)
    (hg : DifferentiableOn ℝ g (Ici c₀)) (hg' : ContinuousOn (derivWithin g (Ici c₀)) (Ici c₀))
    (hgM : ∀ w, M < w → g w = 0) :
    EqOn (derivWithin (weylFractionalIntegral a g) (Ici c₀))
      (weylFractionalIntegral a (derivWithin g (Ici c₀))) (Ici c₀) := fun x hx ↦
  (hasDerivWithinAt_weylFractionalIntegral ha hg hg' hgM hx).derivWithin
    (uniqueDiffOn_Ici c₀ x hx)

/-- **`W^a` preserves smoothness**: for `a > 0` and `g` of class `C^n` on `[c₀, ∞)`, vanishing
to the right of `M`, `W^a g` is of class `C^n` on `[c₀, ∞)`. -/
theorem contDiffOn_weylFractionalIntegral [CompleteSpace E] {n : ℕ∞} (ha : 0 < a)
    (hg : ContDiffOn ℝ n g (Ici c₀)) (hgM : ∀ w, M < w → g w = 0) :
    ContDiffOn ℝ n (weylFractionalIntegral a g) (Ici c₀) := by
  have hs := uniqueDiffOn_Ici c₀
  -- finite orders, by induction on the order, applied to the derivative of `g`
  have key : ∀ k : ℕ, ∀ g : ℝ → E, ContDiffOn ℝ k g (Ici c₀) → (∀ w, M < w → g w = 0) →
      ContDiffOn ℝ k (weylFractionalIntegral a g) (Ici c₀) := by
    intro k
    induction k with
    | zero =>
      intro g hg hgM
      rw [Nat.cast_zero, contDiffOn_zero] at hg ⊢
      exact continuousOn_weylFractionalIntegral ha hg hgM
    | succ k ih =>
      intro g hg hgM
      have hg1 : DifferentiableOn ℝ g (Ici c₀) := hg.differentiableOn (by simp)
      have hg'c := hg.continuousOn_derivWithin hs (by simp)
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs] at hg ⊢
      refine ⟨fun x hx ↦ (hasDerivWithinAt_weylFractionalIntegral ha hg1 hg'c hgM
        hx).differentiableWithinAt, by simp, ?_⟩
      exact (ih _ hg.2.2 fun w hw ↦ derivWithin_eq_zero_of_lt hgM _ hw).congr
        (eqOn_derivWithin_weylFractionalIntegral ha hg1 hg'c hgM)
  induction n using ENat.recTopCoe with
  | top => exact contDiffOn_infty.2 fun k ↦ key k g (hg.of_le (by simp)) hgM
  | coe k => exact key k g hg hgM

/-- **`W^a` commutes with iterated differentiation**: for `a > 0` and `g` of class `C^n` on
`[c₀, ∞)`, vanishing to the right of `M`, the `n`-th derivative of `W^a g` within `[c₀, ∞)` is
`W^a` of the `n`-th derivative of `g`. -/
theorem iteratedDerivWithin_weylFractionalIntegral [CompleteSpace E] {n : ℕ} (ha : 0 < a)
    (hg : ContDiffOn ℝ n g (Ici c₀)) (hgM : ∀ w, M < w → g w = 0) (hc : c₀ ≤ c) :
    iteratedDerivWithin n (weylFractionalIntegral a g) (Ici c₀) c =
      weylFractionalIntegral a (iteratedDerivWithin n g (Ici c₀)) c := by
  have hs := uniqueDiffOn_Ici c₀
  induction n generalizing g c with
  | zero => simp
  | succ n ih =>
    have hg1 : DifferentiableOn ℝ g (Ici c₀) := hg.differentiableOn (by simp)
    have hg'c := hg.continuousOn_derivWithin hs (by simp)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ',
      iteratedDerivWithin_congr (eqOn_derivWithin_weylFractionalIntegral ha hg1 hg'c hgM) hc]
    exact ih (hg.derivWithin hs (by simp)) (fun w hw ↦ derivWithin_eq_zero_of_lt hgM _ hw) hc

/-- **Inversion of `W^n`**: for a natural number `n ≥ 1` and `g` continuous on `[c₀, ∞)`,
vanishing to the right of `M`, `(-d/dc)^n W^n g = g` on `[c₀, ∞)`. -/
theorem iteratedDerivWithin_weylFractionalIntegral_natCast [CompleteSpace E] {n : ℕ} (hn : n ≠ 0)
    (hg : ContinuousOn g (Ici c₀)) (hgM : ∀ w, M < w → g w = 0) (hc : c₀ ≤ c) :
    iteratedDerivWithin n (weylFractionalIntegral n g) (Ici c₀) c = (-1 : ℝ) ^ n • g c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  clear hn
  induction k generalizing c with
  | zero =>
    simpa using (hasDerivWithinAt_weylFractionalIntegral_one hg hgM hc).derivWithin
      (uniqueDiffOn_Ici c₀ c hc)
  | succ k ih =>
    have hD : EqOn (derivWithin (weylFractionalIntegral ((k + 1 + 1 : ℕ) : ℝ) g) (Ici c₀))
        (-weylFractionalIntegral ((k + 1 : ℕ) : ℝ) g) (Ici c₀) := fun x hx ↦ by
      have := hasDerivWithinAt_weylFractionalIntegral_add_one (a := ((k + 1 : ℕ) : ℝ))
        (by positivity) hg hgM hx
      rw [← Nat.cast_add_one] at this
      exact this.derivWithin (uniqueDiffOn_Ici c₀ x hx)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hD hc, iteratedDerivWithin_neg,
      ih hc, pow_succ _ (k + 1), mul_neg_one, neg_smul]

/-- **`W^a` is injective**: for `a > 0`, two functions continuous on `[c₀, ∞)` and vanishing to
the right of some point, whose Weyl fractional integrals of order `a` agree on `[c₀, ∞)`, agree
on `[c₀, ∞)`. -/
theorem eqOn_of_eqOn_weylFractionalIntegral [CompleteSpace E] {g₁ g₂ : ℝ → E} {M₁ M₂ : ℝ}
    (ha : 0 < a) (hg₁ : ContinuousOn g₁ (Ici c₀)) (hg₁M : ∀ w, M₁ < w → g₁ w = 0)
    (hg₂ : ContinuousOn g₂ (Ici c₀)) (hg₂M : ∀ w, M₂ < w → g₂ w = 0)
    (h : EqOn (weylFractionalIntegral a g₁) (weylFractionalIntegral a g₂) (Ici c₀)) :
    EqOn g₁ g₂ (Ici c₀) := by
  -- `W^k = W^{k - a} W^a` for a natural number `k > a`, and `k` derivatives invert `W^k`
  set k := ⌊a⌋₊ + 1
  have hk : a < k := by simpa [k] using Nat.lt_floor_add_one a
  have hk0 : k ≠ 0 := Nat.add_one_ne_zero _
  have hW : EqOn (weylFractionalIntegral k g₁) (weylFractionalIntegral k g₂) (Ici c₀) :=
    fun x hx ↦ by
      rw [← sub_add_cancel (k : ℝ) a,
        ← weylFractionalIntegral_weylFractionalIntegral (sub_pos.2 hk) ha hg₁ hg₁M hx,
        ← weylFractionalIntegral_weylFractionalIntegral (sub_pos.2 hk) ha hg₂ hg₂M hx]
      exact weylFractionalIntegral_congr (fun w hw ↦ h (mem_Ici.2 (hx.trans hw.le))) _
  intro x hx
  have h₁ := iteratedDerivWithin_weylFractionalIntegral_natCast hk0 hg₁ hg₁M hx
  rw [iteratedDerivWithin_congr hW hx,
    iteratedDerivWithin_weylFractionalIntegral_natCast hk0 hg₂ hg₂M hx] at h₁
  exact smul_right_injective E (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h₁.symm

/-- **`W^a` is onto the smooth functions**: for `a > 0` and `h` smooth on `[c₀, ∞)` and
vanishing to the right of `M`, there is a `g` smooth on `[c₀, ∞)` and vanishing to the right of
`M` with `W^a g = h` on `[c₀, ∞)`, namely `g = (-d/dc)^k W^{k - a} h` for a natural number
`k > a`. -/
theorem exists_weylFractionalIntegral_eqOn [CompleteSpace E] {h : ℝ → E} (ha : 0 < a)
    (hh : ContDiffOn ℝ ∞ h (Ici c₀)) (hhM : ∀ w, M < w → h w = 0) :
    ∃ g : ℝ → E, ContDiffOn ℝ ∞ g (Ici c₀) ∧ (∀ w, M < w → g w = 0) ∧
      EqOn (weylFractionalIntegral a g) h (Ici c₀) := by
  have hs := uniqueDiffOn_Ici c₀
  set k := ⌊a⌋₊ + 1
  have hk : a < k := by simpa [k] using Nat.lt_floor_add_one a
  have hk0 : k ≠ 0 := Nat.add_one_ne_zero _
  set H := weylFractionalIntegral ((k : ℝ) - a) h
  have hH : ContDiffOn ℝ ∞ H (Ici c₀) := contDiffOn_weylFractionalIntegral (sub_pos.2 hk) hh hhM
  have hHM : ∀ w, M < w → H w = 0 := fun w hw ↦ weylFractionalIntegral_eq_zero_of_le hhM hw.le _
  have hDH : ∀ j : ℕ, ContDiffOn ℝ ∞ (iteratedDerivWithin j H (Ici c₀)) (Ici c₀) := by
    intro j
    induction j with
    | zero => simpa using hH
    | succ j ih =>
      rw [iteratedDerivWithin_succ]
      exact ih.derivWithin hs (by simp)
  refine ⟨(-1 : ℝ) ^ k • iteratedDerivWithin k H (Ici c₀), (hDH k).const_smul _,
    fun w hw ↦ by simp [iteratedDerivWithin_eq_zero_of_lt hHM k _ hw], fun x hx ↦ ?_⟩
  have hWW : EqOn (weylFractionalIntegral a H) (weylFractionalIntegral k h) (Ici c₀) :=
    fun y hy ↦ by
      rw [weylFractionalIntegral_weylFractionalIntegral ha (sub_pos.2 hk) hh.continuousOn hhM hy,
        add_sub_cancel]
  rw [weylFractionalIntegral_smul,
    ← iteratedDerivWithin_weylFractionalIntegral ha (hH.of_le (by simp)) hHM hx,
    iteratedDerivWithin_congr hWW hx,
    iteratedDerivWithin_weylFractionalIntegral_natCast hk0 hh.continuousOn hhM hx,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end TauCeti
