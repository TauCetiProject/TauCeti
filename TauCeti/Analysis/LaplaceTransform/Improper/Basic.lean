/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.HalfLinePrimitive
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The Laplace transform as an improper integral

The Laplace integral `∫₀^∞ e^{-st} f(t) dt` of a function `f : ℝ → E` with values in a complex
Banach space can converge as an improper integral, that is, as the limit of the truncated integrals
`∫₀^T e^{-st} f(t) dt`, without converging absolutely. This file defines the improper transform,
compares it with the absolutely convergent transform `TauCeti.HasLaplace`, and proves that
convergence at `s₀` implies convergence at every `s` with `Re s > Re s₀`.

The step from `s₀` to `s` is an integration by parts. The primitive `φ(t) = ∫₀^t e^{-s₀u} f(u) du`
is continuous and has a limit at `∞`, so it is bounded, and

`∫₀^T e^{-st} f(t) dt = e^{-(s-s₀)T} φ(T) + (s - s₀) ∫₀^T e^{-(s-s₀)t} φ(t) dt`,

where the first term tends to `0` and the last integral converges absolutely.

Local integrability of `f` on `[0, ∞)` is part of the definition of the improper transform. Without
it the truncated integrals of a function such as `t ↦ 1/t` would all have the value `0` by
convention, and they would converge.

## Main definitions

* `TauCeti.HasImproperLaplace f s F`: `f` is locally integrable on `[0, ∞)` and the truncated
  integrals `∫₀^T e^{-st} f(t) dt` tend to `F` as `T → ∞`.
* `TauCeti.ImproperLaplaceConvergent f s`: the improper integral converges at `s`.
* `TauCeti.improperLaplace f s`: the limit of the truncated integrals.

## Main results

* `TauCeti.hasLaplace_iff_hasImproperLaplace_and_integrableOn`: the absolutely convergent transform
  is the improper transform together with absolute convergence.
* `TauCeti.hasImproperLaplace_ofReal_integral`, `TauCeti.improperLaplace_ofReal_eq_integral`: at a
  real point where the real Laplace integral `∫₀^∞ e^{-xt} f(t) dt` converges absolutely, the
  improper transform is that integral.
* `TauCeti.HasImproperLaplace.improperLaplace_eq`,
  `TauCeti.improperLaplace_of_not_improperLaplaceConvergent`: the value of `improperLaplace` where
  the integral converges, and `0` where it diverges.
* `MeasureTheory.LocallyIntegrableOn.hasImproperLaplace_of_ae_eq_zero_Ioi`: a locally integrable
  function vanishing almost everywhere on a half-line `(T, ∞)` has a Laplace integral converging
  at every `s`, to its truncation at `T`.
* `IntervalIntegrable.intervalIntegral_cexp_neg_mul_smul_eq_add`: the integration by parts that
  writes the truncated integral at `s` through `φ`.
* `TauCeti.HasImproperLaplace.exists_norm_intervalIntegral_le_mul_exp`: convergence at `s₀` with
  `Re s₀ > 0` bounds the primitive `∫₀^t f(u) du` by a constant times `e^{Re(s₀) t}`.
* `MeasureTheory.LocallyIntegrableOn.exists_hasLaplace_primitive`: the representation of the
  improper transform at `s` through the absolutely convergent transform of `φ - c` at `s - s₀`,
  when `‖φ(t) - c‖ ≤ C e^{σt}` and `Re (s - s₀) > σ`.
* `TauCeti.HasImproperLaplace.exists_hasLaplace_primitive`: the same when the improper integral
  converges at `s₀`, so that `φ` is bounded.
* `MeasureTheory.LocallyIntegrableOn.hasImproperLaplace_of_norm_intervalIntegral_sub_le`: if
  `‖∫₀^t f(u) du - c‖ ≤ C e^{ωt}` on `[0, ∞)`, the improper Laplace integral of `f` converges for
  `Re s > ω`.
* `TauCeti.HasImproperLaplace.norm_improperLaplace_sub_intervalIntegral_le`: the explicit bound
  `C (1 + R / δ) e^{-δT}` for the error of the truncation at `T`, where `δ ≤ Re (s - s₀)` and
  `‖s - s₀‖ ≤ R`.
* `TauCeti.HasImproperLaplace.exists_norm_intervalIntegral_sub_le_mul_exp`: convergence at `s₀` with
  `Re s₀ < 0` bounds `∫₀^t f(u) du - ∫₀^∞ f` by a constant times `e^{Re(s₀) t}`.
* `MeasureTheory.LocallyIntegrableOn.exists_hasLaplace_primitive_of_isBigO`: the representation
  through `φ` when `φ` is only `O(e^{σt})` as `t → ∞`.
* `TauCeti.ImproperLaplaceConvergent.of_re_lt`: convergence at `s₀` gives convergence at every `s`
  with `Re s > Re s₀`.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), §3, Theorem 3.4, p. 16.
* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser (2011), §1.4, Proposition 1.4.1, p. 28.
* Adapted from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), files
  `SFIT/Laplace/Basic/Defs.lean`, `SFIT/Laplace/Basic/Primitive.lean`,
  `SFIT/Laplace/Basic/Abscissa.lean` and, for functions vanishing on a half-line,
  `SFIT/Laplace/Analyticity.lean`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℝ → E} {s s₀ : ℂ} {F G : E}

/-! ### Truncated Laplace integrals of a locally integrable function -/

/-- If `f` is locally integrable on `[0, ∞)`, its Laplace integrand at any `s` is integrable on
`[0, T]` for every `T ≥ 0`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.intervalIntegrable_cexp_neg_mul_smul
    (hf : LocallyIntegrableOn f (Ici 0)) (s : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (-s * t) • f t) volume 0 T :=
  (intervalIntegrable_cexp_neg_mul_smul_iff s).mpr
    (hf.integrableOn_uIcc_of_Ici hT).intervalIntegrable

/-- If `f` is locally integrable on `[0, ∞)`, the truncated Laplace integral
`t ↦ ∫₀^t e^{-su} f(u) du` is continuous on `[0, ∞)`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.continuousOn_intervalIntegral_cexp_neg_mul_smul
    (hf : LocallyIntegrableOn f (Ici 0)) (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, cexp (-s * u) • f u) (Ici 0) := by
  have hint := hf.continuousOn_smul isClosed_Ici.isLocallyClosed
    (by fun_prop : ContinuousOn (fun u : ℝ ↦ cexp (-s * u)) (Ici 0))
  exact (continuous_halfLinePrimitive hint).continuousOn.congr fun _ ht ↦
    (halfLinePrimitive_eq_integral_of_nonneg ht).symm

/-! ### Definitions

The improper transform is defined for a complete codomain: in an incomplete space every
Bochner integral is `0` by convention, so the truncated integrals would converge trivially. -/

/-- `HasImproperLaplace f s F`: the Laplace integral `∫₀^∞ e^{-st} f(t) dt` converges as an
improper integral to `F`. That is, `f` is locally integrable on `[0, ∞)` and the truncated
integrals `∫₀^T e^{-st} f(t) dt` tend to `F` as `T → ∞`. -/
structure HasImproperLaplace [CompleteSpace E] (f : ℝ → E) (s : ℂ) (F : E) : Prop where
  /-- A function with a convergent improper Laplace integral is locally integrable on
  `[0, ∞)`. -/
  locallyIntegrableOn : LocallyIntegrableOn f (Ici 0)
  /-- The truncated Laplace integrals tend to the value of the improper transform. -/
  tendsto : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) atTop (𝓝 F)

attribute [grind →] HasImproperLaplace.locallyIntegrableOn HasImproperLaplace.tendsto

/-- The improper Laplace integral of `f` converges at `s`. -/
def ImproperLaplaceConvergent [CompleteSpace E] (f : ℝ → E) (s : ℂ) : Prop :=
  ∃ F : E, HasImproperLaplace f s F

open scoped Classical in
/-- The improper Laplace transform: the limit of the truncated integrals `∫₀^T e^{-st} f(t) dt` as
`T → ∞` where the improper integral converges, and `0` elsewhere. -/
def improperLaplace [CompleteSpace E] (f : ℝ → E) (s : ℂ) : E :=
  if ImproperLaplaceConvergent f s then limUnder atTop fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
    cexp (-s * t) • f t else 0

/-! ### Basic API -/

variable [CompleteSpace E]

/-- `HasImproperLaplace f s F` unfolds to local integrability of `f` on `[0, ∞)` and convergence of
the truncated integrals to `F`. -/
theorem hasImproperLaplace_iff :
    HasImproperLaplace f s F ↔ LocallyIntegrableOn f (Ici 0) ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) atTop (𝓝 F) :=
  ⟨fun h ↦ ⟨h.locallyIntegrableOn, h.tendsto⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- At `s = 0` the improper Laplace integral is the improper integral `∫₀^∞ f`: it converges to `F`
exactly when `f` is locally integrable on `[0, ∞)` and its primitive `∫₀^T f(t) dt` tends to `F`. -/
theorem hasImproperLaplace_zero_iff :
    HasImproperLaplace f 0 F ↔ LocallyIntegrableOn f (Ici 0) ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 F) := by
  simp [hasImproperLaplace_iff]

/-- The value of a convergent improper Laplace integral is unique. -/
@[grind →]
theorem HasImproperLaplace.unique (hF : HasImproperLaplace f s F)
    (hG : HasImproperLaplace f s G) : F = G :=
  tendsto_nhds_unique hF.tendsto hG.tendsto

/-- `ImproperLaplaceConvergent f s` unfolds to the existence of a value. -/
theorem improperLaplaceConvergent_iff :
    ImproperLaplaceConvergent f s ↔ ∃ F : E, HasImproperLaplace f s F :=
  Iff.rfl

/-- An improper Laplace integral with a value converges. -/
@[grind →]
theorem HasImproperLaplace.improperLaplaceConvergent (h : HasImproperLaplace f s F) :
    ImproperLaplaceConvergent f s :=
  ⟨F, h⟩

open scoped Classical in
/-- `improperLaplace f s` unfolds to the limit of the truncated integrals where the improper
integral converges, and `0` elsewhere. -/
theorem improperLaplace_def (f : ℝ → E) (s : ℂ) :
    improperLaplace f s = if ImproperLaplaceConvergent f s then
      limUnder atTop (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) else 0 := by
  rfl

/-- The value of `improperLaplace` at a point of convergence. -/
@[grind →]
theorem HasImproperLaplace.improperLaplace_eq (h : HasImproperLaplace f s F) :
    improperLaplace f s = F := by
  rw [improperLaplace_def, ite_eq_left ⟨F, h⟩]
  exact h.tendsto.limUnder_eq

/-- Where the improper Laplace integral diverges, `improperLaplace` is `0`. -/
@[simp]
theorem improperLaplace_of_not_improperLaplaceConvergent (h : ¬ ImproperLaplaceConvergent f s) :
    improperLaplace f s = 0 := by
  rw [improperLaplace_def, ite_eq_right h]

/-- Where the improper Laplace integral converges, `improperLaplace` is its value. -/
@[grind →]
theorem ImproperLaplaceConvergent.hasImproperLaplace (h : ImproperLaplaceConvergent f s) :
    HasImproperLaplace f s (improperLaplace f s) := by
  obtain ⟨F, hF⟩ := h
  rwa [hF.improperLaplace_eq]

/-! ### Change on a null set and linearity -/

/-- The improper Laplace transform depends only on the almost everywhere class of `f` on
`(0, ∞)`. -/
theorem HasImproperLaplace.congr_ae (hf : HasImproperLaplace f s F)
    (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) : HasImproperLaplace g s F := by
  refine ⟨hf.locallyIntegrableOn.congr (by rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]),
    hf.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hT]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hfg] with t ht
  rw [ht]

/-- Additivity of the improper Laplace transform. -/
@[to_fun]
theorem HasImproperLaplace.add (hf : HasImproperLaplace f s F) (hg : HasImproperLaplace g s G) :
    HasImproperLaplace (f + g) s (F + G) := by
  refine ⟨hf.locallyIntegrableOn.add hg.locallyIntegrableOn, (hf.tendsto.add hg.tendsto).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp only [Pi.add_apply, smul_add]
  exact (intervalIntegral.integral_add
    (hf.locallyIntegrableOn.intervalIntegrable_cexp_neg_mul_smul s hT)
    (hg.locallyIntegrableOn.intervalIntegrable_cexp_neg_mul_smul s hT)).symm

/-- Homogeneity of the improper Laplace transform, for scalars in any normed ring `R` acting
boundedly on `E` and commuting with the action of `ℂ`. -/
@[to_fun]
theorem HasImproperLaplace.const_smul {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    [SMulCommClass ℂ R E] (hf : HasImproperLaplace f s F) (c : R) :
    HasImproperLaplace (c • f) s (c • F) := by
  have := (ContinuousConstSMul.smulCommClass_real R E).symm
  refine ⟨fun x hx ↦ (hf.locallyIntegrableOn x hx).smul c, (hf.tendsto.const_smul c).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp only [Pi.smul_apply, smul_comm _ c]
  exact ((hf.locallyIntegrableOn.intervalIntegrable_cexp_neg_mul_smul s hT).integral_smul c).symm

/-- The improper Laplace transform of `-f`. -/
@[to_fun]
theorem HasImproperLaplace.neg (hf : HasImproperLaplace f s F) :
    HasImproperLaplace (-f) s (-F) := by
  simpa only [neg_one_smul] using hf.const_smul (-1 : ℂ)

/-- The improper Laplace transform of a difference. -/
@[to_fun]
theorem HasImproperLaplace.sub (hf : HasImproperLaplace f s F) (hg : HasImproperLaplace g s G) :
    HasImproperLaplace (f - g) s (F - G) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-! ### Functions vanishing on a half-line -/

/-- If `f` is locally integrable on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)`, then its
improper Laplace integral converges at every `s`, to the truncated integral
`∫₀^T e^{-st} f(t) dt`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.hasImproperLaplace_of_ae_eq_zero_Ioi
    (hf : LocallyIntegrableOn f (Ici 0)) {T : ℝ} (hfT : ∀ᵐ t ∂volume.restrict (Ioi T), f t = 0)
    (s : ℂ) : HasImproperLaplace f s (∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) := by
  -- the integrand vanishes almost everywhere on every interval to the right of `T`
  have hzero {a b : ℝ} (ha : T ≤ a) (hb : T ≤ b) :
      ∫ t in a..b, cexp (-s * t) • f t = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hsub : Ι a b ⊆ Ioi T := fun t ht ↦ lt_of_le_of_lt (le_min ha hb) ht.1
    filter_upwards [ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub hfT)]
      with t ht ht'
    rw [ht ht', smul_zero]
  have hT₀ : ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t =
      ∫ t in (0 : ℝ)..max T 0, cexp (-s * t) • f t := by
    rcases le_total 0 T with hT | hT
    · rw [max_eq_left hT]
    · rw [max_eq_right hT, intervalIntegral.integral_same, intervalIntegral.integral_symm,
        hzero le_rfl hT, neg_zero]
  refine ⟨hf, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (max T 0)] with T' hT'
  have h₀ : 0 ≤ max T 0 := le_max_right T 0
  rw [hT₀, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_cexp_neg_mul_smul s h₀)
    ((hf.intervalIntegrable_cexp_neg_mul_smul s (h₀.trans hT')).mono_set
      (uIcc_subset_uIcc (mem_uIcc_of_le h₀ hT') right_mem_uIcc)),
    hzero (le_max_left T 0) ((le_max_left T 0).trans hT'), add_zero]

/-! ### Comparison with the absolutely convergent transform -/

/-- An absolutely convergent Laplace transform is an improper one, with the same value. -/
@[grind ←]
theorem HasLaplace.hasImproperLaplace (h : HasLaplace f s F) : HasImproperLaplace f s F := by
  refine ⟨?_, h.integral_eq ▸ intervalIntegral_tendsto_integral_Ioi 0 h.integrable tendsto_id⟩
  apply locallyIntegrableOn_of_integrableOn_exp_neg_mul_smul (p := s.re)
  simpa only [← ofReal_neg, ← ofReal_mul, ← ofReal_exp, coe_smul, neg_mul] using
    h.integrableOn_of_re_le (s := (s.re : ℂ)) (by simp)

/-- **The absolutely convergent transform and the improper transform.** `HasLaplace f s F` holds
exactly when the improper Laplace integral of `f` at `s` converges to `F` and the integrand
`t ↦ e^{-st} f(t)` is integrable on `(0, ∞)`. -/
theorem hasLaplace_iff_hasImproperLaplace_and_integrableOn :
    HasLaplace f s F ↔
      HasImproperLaplace f s F ∧ IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • f t) (Ioi 0) := by
  refine ⟨fun h ↦ ⟨h.hasImproperLaplace, h.integrable⟩, fun ⟨h, hint⟩ ↦ ?_⟩
  exact h.unique hint.hasLaplace.hasImproperLaplace ▸ hint.hasLaplace

/-- At a real point `x` where `t ↦ e^{-xt} f(t)` is integrable on `(0, ∞)`, the improper Laplace
integral of `f` converges to the Lebesgue integral `∫₀^∞ e^{-xt} f(t) dt`. -/
theorem hasImproperLaplace_ofReal_integral {x : ℝ}
    (hi : IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0)) :
    HasImproperLaplace f x (∫ t in Ioi 0, Real.exp (-(x * t)) • f t) := by
  have hreal (t : ℝ) : cexp (-(x : ℂ) * t) • f t = Real.exp (-(x * t)) • f t := by
    rw [← ofReal_neg, ← ofReal_mul, ← ofReal_exp, coe_smul, neg_mul]
  have hi' : IntegrableOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t) • f t) (Ioi 0) := by
    simpa only [hreal] using hi
  simpa only [hreal] using hi'.hasLaplace.hasImproperLaplace

/-- At a real point `x` where `t ↦ e^{-xt} f(t)` is integrable on `(0, ∞)`, the improper Laplace
transform of `f` is the Lebesgue integral `∫₀^∞ e^{-xt} f(t) dt`. -/
theorem improperLaplace_ofReal_eq_integral {x : ℝ}
    (hi : IntegrableOn (fun t ↦ Real.exp (-(x * t)) • f t) (Ioi 0)) :
    improperLaplace f x = ∫ t in Ioi 0, Real.exp (-(x * t)) • f t :=
  (hasImproperLaplace_ofReal_integral hi).improperLaplace_eq

/-- For a real function that is nonnegative almost everywhere on `(0, ∞)`, convergence of the
improper Laplace integral at a real point is absolute convergence. -/
theorem ImproperLaplaceConvergent.integrableOn_of_nonneg {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) {x : ℝ}
    (h : ImproperLaplaceConvergent (fun t : ℝ ↦ (f t : ℂ)) x) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t) • (f t : ℂ)) (Ioi 0) := by
  obtain ⟨F, hF⟩ := improperLaplaceConvergent_iff.mp h
  have hreal (t : ℝ) : cexp (-(x : ℂ) * t) • (f t : ℂ) = ((Real.exp (-x * t) * f t : ℝ) : ℂ) := by
    simp
  have hloc := hF.locallyIntegrableOn.continuousOn_smul isClosed_Ici.isLocallyClosed
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t)) (Ici 0))
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto ‖F‖ 0
    (fun T ↦ hloc.integrableOn_Ioc_of_Ici T) tendsto_id (hF.tendsto.norm.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ Real.exp (-x * t) * f t :=
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hf).mono fun t ht ↦
      mul_nonneg (Real.exp_nonneg _) ht
  simp only [hreal, intervalIntegral.integral_ofReal, norm_real]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    Real.norm_of_nonneg (integral_nonneg_of_ae hnonneg)]
  exact integral_congr_ae (hnonneg.mono fun t ht ↦ (Real.norm_of_nonneg ht).symm)

/-! ### The representation through the primitive -/

/-- If the improper Laplace integral of `f` converges at `s₀`, its primitive
`t ↦ ∫₀^t e^{-s₀u} f(u) du` is bounded on `[0, ∞)`. -/
theorem HasImproperLaplace.exists_norm_primitive_le (h : HasImproperLaplace f s₀ F) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u‖ ≤ C :=
  (h.locallyIntegrableOn.continuousOn_intervalIntegral_cexp_neg_mul_smul
    s₀).exists_forall_ge_norm_le_of_tendsto h.tendsto

/-- **Integration by parts against the primitive.** If `T ≥ 0`, `f` is integrable on `[0, T]` and
`φ(t) = ∫₀^t e^{-s₀u} f(u) du`, then for all `s, s₀ : ℂ`,
`∫₀^T e^{-st} f(t) dt = e^{-(s-s₀)T} φ(T) + (s - s₀) ∫₀^T e^{-(s-s₀)t} φ(t) dt`. -/
theorem _root_.IntervalIntegrable.intervalIntegral_cexp_neg_mul_smul_eq_add {T : ℝ}
    (hf : IntervalIntegrable f volume 0 T) (s s₀ : ℂ) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t =
      cexp (-(s - s₀) * T) • (∫ u in (0 : ℝ)..T, cexp (-s₀ * u) • f u) +
        (s - s₀) • ∫ t in (0 : ℝ)..T,
          cexp (-(s - s₀) * t) • ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u := by
  set φ : ℝ → E := fun t ↦ ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u
  have hparts := intervalIntegral_cexp_neg_mul_smul_of_eq_add_intervalIntegral (f := φ) (s - s₀) hT
    ((intervalIntegrable_cexp_neg_mul_smul_iff s₀).mpr hf) fun t _ ↦ by simp [φ]
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  rw [hφ0, sub_zero] at hparts
  rw [← hparts]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hexp_add : -(s - s₀) * t + -s₀ * t = -s * t := by ring
  simp only [smul_smul, ← Complex.exp_add, hexp_add]

/-- If the improper Laplace integral of `f` converges at `s₀` with `Re s₀ > 0`, then the primitive
`t ↦ ∫₀^t f(u) du` is at most a constant times `e^{Re(s₀) t}` on `[0, ∞)`. -/
theorem HasImproperLaplace.exists_norm_intervalIntegral_le_mul_exp
    (h : HasImproperLaplace f s₀ F) (hs₀ : 0 < s₀.re) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖∫ u in (0 : ℝ)..t, f u‖ ≤ C * Real.exp (s₀.re * t) := by
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  refine ⟨C + ‖s₀‖ * (C / s₀.re), fun t ht ↦ ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  have hexp (u : ℝ) : ‖Complex.exp (-(0 - s₀) * u)‖ = Real.exp (s₀.re * u) := by
    simp [Complex.norm_exp]
  have hparts := (h.locallyIntegrableOn.integrableOn_uIcc_of_Ici ht).intervalIntegrable
    |>.intervalIntegral_cexp_neg_mul_smul_eq_add 0 s₀ ht
  have hint : ‖∫ u in (0 : ℝ)..t, Complex.exp (-(0 - s₀) * u) •
      ∫ v in (0 : ℝ)..u, Complex.exp (-s₀ * v) • f v‖ ≤ C / s₀.re * Real.exp (s₀.re * t) := by
    calc _ ≤ ∫ u in (0 : ℝ)..t, C * Real.exp (s₀.re * u) :=
          intervalIntegral.norm_integral_le_of_norm_le ht
            (ae_of_all _ fun u hu ↦ by
              rw [norm_smul, hexp, mul_comm]
              gcongr
              exact hC u hu.1.le)
            ((by fun_prop : Continuous fun u ↦ C * Real.exp (s₀.re * u)).intervalIntegrable _ _)
      _ = C / s₀.re * (Real.exp (s₀.re * t) - 1) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_mul hs₀.ne', mul_zero,
            Real.exp_zero]
          ring
      _ ≤ _ := by gcongr; linarith
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_smul] at hparts
  rw [hparts]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hexp, zero_sub, norm_neg, add_mul, mul_assoc ‖s₀‖, mul_comm C]
  rw [zero_sub] at hint
  gcongr
  exact hC t ht

/-- **The fundamental representation, under a growth bound.** If `f` is locally integrable on
`[0, ∞)` and its primitive `φ(t) = ∫₀^t e^{-s₀u} f(u) du` satisfies `‖φ(t) - c‖ ≤ C e^{σt}` for
`t ≥ 0`, then for `Re (s - s₀) > σ` the Laplace transform of `φ - c` converges absolutely at
`s - s₀`, the improper Laplace integral of `f` converges at `s`, and
`𝓛f(s) = c + (s - s₀) 𝓛(φ - c)(s - s₀)`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.exists_hasLaplace_primitive
    (hf : LocallyIntegrableOn f (Ici 0)) {c : E} {C σ : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t →
      ‖(∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u) - c‖ ≤ C * Real.exp (σ * t))
    (hs : σ < (s - s₀).re) :
    ∃ G : E,
      HasLaplace (fun t : ℝ ↦ (∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u) - c) (s - s₀) G ∧
        HasImproperLaplace f s (c + (s - s₀) • G) := by
  set ψ : ℝ → E := fun t ↦ (∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u) - c
  have hψ : HasLaplace ψ (s - s₀) _ := (integrable_cexp_neg_mul_smul_of_norm_le_mul_exp
    ((((hf.continuousOn_intervalIntegral_cexp_neg_mul_smul s₀).sub continuousOn_const).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hC t (le_of_lt ht)) hs).hasLaplace
  refine ⟨_, hψ, hf, ?_⟩
  -- the boundary term `e^{-(s-s₀)T} ψ(T)` is at most `C e^{-(Re (s-s₀) - σ)T}`, so it tends to `0`
  have hbdry : Tendsto (fun T : ℝ ↦ cexp (-(s - s₀) * T) • ψ T) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ ↦ C * Real.exp (-((s - s₀).re - σ) * T)) atTop (𝓝 0) := by
      simpa only [neg_mul] using Real.tendsto_const_mul_exp_neg_mul_atTop C (sub_pos.mpr hs)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact norm_cexp_neg_mul_smul_le_mul_exp (hC T hT)
  have hlim := (hbdry.add (hψ.hasImproperLaplace.tendsto.const_smul (s - s₀))).const_add c
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  -- integrate by parts against `ψ = φ - c`, whose value at `0` is `-c`
  have hparts := intervalIntegral_cexp_neg_mul_smul_of_eq_add_intervalIntegral (f := ψ) (s - s₀) hT
    ((intervalIntegrable_cexp_neg_mul_smul_iff s₀).mpr
      (hf.integrableOn_uIcc_of_Ici hT).intervalIntegrable) fun t _ ↦ by
        simp only [ψ, intervalIntegral.integral_same, zero_sub]
        abel
  have hψ0 : ψ 0 = -c := by simp [ψ]
  rw [hψ0, sub_neg_eq_add] at hparts
  have hexp : ∫ t in (0 : ℝ)..T, cexp (-(s - s₀) * t) • cexp (-s₀ * t) • f t =
      ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp_add : -(s - s₀) * t + -s₀ * t = -s * t := by ring
    simp only [smul_smul, ← Complex.exp_add, hexp_add]
  rw [← hexp, hparts]
  abel

/-- **Convergence from the growth of the primitive.** Let `f` be locally integrable on `[0, ∞)`
and `‖Φ(t) - c‖ ≤ C e^{ωt}` for `t ≥ 0`, where `Φ(t) = ∫₀^t f(u) du`. Then for `Re s > ω` the
improper Laplace integral of `f` converges at `s`, to `c + s ∫₀^∞ e^{-st} (Φ(t) - c) dt`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.hasImproperLaplace_of_norm_intervalIntegral_sub_le
    (hf : LocallyIntegrableOn f (Ici 0)) {c : E} {C ω : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → ‖(∫ u in (0 : ℝ)..t, f u) - c‖ ≤ C * Real.exp (ω * t))
    (hs : ω < s.re) :
    HasImproperLaplace f s
      (c + s • ∫ t : ℝ in Ioi 0, cexp (-s * t) • ((∫ u in (0 : ℝ)..t, f u) - c)) := by
  obtain ⟨G, hG, hF⟩ := hf.exists_hasLaplace_primitive (s₀ := 0) (s := s)
    (by simpa only [neg_zero, zero_mul, Complex.exp_zero, one_smul] using hC)
    (by simpa only [sub_zero] using hs)
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_smul, sub_zero] at hG hF
  rwa [hG.integral_eq]

/-- **The fundamental representation.** If the improper Laplace integral of `f` converges at `s₀`
and `φ(t) = ∫₀^t e^{-s₀u} f(u) du`, then for `Re s > Re s₀` the Laplace transform of `φ` converges
absolutely at `s - s₀`, the improper Laplace integral of `f` converges at `s`, and
`𝓛f(s) = (s - s₀) 𝓛φ(s - s₀)`. -/
theorem HasImproperLaplace.exists_hasLaplace_primitive (h : HasImproperLaplace f s₀ F)
    (hs : s₀.re < s.re) :
    ∃ G : E, HasLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u) (s - s₀) G ∧
      HasImproperLaplace f s ((s - s₀) • G) := by
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  simpa only [sub_zero, zero_add] using h.locallyIntegrableOn.exists_hasLaplace_primitive (c := 0)
    (σ := 0) (fun t ht ↦ by simpa using hC t ht) (by simpa using hs)

/-- **The error of a truncated transform.** If the improper Laplace integral of `f`
converges at `s₀`, its primitive `t ↦ ∫₀^t e^{-s₀u} f(u) du` is bounded by `C` on `[0, ∞)`,
`δ ≤ Re (s - s₀)` with `0 < δ`, and `‖s - s₀‖ ≤ R`, then the truncation at `T ≥ 0` differs from
the transform at `s` by at most `C (1 + R / δ) e^{-δT}`. -/
theorem HasImproperLaplace.norm_improperLaplace_sub_intervalIntegral_le
    (h : HasImproperLaplace f s₀ F) {C δ R : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → ‖∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u‖ ≤ C) (hδ : 0 < δ)
    (hs : s₀.re + δ ≤ s.re) (hR : ‖s - s₀‖ ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    ‖improperLaplace f s - ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t‖ ≤
      C * (1 + R / δ) * Real.exp (-δ * T) := by
  set φ : ℝ → E := fun t ↦ ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hre : δ ≤ (s - s₀).re := by rw [sub_re]; linarith
  obtain ⟨G, hG, hF⟩ := h.exists_hasLaplace_primitive (by linarith : s₀.re < s.re)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi T), ‖φ t‖ ≤ C * Real.exp (0 * t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact hC t (hT.trans (le_of_lt ht))
  -- the tail `G - ∫₀^T e^{-(s-s₀)t} φ(t) dt` of the absolutely convergent transform of `φ`
  have htail : G - ∫ t in (0 : ℝ)..T, cexp (-(s - s₀) * t) • φ t =
      ∫ t in Ioi T, cexp (-(s - s₀) * t) • φ t := by
    rw [← hG.integral_eq, ← intervalIntegral.integral_interval_add_Ioi hG.integrable
      (IntegrableOn.mono_set hG.integrable (Ioi_subset_Ioi hT)), add_sub_cancel_left]
  have htail_le := norm_integral_cexp_neg_mul_smul_le_of_norm_le_mul_exp hb (by linarith)
  have hbdry : ‖cexp (-(s - s₀) * T) • φ T‖ ≤ C * Real.exp (-((s - s₀).re - 0) * T) :=
    norm_cexp_neg_mul_smul_le_mul_exp (by rw [zero_mul, Real.exp_zero, mul_one]; exact hC T hT)
  rw [sub_zero] at htail_le hbdry
  have hexp : Real.exp (-(s - s₀).re * T) ≤ Real.exp (-δ * T) := by gcongr
  rw [hF.improperLaplace_eq, (h.locallyIntegrableOn.integrableOn_uIcc_of_Ici hT).intervalIntegrable
    |>.intervalIntegral_cexp_neg_mul_smul_eq_add s s₀ hT]
  calc ‖(s - s₀) • G - (cexp (-(s - s₀) * T) • φ T +
          (s - s₀) • ∫ t in (0 : ℝ)..T, cexp (-(s - s₀) * t) • φ t)‖
      = ‖(s - s₀) • (∫ t in Ioi T, cexp (-(s - s₀) * t) • φ t) - cexp (-(s - s₀) * T) • φ T‖ := by
        rw [← htail, smul_sub]
        congr 1
        abel
    _ ≤ ‖s - s₀‖ * (C * Real.exp (-(s - s₀).re * T) / (s - s₀).re) +
          C * Real.exp (-(s - s₀).re * T) := by
        refine norm_sub_le_of_le ?_ hbdry
        rw [norm_smul]
        gcongr
    _ ≤ R * (C * Real.exp (-δ * T) / δ) + C * Real.exp (-δ * T) := by
        gcongr
        exact div_nonneg (by positivity) (hδ.trans_le hre).le
    _ = C * (1 + R / δ) * Real.exp (-δ * T) := by
        field_simp
        ring

/-- If the improper Laplace integral of `f` converges at `s₀` with `Re s₀ < 0`, then the primitive
`Φ(t) = ∫₀^t f(u) du` tends to `∫₀^∞ f = improperLaplace f 0`, and the difference is at most a
constant times `e^{Re(s₀) t}` on `[0, ∞)`. -/
theorem HasImproperLaplace.exists_norm_intervalIntegral_sub_le_mul_exp
    (h : HasImproperLaplace f s₀ F) (hs₀ : s₀.re < 0) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖(∫ u in (0 : ℝ)..t, f u) - improperLaplace f 0‖ ≤ C * Real.exp (s₀.re * t) := by
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  refine ⟨C * (1 + ‖s₀‖ / -s₀.re), fun t ht ↦ ?_⟩
  have hle := h.norm_improperLaplace_sub_intervalIntegral_le hC (neg_pos.mpr hs₀) (s := 0)
    (R := ‖s₀‖) (by simp) (by simp) ht
  rw [norm_sub_rev]
  simpa using hle

/-- **Convergence under a growth bound on the primitive.** If `f` is locally integrable on
`[0, ∞)` and its primitive `φ(t) = ∫₀^t e^{-s₀u} f(u) du` is `O(e^{σt})` as `t → ∞`, then for
`Re (s - s₀) > σ` the Laplace transform of `φ` converges absolutely at `s - s₀`, the improper
Laplace integral of `f` converges at `s`, and `𝓛f(s) = (s - s₀) 𝓛φ(s - s₀)`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.exists_hasLaplace_primitive_of_isBigO
    (hf : LocallyIntegrableOn f (Ici 0)) {σ : ℝ}
    (hφ : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u) =O[atTop]
      fun t ↦ Real.exp (σ * t))
    (hs : σ < (s - s₀).re) :
    ∃ G : E, HasLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u) (s - s₀) G ∧
      HasImproperLaplace f s ((s - s₀) • G) := by
  -- the continuous primitive is `O(e^{σt})` on all of `[0, ∞)`, not just eventually
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_principal.mp
    (hφ.isBigO_principal_Ici_of_continuousOn (a := 0)
      (hf.continuousOn_intervalIntegral_cexp_neg_mul_smul s₀) (by fun_prop)
      fun t _ ↦ norm_ne_zero_iff.mpr (Real.exp_pos _).ne')
  simpa only [sub_zero, zero_add] using hf.exists_hasLaplace_primitive (c := 0) (C := C)
    (fun t ht ↦ by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hC t ht) hs

/-- **Convergence persists to the right**: if the improper Laplace integral of `f` converges at
`s₀`, it converges at every `s` with `Re s > Re s₀`. -/
theorem ImproperLaplaceConvergent.of_re_lt (h : ImproperLaplaceConvergent f s₀)
    (hs : s₀.re < s.re) : ImproperLaplaceConvergent f s := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, -, hG⟩ := hF.exists_hasLaplace_primitive hs
  exact hG.improperLaplaceConvergent

end TauCeti
