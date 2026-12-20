/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Exp.Complex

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
* `TauCeti.HasImproperLaplace.improperLaplace_eq`,
  `TauCeti.improperLaplace_of_not_improperLaplaceConvergent`: the value of `improperLaplace` where
  the integral converges, and `0` where it diverges.
* `TauCeti.HasImproperLaplace.exists_hasLaplace_primitive`: the representation of the improper
  transform at `s` through the absolutely convergent transform of `φ` at `s - s₀`.
* `TauCeti.ImproperLaplaceConvergent.of_re_lt`: convergence at `s₀` gives convergence at every `s`
  with `Re s > Re s₀`.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), §3, Theorem 3.4, p. 16.
* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser (2011), §1.4, Proposition 1.4.1, p. 28.
* Adapted from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), files
  `SFIT/Laplace/Basic/Defs.lean` and `SFIT/Laplace/Basic/Primitive.lean`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℝ → E} {s s₀ : ℂ} {F G : E}

/-! ### Truncated Laplace integrals of a locally integrable function -/

/-- If `f` is locally integrable on `[0, ∞)`, its Laplace integrand at any `s` is integrable on
`[0, T]` for every `T ≥ 0`. -/
theorem intervalIntegrable_cexp_neg_mul_smul_of_locallyIntegrableOn
    (hf : LocallyIntegrableOn f (Ici 0)) (s : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (-s * t) • f t) volume 0 T :=
  (intervalIntegrable_cexp_neg_mul_smul_iff s).mpr
    (hf.integrableOn_uIcc_of_Ici hT).intervalIntegrable

/-- If `f` is locally integrable on `[0, ∞)`, the truncated Laplace integral
`t ↦ ∫₀^t e^{-su} f(u) du` is continuous on `[0, ∞)`. -/
theorem continuousOn_intervalIntegral_cexp_neg_mul_smul (hf : LocallyIntegrableOn f (Ici 0))
    (s : ℂ) : ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, cexp (-s * u) • f u) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  have hT : (0 : ℝ) ≤ t + 1 := by linarith
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_cexp_neg_mul_smul_of_locallyIntegrableOn hf s hT) left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  refine (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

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
theorem HasImproperLaplace.add (hf : HasImproperLaplace f s F) (hg : HasImproperLaplace g s G) :
    HasImproperLaplace (f + g) s (F + G) := by
  refine ⟨hf.locallyIntegrableOn.add hg.locallyIntegrableOn, (hf.tendsto.add hg.tendsto).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp only [Pi.add_apply, smul_add]
  exact (intervalIntegral.integral_add
    (intervalIntegrable_cexp_neg_mul_smul_of_locallyIntegrableOn hf.locallyIntegrableOn s hT)
    (intervalIntegrable_cexp_neg_mul_smul_of_locallyIntegrableOn hg.locallyIntegrableOn s hT)).symm

/-- Homogeneity of the improper Laplace transform, for scalars in any normed ring `R` acting
boundedly on `E` and commuting with the action of `ℂ`. -/
theorem HasImproperLaplace.const_smul {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    [SMulCommClass ℂ R E] (hf : HasImproperLaplace f s F) (c : R) :
    HasImproperLaplace (c • f) s (c • F) := by
  have : SMulCommClass ℝ R E := ⟨fun r c x ↦
    (map_real_smul (DistribSMul.toAddMonoidHom E c) (continuous_const_smul c) r x).symm⟩
  refine ⟨fun x hx ↦ (hf.locallyIntegrableOn x hx).smul c, (hf.tendsto.const_smul c).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (intervalIntegrable_cexp_neg_mul_smul_of_locallyIntegrableOn hf.locallyIntegrableOn s hT)
  simp only [intervalIntegral.integral_of_le hT, Pi.smul_apply, smul_comm _ c]
  exact (hint.integral_smul c).symm

/-- The improper Laplace transform of `-f`. -/
theorem HasImproperLaplace.neg (hf : HasImproperLaplace f s F) :
    HasImproperLaplace (-f) s (-F) := by
  simpa only [neg_one_smul] using hf.const_smul (-1 : ℂ)

/-- The improper Laplace transform of a difference. -/
theorem HasImproperLaplace.sub (hf : HasImproperLaplace f s F) (hg : HasImproperLaplace g s G) :
    HasImproperLaplace (f - g) s (F - G) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-! ### Comparison with the absolutely convergent transform -/

/-- An absolutely convergent Laplace transform is an improper one, with the same value. -/
@[grind ←]
theorem HasLaplace.hasImproperLaplace (h : HasLaplace f s F) : HasImproperLaplace f s F := by
  refine ⟨?_, h.integral_eq ▸ intervalIntegral_tendsto_integral_Ioi 0 h.integrable tendsto_id⟩
  refine (((integrableOn_Ici_iff_integrableOn_Ioi).mpr h.integrable).locallyIntegrableOn
    |>.continuousOn_smul isClosed_Ici.isLocallyClosed
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ cexp (s * t)) (Ici 0))).congr
    (.of_forall fun t ↦ ?_)
  simp [smul_smul, ← Complex.exp_add]

/-- **The absolutely convergent transform and the improper transform.** `HasLaplace f s F` holds
exactly when the improper Laplace integral of `f` at `s` converges to `F` and the integrand
`t ↦ e^{-st} f(t)` is integrable on `(0, ∞)`. -/
theorem hasLaplace_iff_hasImproperLaplace_and_integrableOn :
    HasLaplace f s F ↔
      HasImproperLaplace f s F ∧ IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • f t) (Ioi 0) := by
  refine ⟨fun h ↦ ⟨h.hasImproperLaplace, h.integrable⟩, fun ⟨h, hint⟩ ↦ ?_⟩
  exact h.unique hint.hasLaplace.hasImproperLaplace ▸ hint.hasLaplace

/-! ### The representation through the primitive -/

/-- If the improper Laplace integral of `f` converges at `s₀`, its primitive
`t ↦ ∫₀^t e^{-s₀u} f(u) du` is bounded on `[0, ∞)`. -/
theorem HasImproperLaplace.exists_norm_primitive_le (h : HasImproperLaplace f s₀ F) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u‖ ≤ C := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (h.tendsto.norm.eventually (eventually_le_nhds (lt_add_one ‖F‖)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_intervalIntegral_cexp_neg_mul_smul h.locallyIntegrableOn s₀).mono
      (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
  refine ⟨max C (‖F‖ + 1), fun t ht ↦ ?_⟩
  rcases le_total t T with htT | htT
  · exact (hC t ⟨ht, htT⟩).trans (le_max_left _ _)
  · exact (hT t htT).trans (le_max_right _ _)

/-- **The fundamental representation.** If the improper Laplace integral of `f` converges at `s₀`
and `φ(t) = ∫₀^t e^{-s₀u} f(u) du`, then for `Re s > Re s₀` the Laplace transform of `φ` converges
absolutely at `s - s₀`, the improper Laplace integral of `f` converges at `s`, and
`𝓛f(s) = (s - s₀) 𝓛φ(s - s₀)`. -/
theorem HasImproperLaplace.exists_hasLaplace_primitive (h : HasImproperLaplace f s₀ F)
    (hs : s₀.re < s.re) :
    ∃ G : E, HasLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u) (s - s₀) G ∧
      HasImproperLaplace f s ((s - s₀) • G) := by
  set φ : ℝ → E := fun t ↦ ∫ u in (0 : ℝ)..t, cexp (-s₀ * u) • f u
  have hz : 0 < (s - s₀).re := by simpa using hs
  obtain ⟨C, hC⟩ := h.exists_norm_primitive_le
  have hφ : HasLaplace φ (s - s₀) _ := (integrable_cexp_neg_mul_smul_of_norm_le_mul_exp
    (((continuousOn_intervalIntegral_cexp_neg_mul_smul h.locallyIntegrableOn s₀).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      simpa using hC t (le_of_lt ht)) hz).hasLaplace
  refine ⟨_, hφ, h.locallyIntegrableOn, ?_⟩
  -- the boundary term `e^{-(s-s₀)T} φ(T)` tends to `0`
  have hexp : Tendsto (fun T : ℝ ↦ cexp (-(s - s₀) * T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp, re_mul_ofReal, neg_re]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))
  have hlim := (hexp.smul h.tendsto).add (hφ.hasImproperLaplace.tendsto.const_smul (s - s₀))
  rw [zero_smul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hparts := intervalIntegral_cexp_neg_mul_smul_of_eq_add_intervalIntegral (f := φ) (s - s₀) hT
    (intervalIntegrable_cexp_neg_mul_smul_of_locallyIntegrableOn h.locallyIntegrableOn s₀ hT)
    fun t _ ↦ by simp [φ]
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  rw [hφ0, sub_zero] at hparts
  rw [← hparts]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hexp_add : -(s - s₀) * t + -s₀ * t = -s * t := by ring
  simp only [smul_smul, ← Complex.exp_add, hexp_add]

/-- **Convergence persists to the right**: if the improper Laplace integral of `f` converges at
`s₀`, it converges at every `s` with `Re s > Re s₀`. -/
theorem ImproperLaplaceConvergent.of_re_lt (h : ImproperLaplaceConvergent f s₀)
    (hs : s₀.re < s.re) : ImproperLaplaceConvergent f s := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, -, hG⟩ := hF.exists_hasLaplace_primitive hs
  exact hG.improperLaplaceConvergent

end TauCeti
