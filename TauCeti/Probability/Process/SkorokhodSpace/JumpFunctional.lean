/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Process.SkorokhodSpace.MaxJump
public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.Probability.Process.SkorokhodSpace.Extrema

/-!
# The jump functional and continuous limits of càdlàg paths

The jump functional of Ethier and Kurtz, `J x = ∫₀^∞ e⁻ᵘ min (x.maxJump u) 1 du`, gathers the
largest jumps of a càdlàg path `x` on all bounded intervals into one number in `[0, 1]`, which
vanishes exactly when `x` is continuous. Unlike the largest jump on a fixed interval, it is
J1-continuous at every path. It therefore detects whether a limit in law has continuous paths: this
happens exactly when the jump functionals of the approximating random paths tend to `0` in law.

If the limit has almost surely continuous paths, convergence in law passes through every Borel
functional that is continuous for locally uniform convergence at the continuous paths, such as an
evaluation, even if it is not J1-continuous elsewhere.

## Main declarations

* `TauCeti.Cadlag.jumpFunctional`: the jump functional, with the comparisons
  `TauCeti.Cadlag.jumpFunctional_le_maxJump_add_exp_neg` and
  `TauCeti.Cadlag.exp_neg_mul_min_maxJump_le_jumpFunctional` with the largest jump on a bounded
  interval.
* `TauCeti.Cadlag.jumpFunctional_eq_zero_iff`: it vanishes exactly at the continuous paths.
* `TauCeti.Cadlag.continuous_jumpFunctional`: it is J1-continuous.
* `MeasureTheory.TendstoInDistribution.ae_continuous_iff_tendstoInDistribution_jumpFunctional`: a
  limit in law has almost surely continuous paths exactly when the jump functionals tend to `0` in
  law.
* `MeasureTheory.TendstoInDistribution.cadlag_comp_of_ae_continuous`: the mapping theorem for
  functionals continuous for locally uniform convergence at the continuous paths.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, §10, (10.1)–(10.2), and Theorem 10.2, pp. 147–148.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

section JumpFunctional

variable {E : Type*} [PseudoMetricSpace E]

/-- The jump functional `∫₀^∞ e⁻ᵘ min (x.maxJump u) 1 du` of a càdlàg path `x`. -/
noncomputable def jumpFunctional (x : Cadlag E) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-u) * min (x.maxJump u.toNNReal) 1

/-- The jump functional is the discounted integral of the truncated largest jumps. -/
theorem jumpFunctional_def (x : Cadlag E) :
    x.jumpFunctional = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * min (x.maxJump u.toNNReal) 1 := (rfl)

/-- The integrand of the jump functional is nonnegative. -/
private theorem integrand_nonneg (x : Cadlag E) (u : ℝ) :
    0 ≤ Real.exp (-u) * min (x.maxJump u.toNNReal) 1 :=
  mul_nonneg (Real.exp_pos _).le (le_min (x.maxJump_nonneg _) zero_le_one)

/-- The integrand of the jump functional is at most `e⁻ᵘ`. -/
private theorem integrand_le (x : Cadlag E) (u : ℝ) :
    Real.exp (-u) * min (x.maxJump u.toNNReal) 1 ≤ Real.exp (-u) :=
  mul_le_of_le_one_right (Real.exp_pos _).le (min_le_right _ _)

/-- The integrand of the jump functional is measurable. -/
private theorem measurable_integrand (x : Cadlag E) :
    Measurable fun u : ℝ ↦ Real.exp (-u) * min (x.maxJump u.toNNReal) 1 := by
  have := x.monotone_maxJump.measurable
  fun_prop

/-- The integrand of the jump functional is integrable on the half-line. -/
private theorem integrableOn_integrand (x : Cadlag E) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * min (x.maxJump u.toNNReal) 1) (Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).mono' x.measurable_integrand.aestronglyMeasurable <|
    .of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (x.integrand_nonneg u)]
      exact x.integrand_le u

/-- The jump functional is nonnegative. -/
@[simp] theorem jumpFunctional_nonneg (x : Cadlag E) : 0 ≤ x.jumpFunctional := by
  rw [jumpFunctional_def]
  exact integral_nonneg x.integrand_nonneg

/-- The jump functional is at most `1`. -/
@[simp] theorem jumpFunctional_le_one (x : Cadlag E) : x.jumpFunctional ≤ 1 := by
  rw [jumpFunctional_def]
  exact (setIntegral_mono x.integrableOn_integrand (integrableOn_exp_neg_Ioi 0)
    x.integrand_le).trans_eq integral_exp_neg_Ioi_zero

/-- The jump functional is at most the largest jump on `[0, T]` plus `e⁻ᵀ`, for every `T`. -/
theorem jumpFunctional_le_maxJump_add_exp_neg (x : Cadlag E) (T : ℝ≥0) :
    x.jumpFunctional ≤ x.maxJump T + Real.exp (-T) := by
  have hint := x.integrableOn_integrand
  have hexp := integrableOn_exp_neg_Ioi 0
  rw [jumpFunctional_def, ← Ioc_union_Ioi_eq_Ioi T.coe_nonneg,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi T.coe_nonneg))]
  refine add_le_add ?_ ?_
  · -- Before `T`, the truncated largest jump is at most the largest jump on `[0, T]`.
    calc ∫ u in Ioc (0 : ℝ) T, Real.exp (-u) * min (x.maxJump u.toNNReal) 1
        ≤ ∫ u in Ioc (0 : ℝ) T, Real.exp (-u) * x.maxJump T := by
          refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
            ((hexp.mono_set Ioc_subset_Ioi_self).mul_const _) measurableSet_Ioc fun u hu ↦ ?_
          have := x.monotone_maxJump (Real.toNNReal_le_iff_le_coe.2 hu.2)
          gcongr
          exact (min_le_left _ _).trans this
      _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) * x.maxJump T :=
          setIntegral_mono_set (hexp.mul_const _)
            (.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (x.maxJump_nonneg T))
            (ae_of_all _ Ioc_subset_Ioi_self)
      _ = x.maxJump T := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  · exact (setIntegral_mono (hint.mono_set (Ioi_subset_Ioi T.coe_nonneg))
      (integrableOn_exp_neg_Ioi T) x.integrand_le).trans_eq (integral_exp_neg_Ioi T)

/-- The truncated largest jump on `[0, T]`, multiplied by `e⁻ᵀ`, is at most the jump functional. -/
theorem exp_neg_mul_min_maxJump_le_jumpFunctional (x : Cadlag E) (T : ℝ≥0) :
    Real.exp (-T) * min (x.maxJump T) 1 ≤ x.jumpFunctional := by
  have hsub : Ioi (T : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi T.coe_nonneg
  calc Real.exp (-T) * min (x.maxJump T) 1
      = ∫ u in Ioi (T : ℝ), Real.exp (-u) * min (x.maxJump T) 1 := by
        rw [integral_mul_const, integral_exp_neg_Ioi]
    _ ≤ ∫ u in Ioi (T : ℝ), Real.exp (-u) * min (x.maxJump u.toNNReal) 1 := by
        refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi T).mul_const _)
          (x.integrableOn_integrand.mono_set hsub) measurableSet_Ioi fun u hu ↦ ?_
        have := x.monotone_maxJump (NNReal.le_toNNReal_of_coe_le (mem_Ioi.1 hu).le)
        gcongr
    _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) * min (x.maxJump u.toNNReal) 1 :=
        setIntegral_mono_set x.integrableOn_integrand (.of_forall x.integrand_nonneg)
          (ae_of_all _ hsub)
    _ = x.jumpFunctional := x.jumpFunctional_def.symm

/-- The jump functional vanishes exactly at the continuous paths. -/
@[simp] theorem jumpFunctional_eq_zero_iff {x : Cadlag E} :
    x.jumpFunctional = 0 ↔ Continuous x := by
  refine ⟨fun h ↦ continuous_iff_continuousAt.2 fun t ↦ ?_, fun h ↦ ?_⟩
  · have hmin : min (x.maxJump t) 1 ≤ 0 := nonpos_of_mul_nonpos_right
      (h ▸ x.exp_neg_mul_min_maxJump_le_jumpFunctional t) (Real.exp_pos _)
    have hmax : x.maxJump t = 0 := by grind [x.maxJump_nonneg t]
    exact maxJump_eq_zero_iff.1 hmax t le_rfl
  · have hmax (T : ℝ≥0) : x.maxJump T = 0 := maxJump_eq_zero_iff.2 fun t _ ↦ h.continuousAt
    simp [jumpFunctional_def, hmax]

/-- The jump functional is positive exactly at the paths that jump. -/
@[simp] theorem jumpFunctional_pos_iff {x : Cadlag E} :
    0 < x.jumpFunctional ↔ ¬Continuous x := by
  rw [x.jumpFunctional_nonneg.lt_iff_ne', ne_eq, jumpFunctional_eq_zero_iff]

/-- The jump functional of a constant path is zero. -/
@[simp] theorem jumpFunctional_const (e : E) : (const e).jumpFunctional = 0 := by
  simp [jumpFunctional_def]

/-- **The jump functional is continuous** for the J1 topology. -/
theorem continuous_jumpFunctional : Continuous (jumpFunctional : Cadlag E → ℝ) := by
  rw [continuous_iff_continuousAt, funext jumpFunctional_def]
  intro x
  refine continuousAt_of_dominated (bound := fun u ↦ Real.exp (-u))
    (.of_forall fun y ↦ y.measurable_integrand.aestronglyMeasurable)
    (.of_forall fun y ↦ .of_forall fun u ↦ ?_) (integrableOn_exp_neg_Ioi 0) ?_
  · rw [Real.norm_of_nonneg (y.integrand_nonneg u)]
    exact y.integrand_le u
  · filter_upwards [ae_restrict_of_ae x.ae_continuousAt_toNNReal] with u hu
    exact continuousAt_const.mul ((continuousAt_maxJump_apply hu).min continuousAt_const)

end JumpFunctional

end TauCeti.Cadlag

namespace MeasureTheory.TendstoInDistribution

open TauCeti TauCeti.Cadlag

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- **Continuous limits in law** (Ethier–Kurtz, Theorem 10.2(a)). If random càdlàg paths `X i`
converge in distribution to `Z` along a nontrivial filter, then `Z` has almost surely continuous
paths exactly when the jump functionals of the `X i` tend to `0` in distribution. -/
theorem ae_continuous_iff_tendstoInDistribution_jumpFunctional
    {E : Type*} [PseudoMetricSpace E] [l.NeBot] {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E}
    (h : TendstoInDistribution X l Z μ μ') :
    (∀ᵐ ω ∂μ', Continuous (Z ω)) ↔
      TendstoInDistribution (fun i ω ↦ (X i ω).jumpFunctional) l (fun _ ↦ (0 : ℝ)) μ μ' := by
  have hJ : TendstoInDistribution (fun i ω ↦ (X i ω).jumpFunctional) l
      (fun ω ↦ (Z ω).jumpFunctional) μ μ' :=
    h.continuous_comp (g := jumpFunctional) continuous_jumpFunctional
  simp only [← jumpFunctional_eq_zero_iff]
  refine ⟨fun hZ ↦ hJ.congr (fun _ ↦ .rfl) hZ, fun h0 ↦ ?_⟩
  have hident : ProbabilityTheory.IdentDistrib (fun _ ↦ (0 : ℝ))
      (fun ω ↦ (Z ω).jumpFunctional) μ' μ' :=
    ⟨h0.aemeasurable_limit, hJ.aemeasurable_limit, tendstoInDistribution_unique _ h0 hJ⟩
  exact hident.ae_snd (p := (· = 0)) (measurableSet_singleton 0) (ae_of_all _ fun _ ↦ rfl)

/-- **Mapping theorem at continuous limits** (Ethier–Kurtz, Theorem 10.2(b)). Along a
countably generated filter, let random càdlàg paths `X i` converge in distribution to `Z`, with
almost surely continuous paths, and let `f` be a map, almost everywhere measurable for the law of
every `X i`, such that `f (u n) → f x` whenever the paths `u n` converge locally uniformly to a
continuous path `x`. Then `f ∘ X i` converges in distribution to `f ∘ Z`. The map need not be
J1-continuous at paths with jumps. -/
theorem cadlag_comp_of_ae_continuous
    [l.IsCountablyGenerated] {E F : Type*} [PseudoEMetricSpace E] [TopologicalSpace F]
    [MeasurableSpace F] [BorelSpace F] {X : ∀ i, Ω i → Cadlag E} {Z : Ω' → Cadlag E}
    {f : Cadlag E → F} (h : TendstoInDistribution X l Z μ μ') (hZ : ∀ᵐ ω ∂μ', Continuous (Z ω))
    (hmeas : ∀ i, AEMeasurable f ((μ i).map (X i)))
    (hf : ∀ (u : ℕ → Cadlag E) (x : Cadlag E), Continuous x →
      TendstoLocallyUniformly (fun n ↦ ⇑(u n)) x atTop →
        Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x))) :
    TendstoInDistribution (fun i ↦ f ∘ X i) l (f ∘ Z) μ μ' := by
  refine h.comp_of_ae_continuousAt hmeas ?_
  have hae : ∀ᵐ x : Cadlag E ∂μ'.map Z, Continuous x :=
    (ae_map_iff h.aemeasurable_limit isClosed_setOf_continuous.measurableSet).2 hZ
  filter_upwards [hae] with x hx
  exact hx.cadlag_continuousAt_iff_forall_tendstoLocallyUniformly.2 fun u ↦ hf u x hx

end MeasureTheory.TendstoInDistribution
