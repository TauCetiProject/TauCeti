/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.BrownianMotion.Filtered
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Brownian motion on a finite horizon

A process `X` is a Brownian motion on `[0, T]` for a filtration `ℱ` if almost every path starts at
zero and is continuous on `[0, T]`, if `X` is adapted, and if for `s ≤ t ≤ T` the increment
`X t - X s` has law `N(0, t - s)` and is independent of `ℱ s`. Nothing is said about the increments
after `T`. This is the conclusion of Girsanov's theorem for a density at time `T`: the corrected
process is a Brownian motion up to `T`, but in general not afterwards. The values `X t`, `t ≤ T`,
form a centered Gaussian process with covariance `min s t`, which determines their joint laws.

## Main declarations

* `TauCeti.Probability.IsBrownianOn`: Brownian motion on the horizon `T`, relative to a filtration.
* `TauCeti.Probability.IsBrownianOn.mono`: restriction to a shorter horizon.
* `TauCeti.Probability.IsBrownianOn.isGaussianProcess_restrict` and
  `TauCeti.Probability.IsBrownianOn.covariance_eval`: on `[0, T]` the process is Gaussian, with
  covariance `min s t`; its values have law `N(0, t)`
  (`TauCeti.Probability.IsBrownianOn.hasLaw_eval`).
* `TauCeti.Probability.IsBrownianOn.congr`: the property depends only on the paths up to time `T`,
  and on adaptedness.
* `TauCeti.Probability.IsFilteredPreBrownianReal.isBrownianOn`: a pre-Brownian motion with
  continuous paths on `[0, T]` is a Brownian motion on `[0, T]`.
* `TauCeti.Probability.forall_isBrownianOn_iff`: a process is a Brownian motion on every horizon if
  and only if it is a pre-Brownian motion for the filtration with almost surely continuous paths.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Definition 2.1.1 and §3.5.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X Y : ℝ≥0 → Ω → ℝ} {S T : ℝ≥0}

/-- `X` is a **Brownian motion on the horizon `[0, T]`** for the filtration `ℱ` under `P`: almost
every path starts at zero and is continuous on `[0, T]`, the process is adapted to `ℱ`, and for
`s ≤ t ≤ T` the increment `X t - X s` has law `N(0, t - s)` and is independent of `ℱ s`. -/
structure IsBrownianOn (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- Almost every path starts at zero. -/
  eval_zero_ae_eq_zero : X 0 =ᵐ[P] 0
  /-- Almost every path is continuous on `[0, T]`. -/
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Iic T)
  /-- `X t` is `ℱ t`-measurable. -/
  stronglyAdapted : StronglyAdapted ℱ X
  /-- For `s ≤ t ≤ T` the increment `X t - X s` has law `N(0, t - s)`. -/
  hasLaw_sub ⦃s t : ℝ≥0⦄ : s ≤ t → t ≤ T → HasLaw (X t - X s) (gaussianReal 0 (t - s)) P
  /-- For `s ≤ t ≤ T` the increment `X t - X s` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t → t ≤ T → Indep (.comap (X t - X s) inferInstance) (ℱ s) P

namespace IsBrownianOn

/-- The underlying measure is a probability measure. -/
theorem isProbabilityMeasure (hX : IsBrownianOn ℱ X T P) : IsProbabilityMeasure P :=
  (hX.hasLaw_sub le_rfl (zero_le (a := T))).isProbabilityMeasure

/-- A Brownian motion on `[0, T]` is a Brownian motion on every shorter horizon `[0, S]`. -/
theorem mono (hX : IsBrownianOn ℱ X T P) (hST : S ≤ T) : IsBrownianOn ℱ X S P where
  eval_zero_ae_eq_zero := hX.eval_zero_ae_eq_zero
  ae_continuousOn := hX.ae_continuousOn.mono fun _ h ↦ h.mono (Iic_subset_Iic.2 hST)
  stronglyAdapted := hX.stronglyAdapted
  hasLaw_sub _ _ hst htS := hX.hasLaw_sub hst (htS.trans hST)
  indep_sub _ _ hst htS := hX.indep_sub hst (htS.trans hST)

/-- At a time `t ≤ T` a Brownian motion on `[0, T]` has law `N(0, t)`. -/
theorem hasLaw_eval (hX : IsBrownianOn ℱ X T P) {t : ℝ≥0} (ht : t ≤ T) :
    HasLaw (X t) (gaussianReal 0 t) P :=
  (tsub_zero t ▸ hX.hasLaw_sub (zero_le (a := t)) ht).of_sub_of_ae_eq_zero hX.eval_zero_ae_eq_zero

/-- The values `X t`, `t ≤ T`, of a Brownian motion on `[0, T]` form a Gaussian process. -/
theorem isGaussianProcess_restrict (hX : IsBrownianOn ℱ X T P) :
    IsGaussianProcess (fun t : Iic T ↦ X t) P := by
  have := hX.isProbabilityMeasure
  have hmono : Monotone fun t : Iic T ↦ (t : ℝ≥0) := Subtype.val_monotone _
  have hA : Adapted (ℱ.comp hmono) fun t : Iic T ↦ X t :=
    fun t ↦ by rw [Filtration.comp_apply]; exact (hX.stronglyAdapted t).measurable
  exact HasIndepIncrements.isGaussianProcess (fun t ↦ (hX.hasLaw_eval t.property).hasGaussianLaw)
    hX.eval_zero_ae_eq_zero (hA.hasIndepIncrements fun s t hst ↦ by
      simpa only [Filtration.comp_apply] using hX.indep_sub hst t.property)

/-- A Brownian motion on `[0, T]` has covariance `min s t` at the times `s` and `t` up to `T`. -/
theorem covariance_eval (hX : IsBrownianOn ℱ X T P) {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    cov[X s, X t; P] = min s t := by
  wlog hst : s ≤ t generalizing s t
  · rw [covariance_comm, min_comm]
    exact this ht hs (le_of_not_ge hst)
  have := hX.isProbabilityMeasure
  have hXs := (hX.hasLaw_eval hs).hasGaussianLaw.memLp_two
  have hd := (hX.hasLaw_sub hst ht).hasGaussianLaw.memLp_two
  have hind : IndepFun (X s) (X t - X s) P := (indep_of_indep_of_le_right (hX.indep_sub hst ht)
    (hX.stronglyAdapted s).measurable.comap_le).symm
  calc cov[X s, X t; P] = cov[X s, X s + (X t - X s); P] := by rw [add_sub_cancel]
    _ = Var[X s; P] := by
      rw [covariance_add_right hXs hXs hd, hind.covariance_eq_zero hXs hd, add_zero,
        covariance_self hXs.aemeasurable]
    _ = s := by rw [(hX.hasLaw_eval hs).variance_eq, variance_id_gaussianReal]
    _ = min s t := by rw [min_eq_left hst]

/-- If almost every path of the adapted process `Y` agrees on `[0, T]` with the path of a Brownian
motion on `[0, T]`, then `Y` is a Brownian motion on `[0, T]`. -/
theorem congr (hX : IsBrownianOn ℱ X T P) (hY : StronglyAdapted ℱ Y)
    (h : ∀ᵐ ω ∂P, EqOn (X · ω) (Y · ω) (Iic T)) : IsBrownianOn ℱ Y T P := by
  have he ⦃t : ℝ≥0⦄ (ht : t ≤ T) : X t =ᵐ[P] Y t := h.mono fun ω hω ↦ hω ht
  refine ⟨(he (zero_le (a := T))).symm.trans hX.eval_zero_ae_eq_zero, ?_, hY,
    fun s t hst ht ↦ (hX.hasLaw_sub hst ht).congr ((he ht).sub (he (hst.trans ht))).symm,
    fun s t hst ht ↦ (hX.indep_sub hst ht).comap_congr_left ((he ht).sub (he (hst.trans ht)))⟩
  filter_upwards [h, hX.ae_continuousOn] with ω hω hc using hc.congr fun t ht ↦ (hω ht).symm

end IsBrownianOn

/-- A pre-Brownian motion for `ℱ` whose paths are almost surely continuous on `[0, T]` is a Brownian
motion on `[0, T]`. -/
theorem IsFilteredPreBrownianReal.isBrownianOn (hX : IsFilteredPreBrownianReal ℱ X P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Iic T)) : IsBrownianOn ℱ X T P where
  eval_zero_ae_eq_zero := hX.eval_zero_ae_eq_zero
  ae_continuousOn := hc
  stronglyAdapted t := (hX.adapted t).stronglyMeasurable
  hasLaw_sub _ _ hst _ := hX.hasLaw_sub_of_le hst
  indep_sub _ _ hst _ := hX.indep_sub hst

/-- A process is a Brownian motion on every horizon `[0, T]` if and only if it is a pre-Brownian
motion for the filtration and almost all of its paths are continuous. -/
theorem forall_isBrownianOn_iff : (∀ T, IsBrownianOn ℱ X T P) ↔
    IsFilteredPreBrownianReal ℱ X P ∧ ∀ᵐ ω ∂P, Continuous (X · ω) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h T ↦ h.1.isBrownianOn (h.2.mono fun ω hω ↦ hω.continuousOn)⟩
  · exact Adapted.isFilteredPreBrownianReal (fun t ↦ ((h 0).stronglyAdapted t).measurable)
      (fun t ↦ (h t).hasLaw_eval le_rfl) fun s t hst ↦ (h t).indep_sub hst le_rfl
  · filter_upwards [ae_all_iff.2 fun n : ℕ ↦ (h n).ae_continuousOn] with ω hω
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact (hω n).continuousAt (Iic_mem_nhds hn)

end TauCeti.Probability
