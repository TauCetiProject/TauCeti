/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Weak convergence on the real line through quantile functions

Probability measures `P i` on `ℝ` converge weakly to `Q`, along any filter, if and only if their
quantile functions converge to that of `Q` at almost every level of `(0, 1)`, or equivalently at
every level of `(0, 1)` at which the quantile function of `Q` is continuous. The quantiles need not
converge at the other levels: if `P i` gives mass `p i` to `1` and `1 - p i` to `0`, with
`p i > 1 / 2` tending to `1 / 2`, then the quantile of `P i` at level `1 / 2` is `1`, and that of
the limit is `0`.

This gives **Skorokhod's representation theorem** on the real line in an explicit form. By inverse
transform sampling (`MeasureTheory.Measure.measurePreserving_quantile_unitInterval`), the quantile
functions of the `P i` and of `Q` are random variables on `[0, 1]`, with its Lebesgue measure, of
laws `P i` and `Q`; if `P i → Q` weakly, they converge almost surely. The representation theorem on
other spaces is `MeasureTheory.ProbabilityMeasure.exists_tendsto_ae_of_tendsto`, for sequences.

## Main statements

In the namespace `MeasureTheory.ProbabilityMeasure`:

* `tendsto_quantile_of_tendsto_of_continuousAt`: weak convergence implies convergence of the
  quantiles at the continuity points of the limiting quantile function.
* `ae_tendsto_quantile_of_tendsto` and `ae_tendsto_quantile_unitInterval_of_tendsto`: weak
  convergence implies almost everywhere convergence of the quantile functions, on `(0, 1)` for any
  measure on the levels without atoms there, and on `unitInterval` for Lebesgue measure.
* `tendsto_of_tendsto_quantile_of_dense`: convergence of the quantiles at a set of levels dense in
  `(0, 1)` implies weak convergence.
* `tendsto_iff_ae_tendsto_quantile` and `tendsto_iff_forall_continuousAt_tendsto_quantile`: the two
  characterizations of weak convergence. The first holds for any measure on the levels that has no
  atoms in `(0, 1)` and whose support contains `(0, 1)`, such as Lebesgue measure.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 6.7,
  p. 70, for the representation theorem on metric spaces.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Chapter 21, for
  the convergence of quantile functions.

The passage from weak convergence to almost everywhere convergence of the quantile functions rests
on `MeasureTheory.Measure.ae_tendsto_quantile_of_tendsto_cdf`, whose source is credited in
`TauCeti.Probability.Quantile`.
-/

public section

open Filter ProbabilityTheory Set
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

variable {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}

/-- Weak convergence of probability measures on `ℝ` implies convergence of their quantiles at every
level of `(0, 1)` at which the limiting quantile function is continuous. -/
theorem tendsto_quantile_of_tendsto_of_continuousAt (h : Tendsto P l (𝓝 Q)) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hcont : ContinuousAt (Q : Measure ℝ).quantile u) :
    Tendsto (fun i ↦ (P i : Measure ℝ).quantile u) l (𝓝 ((Q : Measure ℝ).quantile u)) :=
  Measure.tendsto_quantile_of_continuousWithinAt _ _ (dense_setOf_continuousAt_cdf (Q : Measure ℝ))
    (fun _ ↦ tendsto_cdf_of_tendsto_of_continuousAt h) hu hcont.continuousWithinAt

/-- Weak convergence of probability measures on `ℝ` implies convergence of their quantile functions
at almost every level of `(0, 1)`, for any measure `ρ` on the levels that has no atoms in
`(0, 1)`. -/
theorem ae_tendsto_quantile_of_tendsto (h : Tendsto P l (𝓝 Q)) (ρ : Measure ℝ)
    [NullSingletonClass (ρ.restrict (Ioo (0 : ℝ) 1))] :
    ∀ᵐ u ∂ρ.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i ↦ (P i : Measure ℝ).quantile u) l (𝓝 ((Q : Measure ℝ).quantile u)) :=
  Measure.ae_tendsto_quantile_of_tendsto_cdf ρ _ _
    (dense_setOf_continuousAt_cdf (Q : Measure ℝ))
    fun _ ↦ tendsto_cdf_of_tendsto_of_continuousAt h

/-- If probability measures `P i` on `ℝ` converge weakly to `Q`, then their quantile functions
converge almost surely on the unit interval to that of `Q`. As these functions have laws `P i` and
`Q` (`MeasureTheory.Measure.measurePreserving_quantile_unitInterval`), this is Skorokhod's
representation theorem on the real line. -/
theorem ae_tendsto_quantile_unitInterval_of_tendsto (h : Tendsto P l (𝓝 Q)) :
    ∀ᵐ u : unitInterval,
      Tendsto (fun i ↦ (P i : Measure ℝ).quantile u) l (𝓝 ((Q : Measure ℝ).quantile u)) := by
  have hq := ae_tendsto_quantile_of_tendsto h volume
  rw [restrict_Ioo_eq_restrict_Icc] at hq
  exact unitInterval.measurePreserving_subtypeVal.quasiMeasurePreserving.ae hq

/-- Convergence of the quantiles of probability measures on `ℝ` at the levels in `(0, 1)` of a set
that is dense in `(0, 1)` implies weak convergence. -/
theorem tendsto_of_tendsto_quantile_of_dense {D : Set ℝ} (hD : Ioo (0 : ℝ) 1 ⊆ closure D)
    (h : ∀ u ∈ D, u ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun i ↦ (P i : Measure ℝ).quantile u) l (𝓝 ((Q : Measure ℝ).quantile u))) :
    Tendsto P l (𝓝 Q) := by
  obtain ⟨C, hC, hCD, hDC⟩ := TopologicalSpace.exists_countable_dense_subset D
  have := (hC.mono inter_subset_left : (C ∩ Ioo (0 : ℝ) 1).Countable).to_subtype
  -- Convergence of the quantiles at the levels of `C` in `(0, 1)` is convergence to a countably
  -- generated filter `F` on probability measures, so it suffices that `F ≤ 𝓝 Q`.
  let F : Filter (ProbabilityMeasure ℝ) := ⨅ u : ↥(C ∩ Ioo (0 : ℝ) 1),
    comap (fun R ↦ (R : Measure ℝ).quantile u) (𝓝 ((Q : Measure ℝ).quantile u))
  have hF : Tendsto id F (𝓝 Q) :=
    tendsto_iff_forall_continuousAt_tendsto_cdf.2 fun _ ↦
      Measure.tendsto_cdf_of_tendsto_quantile_of_continuousAt _ _
        (hD.trans (closure_minimal hDC isClosed_closure)) fun u huC hu ↦
          tendsto_comap.mono_left (iInf_le _ (⟨u, huC, hu⟩ : ↥(C ∩ Ioo (0 : ℝ) 1)))
  exact hF.comp (tendsto_iInf.2 fun u ↦
    tendsto_comap_iff.2 (h u (hCD u.property.1) u.property.2))

/-- Probability measures on `ℝ` converge weakly if and only if their quantile functions converge at
almost every level of `(0, 1)`, for any measure `ρ` on the levels that has no atoms in `(0, 1)` and
whose support contains `(0, 1)`. -/
theorem tendsto_iff_ae_tendsto_quantile {ρ : Measure ℝ}
    [NullSingletonClass (ρ.restrict (Ioo (0 : ℝ) 1))] (hρ : Ioo (0 : ℝ) 1 ⊆ ρ.support) :
    Tendsto P l (𝓝 Q) ↔ ∀ᵐ u ∂ρ.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i ↦ (P i : Measure ℝ).quantile u) l (𝓝 ((Q : Measure ℝ).quantile u)) where
  mp h := ae_tendsto_quantile_of_tendsto h ρ
  mpr h := tendsto_of_tendsto_quantile_of_dense
    (hρ.trans (Measure.support_subset_of_isClosed isClosed_closure
      (mem_of_superset ((ae_restrict_iff' measurableSet_Ioo).1 h) subset_closure))) fun _ hu ↦ hu

/-- Probability measures on `ℝ` converge weakly if and only if their quantiles converge at every
level of `(0, 1)` at which the limiting quantile function is continuous. -/
theorem tendsto_iff_forall_continuousAt_tendsto_quantile :
    Tendsto P l (𝓝 Q) ↔ ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt (Q : Measure ℝ).quantile u →
      Tendsto (fun i ↦ (P i : Measure ℝ).quantile u) l (𝓝 ((Q : Measure ℝ).quantile u)) where
  mp h _ := tendsto_quantile_of_tendsto_of_continuousAt h
  mpr h := by
    refine (tendsto_iff_ae_tendsto_quantile (ρ := volume)
      ((subset_univ _).trans_eq Measure.support_eq_univ.symm)).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (Measure.monotoneOn_quantile (Q : Measure ℝ)).ae_continuousWithinAt volume
        measurableSet_Ioo.nullMeasurableSet] with u hu hcont
    exact h u hu (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))

end MeasureTheory.ProbabilityMeasure
