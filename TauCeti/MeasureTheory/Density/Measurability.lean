/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Density.ApproximateContinuity
public import TauCeti.MeasureTheory.Function.Lusin

/-!
# Denjoy's measurability criterion

A function `f` on `ℝ` is Lebesgue measurable exactly when it is approximately continuous at almost
every point (`TauCeti.aemeasurable_iff_ae_approximatelyContinuousAt`). This is Denjoy's
characterization of measurability: measurability, a global property defined through preimages,
is the same as a pointwise regularity property that ignores sets of density zero.

The criterion holds, with the same proof, for a locally finite measure `μ` on a second-countable
metric space with the Besicovitch covering property, such as a finite-dimensional real normed
space (whose Besicovitch instance is in `Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace`),
and a function with values in a second-countable pseudometric space. The two directions hold
separately under weaker assumptions on the target.

## Main results

* `MeasureTheory.AEStronglyMeasurable.ae_approximatelyContinuousAt`: an almost everywhere strongly
  measurable function, with values in any pseudometric space, is approximately continuous almost
  everywhere.
* `TauCeti.nullMeasurable_of_ae_approximatelyContinuousAt`: a function approximately continuous
  almost everywhere, with values in a pseudometric space with its Borel σ-algebra, is
  null-measurable.
* `TauCeti.aemeasurable_iff_ae_approximatelyContinuousAt`: **Denjoy's criterion**, for a target
  that is also second countable.

## Proof

Forward direction: by Lusin's theorem, `f` is continuous on closed sets `F` of finite measure
exhausting the space up to a null set. By Lebesgue's density theorem, almost every point of such
an `F` is a point of density zero of its complement, and continuity of `f` on `F` at such a point
gives approximate continuity there.

Backward direction: if `f` is approximately continuous at a point `x` of the preimage `f⁻¹' U` of
an open set, the complement of `f⁻¹' U` lies in a set where `f` is far from `f x`, so it has
density zero at `x`. Thus almost every point of `f⁻¹' U` is a point of density zero of its
complement, and such a set is null-measurable whether or not it is assumed measurable
(`TauCeti.nullMeasurableSet_iff_ae_le_essentialExterior_compl`).

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter II, Theorem 5.2, p. 19.
* A. B. Kharazishvili, *Topics in Measure Theory and Real Analysis*, Atlantis Studies in
  Mathematics 2, Atlantis Press / World Scientific, 2009, Exercise 4, p. 407.
* CKMA, *Core knowledge in mathematical analysis*, a Lean project under the Apache 2.0 licence
  (https://github.com/bjbraams/lean-CKMA, commit f4bd822),
  `CKMA/Analysis/Real/ApproximateContinuity.lean`: an earlier formalization of the forward
  direction for measurable real functions, with density zero defined through closed balls. The
  proof here works in a general Besicovitch space, through Lusin's theorem and the
  essential-boundary form of Lebesgue's density theorem.
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {α β : Type*} [MetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [BorelSpace α] [HasBesicovitchCovering α] {μ : Measure α} [IsLocallyFiniteMeasure μ]
  [PseudoMetricSpace β] {f : α → β}

/-- An almost everywhere strongly measurable function is approximately continuous at almost every
point. The target is an arbitrary pseudometric space, with no measurable structure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.ae_approximatelyContinuousAt
    (hf : AEStronglyMeasurable f μ) : ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x := by
  -- Lusin's theorem on the `n`-th spanning set, with error `1 / k`, gives a closed set `F (n, k)`
  -- on which `f` is continuous.
  choose F _ hF hFμ hFf using fun p : ℕ × ℕ =>
    hf.exists_isClosed_measure_sdiff_lt_continuousOn
      (measurableSet_spanningSets μ p.1).nullMeasurableSet (measure_spanningSets_lt_top μ p.1).ne
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top p.2))
  -- By Lebesgue's density theorem, almost every point of `F p` is a density point of `F p`.
  have hdens : ∀ᵐ x ∂μ, ∀ p, x ∈ F p → x ∈ essentialExterior μ (F p)ᶜ :=
    ae_all_iff.2 fun p =>
      nullMeasurableSet_iff_ae_le_essentialExterior_compl.1 (hF p).measurableSet.nullMeasurableSet
  -- The sets `F p` cover almost every point.
  have hnull : ∀ n, μ (⋂ k, spanningSets μ n \ F (n, k)) = 0 := fun n => by
    by_contra hne
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hne
    exact hk.not_ge ((measure_mono (iInter_subset _ k)).trans (hFμ (n, k)).le)
  have hcover : ∀ᵐ x ∂μ, ∃ p, x ∈ F p := by
    refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (measure_iUnion_null hnull))
    obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_spanningSets μ ▸ mem_univ x)
    exact mem_iUnion.2 ⟨n, mem_iInter.2 fun k => ⟨hn, fun hxF => hx ⟨(n, k), hxF⟩⟩⟩
  filter_upwards [hdens, hcover] with x hx ⟨p, hp⟩
  exact ((hFf p).continuousWithinAt hp).approximatelyContinuousAt (hx p hp)

/-- A function approximately continuous at almost every point is null-measurable, with no
measurability assumed. The target is a pseudometric space with its Borel σ-algebra. -/
theorem nullMeasurable_of_ae_approximatelyContinuousAt [MeasurableSpace β] [BorelSpace β]
    (hf : ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x) : NullMeasurable f μ := by
  have hU (U : Set β) (hU : IsOpen U) : NullMeasurableSet (f ⁻¹' U) μ := by
    refine nullMeasurableSet_iff_ae_le_essentialExterior_compl.2 ?_
    filter_upwards [hf] with x hx hxU
    -- If the ball of radius `ε` around `f x` lies in `U`, the complement of `f ⁻¹' U` lies in the
    -- set where `f` is at least `ε` away from `f x`, which has density zero at `x`.
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU (f x) hxU
    refine essentialExterior_anti (fun y hy => ?_) (mem_essentialExterior.2 (hx.hasDensityAt hε))
    by_contra h
    exact hy (hball (mem_ball.2 (not_le.1 h)))
  -- `NullMeasurable f μ` is measurability for the σ-algebra of null-measurable sets, which is
  -- generated by preimages of open sets as `β` is Borel.
  exact measurable_of_isOpen (δ := NullMeasurableSpace α μ) hU

/-- **Denjoy's measurability criterion.** A function with values in a second-countable
pseudometric space is almost everywhere measurable exactly when it is approximately continuous at
almost every point. -/
theorem aemeasurable_iff_ae_approximatelyContinuousAt [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] :
    AEMeasurable f μ ↔ ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x :=
  ⟨fun hf => hf.aestronglyMeasurable.ae_approximatelyContinuousAt,
    fun hf => (nullMeasurable_of_ae_approximatelyContinuousAt hf).aemeasurable⟩

end TauCeti
