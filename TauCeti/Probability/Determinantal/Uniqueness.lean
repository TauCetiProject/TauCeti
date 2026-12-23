/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.JointCountLaw
public import TauCeti.Probability.RandomMeasure.CountLaw

/-!
# Uniqueness of the law of a determinantal point process

A determinantal point process with an almost everywhere positive semidefinite kernel `K` has a
law determined by `K` and the reference measure `μ`: two such processes, possibly on different
probability spaces, have the same law on point measures. With `N = id` this says that a law on
point measures is determined by its kernel. No integrability of the diagonal of `K` is assumed.

The joint law of the counts on pairwise disjoint bounded windows on which the diagonal of `K` has
finite integral is a joint count law of `K` (`TauCeti.IsDeterminantal.isJointCountLaw_map`). Its
generating function at `z` in the closed unit polydisc is the Fredholm determinant
`det(I + K M_g)` on the union of the windows, where `M_g` is multiplication by
`g = ∑ⱼ (z j - 1) 1_{B j}`; the exponential moments of the counts, which come from Hadamard's
inequality, make this expansion converge. A law on `ℕᵐ` is determined by its generating function
(`TauCeti.IsJointCountLaw.unique`), so the joint count laws of the two processes agree. The counts
of windows with compact closure are finite, so this is also the equality of the joint laws of the
counts in `ℕ∞`. On a σ-compact R₁ space whose open sets are measurable, the sets
`closure (compactCovering S n) ∩ spanningSets ν n`, where `ν` is `μ` with density the positive part
of the real part of the diagonal of `K`, form an increasing measurable exhaustion by windows with
compact closure on which the diagonal of `K` has finite integral. Joint count laws on windows
inside a member of such an exhaustion determine the law of a point process
(`TauCeti.PointMeasure.map_eq_of_forall_map_count_eq_of_exhaustion`).

## Main results

* `TauCeti.IsDeterminantal.map_eq_map`: two determinantal point processes with the same almost
  everywhere positive semidefinite kernel have the same law.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS, 2009, Lemma 4.2.6,
  pp. 52–53, and Remark 1.2.4, p. 9.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2020, Corollary 5.1.14, p. 233.
* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys 55 (2000), Theorem 2.
-/

public section

open MeasureTheory

namespace TauCeti.IsDeterminantal

variable {Ω Ω' S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [TopologicalSpace S] [MeasurableSpace S] {P : Measure Ω} {P' : Measure Ω'}
  {N : Ω → PointMeasure S} {N' : Ω' → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S}

/-- **Uniqueness of the law of a determinantal point process** (HKPV Lemma 4.2.6; BBK
Corollary 5.1.14). On a σ-compact R₁ space whose open sets are measurable, with a σ-finite
reference measure `μ`, two determinantal point processes `N` and `N'`, on possibly different
probability spaces, with the same almost everywhere positive semidefinite kernel `K` have the same
law. -/
theorem map_eq_map [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S] [SigmaFinite μ]
    (h : IsDeterminantal P N K μ) (h' : IsDeterminantal P' N' K μ) (hK : IsAEPSDKernel K μ) :
    P.map N = P'.map N' := by
  -- The laws are determinantal as identity processes on point measures, so it suffices to show
  -- that two such laws `L` and `L'` agree.
  have hL := h.map
  have hL' := h'.map
  generalize P.map N = L at hL ⊢
  generalize P'.map N' = L' at hL' ⊢
  have := hL.isProbabilityMeasure
  rw [← Measure.map_id (μ := L), ← Measure.map_id (μ := L')]
  -- Test windows inside an exhaustion by relatively compact sets of finite `ν`-measure, where
  -- `ν` has the positive part of the real part of the diagonal of `K` as density.
  set ν := μ.withDensity fun x ↦ ENNReal.ofReal (RCLike.re (K x x))
  have hmono : Monotone fun n ↦ closure (compactCovering S n) :=
    fun _ _ hab ↦ closure_mono (compactCovering_subset S hab)
  have hU : ⋃ n, closure (compactCovering S n) = Set.univ :=
    Set.univ_subset_iff.1 <| iUnion_compactCovering S ▸ Set.iUnion_mono fun _ ↦ subset_closure
  refine PointMeasure.map_eq_of_forall_map_count_eq_of_exhaustion
    (fun n ↦ isClosed_closure.measurableSet.inter (measurableSet_spanningSets ν n))
    (fun _ _ hab ↦ Set.inter_subset_inter (hmono hab) (monotone_spanningSets ν hab))
    (by rw [Set.iUnion_inter_of_monotone hmono (monotone_spanningSets ν), hU,
      iUnion_spanningSets, Set.inter_univ])
    measurable_id.aemeasurable measurable_id.aemeasurable fun m B hBm ⟨n, hsub⟩ hd ↦ ?_
  have hBc (j : Fin m) : IsCompact (closure (B j)) :=
    (isCompact_compactCovering S n).closure.of_isClosed_subset isClosed_closure
      (closure_minimal ((hsub j).trans Set.inter_subset_left) isClosed_closure)
  have hfin (j : Fin m) : ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ⊤ := by
    rw [← withDensity_apply _ (hBm j)]
    exact ((measure_mono ((hsub j).trans Set.inter_subset_right)).trans_lt
      (measure_spanningSets_lt_top ν n)).ne
  -- The counts of the windows are finite, so they are the casts of their natural-number values,
  -- whose joint law is a joint count law of `K` on the windows.
  have hcast (L₀ : Measure (PointMeasure S)) :
      L₀.map (fun ξ j ↦ ξ.count (B j)) =
        (L₀.map fun ξ j ↦ (ξ.count (B j)).toNat).map fun a j ↦ (a j : ℕ∞) := by
    have hX : Measurable fun (ξ : PointMeasure S) j ↦ (ξ.count (B j)).toNat :=
      Measurable.of_eval fun j ↦ PointMeasure.measurable_comp_toNat_count (hBm j) id
    rw [Measure.map_map (measurable_of_countable _) hX]
    congr 1
    funext ξ j
    exact (ENat.natCast_toNat (ξ.count_lt_top (hBc j)).ne).symm
  exact (hcast L).trans <| ((hL.isJointCountLaw_map hK hBm hBc hd hfin).unique
    (hL'.isJointCountLaw_map hK hBm hBc hd hfin) ▸ hcast L').symm

end TauCeti.IsDeterminantal
