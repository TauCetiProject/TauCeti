/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Mercer
public import TauCeti.Probability.Determinantal.Spectral.Form
import TauCeti.MeasureTheory.Measure.Support

/-!
# Continuous positive semidefinite kernels are spectral kernels

Let `S` be a hereditarily Lindelöf topological space with its Borel σ-algebra (for instance a
second-countable space), `μ` a measure on `S` and `W ⊆ S` a set with compact closure and
`μ W < ∞`. A kernel `K : S → S → 𝕜` that is continuous on `closure W ×ˢ closure W` and positive
semidefinite there has a spectral form on `W`. Its carrier is `W ∩ supp (μ|W)`, the window
intersected with the support of the restriction of `μ` to the window, which has full measure in
`W`.

The spectral form comes from Mercer's theorem (`Matrix.PosSemidef.mercer_expansion`) on the
compact space `closure W` with the pullback of `μ|W`, a finite measure: its eigenfunctions,
extended by zero off `closure W`, are the eigenfunctions of the spectral form, and its expansion
on the support of the pullback is the expansion on the carrier.

The support of `μ|W` cannot be replaced by the support of `μ`: for Lebesgue measure on `ℝ`, the
window `W = {0} ∪ [1, 2]` and the continuous positive semidefinite kernel
`K x y = max 0 (1 - |x - y|)`, the point `0` lies in `W ∩ supp μ`, but no spectral form of `K` on
`W` has `0` in its carrier: since `K 0 y = 0` for `y ∈ [1, 2]`, the expansion at `0` would give
`∑ₖ λₖ ‖φₖ 0‖ ^ 2 = 0`, while `K 0 0 = 1`.

## Main results

* `TauCeti.exists_spectralForm_of_continuousOn`: a kernel that is continuous and positive
  semidefinite on the compact closure of a window of finite measure has a spectral form on the
  window, with carrier `W ∩ supp (μ|W)`.
* `TauCeti.isSpectralKernel_of_continuous`: for `μ` finite on compact sets, a continuous positive
  semidefinite kernel is a spectral kernel.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Assumption 4.2.3
  (p. 51).
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2024), Corollary 5.2.18 (p. 248).
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Lemma 4.2.13.
-/

public section

noncomputable section

open MeasureTheory Set Function Topology
open scoped ENNReal ComplexConjugate ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [HereditarilyLindelofSpace S] {K : S → S → 𝕜} {μ : Measure S} {W : Set S}

/-- **Mercer's theorem on a window.** A kernel that is continuous and positive semidefinite on
the compact closure of a window `W` with `μ W < ∞` has a spectral form on `W` whose carrier is
`W ∩ supp (μ|W)`. -/
theorem exists_spectralForm_of_continuousOn (hWc : IsCompact (closure W)) (hμW : μ W ≠ ∞)
    (hc : ContinuousOn (uncurry K) (closure W ×ˢ closure W))
    (hK : (Matrix.submatrix K ((↑) : closure W → S) (↑)).PosSemidef) :
    ∃ F : SpectralForm K μ W, F.carrier = W ∩ (μ.restrict W).support := by
  have : CompactSpace (closure W) := isCompact_iff_compactSpace.1 hWc
  have hemb : MeasurableEmbedding ((↑) : closure W → S) :=
    .subtypeVal isClosed_closure.measurableSet
  -- the pullback `ν` of `μ|W` to `closure W` pushes forward to `μ|W`
  set ν : Measure (closure W) := (μ.restrict W).comap (↑)
  have hmap : ν.map (↑) = μ.restrict W := by
    rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_restrict isClosed_closure.measurableSet,
      inter_eq_self_of_subset_right subset_closure]
  have : IsFiniteMeasure ν := ⟨by
    rw [hemb.comap_apply]
    exact (measure_mono (subset_univ _)).trans_lt (by
      rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top])⟩
  have hsupp : (μ.restrict W).support = (↑) '' ν.support := by
    rw [← hmap, Measure.support_map_of_isInducing_of_isClosed_range ν IsInducing.subtypeVal
      (by rw [Subtype.range_coe]; exact isClosed_closure)]
  have hck : Continuous fun p : closure W × closure W ↦ Matrix.submatrix K (↑) (↑) p.1 p.2 := by
    simpa only [Matrix.submatrix, Matrix.of_apply, comp_def, Prod.map_fst, Prod.map_snd,
      uncurry_def] using
      hc.comp_continuous (f := Prod.map ((↑) : closure W → S) ((↑) : closure W → S))
        (by fun_prop) fun p ↦ ⟨p.1.property, p.2.property⟩
  obtain ⟨a, e, -, ha0, -, hsum, -, -, -, horth, hunif, -, -, -⟩ := hK.mercer_expansion hck ν
  -- the eigenfunctions on `S` are those of Mercer's theorem, extended by zero
  set φ : ℕ → S → 𝕜 := fun k ↦ extend (↑) (e k) 0
  have hφ (k : ℕ) (p : closure W) : φ k p = e k p := Subtype.val_injective.extend_apply _ _ _
  refine ⟨{
    eigenvalue := a
    eigenfunction := φ
    eigenvalue_nonneg := ha0
    summable_eigenvalue := hsum
    measurable_eigenfunction := fun k ↦
      hemb.measurable_extend (e k).continuous.measurable measurable_const
    memLp_eigenfunction := fun k ↦ ?_
    orthonormal := fun i j hi hj ↦ ?_
    carrier := W ∩ (μ.restrict W).support
    carrier_subset := inter_subset_left
    measure_diff_carrier := ?_
    hasSum := fun x hx y hy ↦ ?_ }, rfl⟩
  · rw [← hmap, hemb.memLp_map_measure_iff]
    simpa only [comp_def, hφ] using (e k).memLp (p := 2) (μ := ν) 𝕜
  · rw [← hmap, hemb.integral_map]
    simpa only [hφ] using horth i j ((ha0 i).lt_of_ne' hi) ((ha0 j).lt_of_ne' hj)
  · rw [sdiff_self_inter, Set.sdiff_eq, inter_comm,
      ← Measure.restrict_apply Measure.isOpen_compl_support.measurableSet]
    exact Measure.measure_compl_support
  · rw [hsupp] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx.2
    obtain ⟨q, hq, rfl⟩ := hy.2
    simpa only [hφ, Matrix.submatrix, Matrix.of_apply] using hunif.hasSum (x := (p, q)) ⟨hp, hq⟩

/-- **Continuous kernels are spectral kernels.** For a measure finite on compact sets, a
continuous positive semidefinite kernel has a spectral form on every bounded window `W`, with
carrier `W ∩ supp (μ|W)` (`TauCeti.exists_spectralForm_of_continuousOn`). -/
theorem isSpectralKernel_of_continuous [IsFiniteMeasureOnCompacts μ] (hc : Continuous (uncurry K))
    (hK : Matrix.PosSemidef K) : IsSpectralKernel K μ := isSpectralKernel_iff.2 fun _ _ hWc ↦
  (exists_spectralForm_of_continuousOn hWc
    ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne hc.continuousOn
    (hK.submatrix _)).nonempty

end TauCeti
