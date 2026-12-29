/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.SpecialFunctions.Exp.Negative

/-!
# The Komlós lemma for functions with values in `[0, ∞]`

Let `P` be an s-finite measure. A sequence `X n` of `P`-almost everywhere measurable functions with
values in `[0, ∞]` need not have a subsequence that converges `P`-almost everywhere, but there are
convex combinations `Y n` of `X n, X (n + 1), …` that do. Nothing else is assumed about the
functions: neither integrability, nor boundedness, nor finiteness. The price is that the limit may
take the value `∞`, as for the constants `X n = n`.

This is the compactness principle behind the existence of maximizers of concave functionals on
convex sets of nonnegative functions which are closed under lower limits. For that use the natural
statement is about a decreasing sequence of nonempty convex sets `K n` of almost everywhere
measurable functions, for instance the sets of functions which are optimal up to `1 / n`: there are
`Y n ∈ K n` which converge almost everywhere. The statement about sequences is the case of the
convex hulls of the tails.

The Komlós lemmas in `L²` and `L¹`, for functions with values in a Hilbert space and with
convergence in norm, are in `TauCeti.MeasureTheory.Function.Lp.Komlos`.

## Main results

* `Antitone.exists_forall_mem_ae_tendsto_of_convex`: for an s-finite measure, a decreasing sequence
  of nonempty convex sets of almost everywhere measurable functions with values in `[0, ∞]` has a
  selection converging almost everywhere.
* `TauCeti.komlos_ennreal`: the Komlós lemma for an s-finite measure and a sequence of almost
  everywhere measurable functions with values in `[0, ∞]`.

## References

* F. Delbaen, W. Schachermayer, *A general version of the fundamental theorem of asset pricing*,
  Math. Ann. 300 (1994), 463–520, Lemma A1.1.
* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043, Lemma 2.8.
* J. Komlós, *A generalization of a problem of Steinhaus*, Acta Math. Acad. Sci. Hungar. 18
  (1967), 217–229.
-/

public section

open ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The case of a finite measure of `Antitone.exists_forall_mem_ae_tendsto_of_convex`, without the
measurability of the limit. -/
private lemma exists_forall_mem_ae_exists_tendsto [IsFiniteMeasure P] {K : ℕ → Set (Ω → ℝ≥0∞)}
    (hK : Antitone K) (hconv : ∀ n, Convex ℝ≥0∞ (K n)) (hne : ∀ n, (K n).Nonempty)
    (hmeas : ∀ Y ∈ K 0, AEMeasurable Y P) :
    ∃ Y : ℕ → Ω → ℝ≥0∞, (∀ n, Y n ∈ K n) ∧
      ∀ᵐ ω ∂P, ∃ z, Tendsto (Y · ω) atTop (𝓝 z) := by
  -- the classes in `L²` of the functions `e^{-Y}` for `Y ∈ K n`
  let D (n : ℕ) : Set (Lp ℝ 2 P) := {f | ∃ Y ∈ K n, f =ᵐ[P] fun ω ↦ (expNeg (Y ω) : ℝ)}
  have hbound (Y : Ω → ℝ≥0∞) : ∀ᵐ ω ∂P, ‖(expNeg (Y ω) : ℝ)‖ ≤ 1 := .of_forall fun ω ↦ by
    simpa using expNeg_le_one (Y ω)
  have hmem {n : ℕ} {Y : Ω → ℝ≥0∞} (hY : Y ∈ K n) :
      ∃ f ∈ D n, f =ᵐ[P] fun ω ↦ (expNeg (Y ω) : ℝ) := by
    have hY_mem : MemLp (fun ω ↦ (expNeg (Y ω) : ℝ)) 2 P := .of_bound
      (measurable_expNeg.comp_aemeasurable
        (hmeas Y (hK n.zero_le hY))).coe_nnreal_real.aestronglyMeasurable 1 (hbound Y)
    exact ⟨hY_mem.toLp _, ⟨Y, hY, hY_mem.coeFn_toLp⟩, hY_mem.coeFn_toLp⟩
  obtain ⟨x, hxD, hx⟩ : ∃ x : ℕ → Lp ℝ 2 P, (∀ n, x n ∈ D n) ∧ CauchySeq x := by
    have hanti : Antitone D := fun m n hmn f ⟨Y, hY, hf⟩ ↦ ⟨Y, hK hmn hY, hf⟩
    refine hanti.exists_forall_mem_cauchySeq_of_norm_sq_le_inner
      (C := P.real univ ^ (2 : ℝ≥0∞).toReal⁻¹ * 1) (fun n ↦ ?_) ?_
    · obtain ⟨f, hfD, hf⟩ := hmem (hne n).some_mem
      refine ⟨f, hfD, Lp.norm_le_of_ae_bound zero_le_one ?_⟩
      filter_upwards [hf, hbound (hne n).some] with ω h h'
      rwa [h]
    · rintro n f ⟨Y, hY, hf⟩ f' ⟨Y', hY', hf'⟩
      obtain ⟨g, hg, hgZ⟩ := hmem (hconv n hY hY' zero_le zero_le ENNReal.inv_two_add_inv_two)
      refine ⟨g, hg, le_of_eq ?_⟩
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf, hf', hgZ] with ω h h' hZ
      rw [h, h', hZ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      simpa [mul_comm] using congrArg NNReal.toReal (expNeg_midpoint_sq (Y ω) (Y' ω))
  choose Y hYK hxY using hxD
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hx
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  refine ⟨fun n ↦ Y (φ n), fun n ↦ hK (hφ.le_apply) (hYK (φ n)), ?_⟩
  filter_upwards [hlim, ae_all_iff.2 hxY] with ω hω hY
  simp only [hY] at hω
  have hemb := NNReal.isClosedEmbedding_coe.comp isClosedEmbedding_expNeg
  obtain ⟨z, hz⟩ := hemb.isClosed_range.mem_of_tendsto hω (.of_forall fun n ↦ mem_range_self _)
  exact ⟨z, hemb.tendsto_nhds_iff.2 (hz ▸ hω)⟩

/-- **Komlós lemma for decreasing convex sets.** Let `K n` be a decreasing sequence of nonempty
convex sets of almost everywhere measurable functions with values in `[0, ∞]`, and `P` an s-finite
measure. There are functions `Y n ∈ K n` which converge `P`-almost everywhere. The limit `Z` may
take the value `∞`. -/
theorem _root_.Antitone.exists_forall_mem_ae_tendsto_of_convex [SFinite P]
    {K : ℕ → Set (Ω → ℝ≥0∞)} (hK : Antitone K) (hconv : ∀ n, Convex ℝ≥0∞ (K n))
    (hne : ∀ n, (K n).Nonempty) (hmeas : ∀ Y ∈ K 0, AEMeasurable Y P) :
    ∃ (Y : ℕ → Ω → ℝ≥0∞) (Z : Ω → ℝ≥0∞), (∀ n, Y n ∈ K n) ∧ Measurable Z ∧
      ∀ᵐ ω ∂P, Tendsto (Y · ω) atTop (𝓝 (Z ω)) := by
  obtain ⟨Y, hYK, hY⟩ := exists_forall_mem_ae_exists_tendsto (P := P.toFinite) hK hconv hne
    fun Y hY ↦ (hmeas Y hY).mono_ac (toFinite_absolutelyContinuous P)
  obtain ⟨Z, hZ, hlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n ↦ hmeas _ (hK n.zero_le (hYK n))) ((absolutelyContinuous_toFinite P).ae_le hY)
  exact ⟨Y, Z, hYK, hZ, hlim⟩

/-- **Komlós lemma for functions with values in `[0, ∞]`** (Delbaen–Schachermayer). For every
sequence `X` of almost everywhere measurable functions with values in `[0, ∞]` and every s-finite
measure `P`, there are convex combinations `Y n` of `X n, X (n + 1), …` which converge `P`-almost
everywhere. No integrability or boundedness is assumed, and the limit `Z` may take the value
`∞`. -/
theorem komlos_ennreal [SFinite P] {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P) :
    ∃ (Y : ℕ → Ω → ℝ≥0∞) (Z : Ω → ℝ≥0∞),
      (∀ n, Y n ∈ convexHull ℝ≥0∞ (range fun m ↦ X (n + m))) ∧ Measurable Z ∧
      ∀ᵐ ω ∂P, Tendsto (Y · ω) atTop (𝓝 (Z ω)) := by
  have hmeas : Convex ℝ≥0∞ {Y : Ω → ℝ≥0∞ | AEMeasurable Y P} :=
    fun Y hY Y' hY' a b _ _ _ ↦ (hY.const_smul a).add (hY'.const_smul b)
  have hanti : Antitone fun n ↦ convexHull ℝ≥0∞ (range fun m ↦ X (n + m)) := by
    refine fun n n' hn ↦ convexHull_mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨n' - n + m, by simp [← add_assoc, Nat.add_sub_cancel' hn]⟩
  exact hanti.exists_forall_mem_ae_tendsto_of_convex (fun n ↦ convex_convexHull ℝ≥0∞ _)
    (fun n ↦ (range_nonempty _).convexHull)
    fun Y hY ↦ convexHull_min (range_subset_iff.2 fun m ↦ hX _) hmeas hY

end TauCeti
