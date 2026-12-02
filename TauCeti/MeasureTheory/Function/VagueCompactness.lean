/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Order.Filter.AtTopBot

/-!
# Vague compactness of sequences of functions bounded in `L¹` on compact sets

Let `μ` be a Borel measure on a locally compact, σ-compact, metrizable space, and let `f k` be a
sequence of functions with values in a finite-dimensional real normed space `F` whose integrals
`∫_K ‖f k‖ dμ` over every compact set `K` are bounded independently of `k`. Then a subsequence
converges vaguely: along it, `∫ g • f k dμ` converges for every continuous compactly supported
real function `g` (`TauCeti.exists_subseq_tendsto_integral_smul_of_iSup_lintegral_ne_top`).

This is the signed and vector-valued form of the vague compactness of positive measures with
uniformly bounded masses on compact sets
(`TauCeti.exists_subseq_tendsto_integral_of_iSup_measure_ne_top`). For a real function, the
positive and negative parts of `f k` are densities of two such sequences of positive measures,
and a subsequence of a subsequence makes both converge. A function with values in `F` has
finitely many coordinates in a basis of `F`, each bounded in `L¹` on compact sets, and
finitely many further subsequences make all of them converge
(`TauCeti.extraction_forall_mem_finset`).

A typical use is the extraction of a weak limit of currents from a uniform mass bound: the
coefficients of the currents `ζ ↦ ∫ ω k ∧ ζ` of forms `ω k` are bounded in `L¹` on compact sets,
so along a subsequence the currents converge on all compactly supported continuous, in particular
smooth, test forms.

## Main results

* `TauCeti.exists_subseq_tendsto_integral_smul_of_iSup_lintegral_ne_top`: a sequence of functions
  with values in a finite-dimensional space, bounded in `L¹` on compact sets, has a subsequence
  along which `∫ g • f k dμ` converges for every `g : C_c(α, ℝ)`.
-/

public section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [MetrizableSpace α]
  {μ : Measure α}

/-- Measures with densities dominated by `‖f k‖`, where `f` is bounded in `L¹` on compact sets,
have uniformly bounded masses on compact sets. -/
private theorem iSup_withDensity_ne_top {f : ℕ → α → ℝ}
    (hbound : ∀ K, IsCompact K → ⨆ k, ∫⁻ x in K, ‖f k x‖ₑ ∂μ ≠ ∞) {h : ℕ → α → ℝ≥0}
    (hh : ∀ k x, h k x ≤ ‖f k x‖₊) {K : Set α} (hK : IsCompact K) :
    ⨆ ν ∈ range fun k ↦ μ.withDensity fun x ↦ (h k x : ℝ≥0∞), ν K ≠ ∞ := by
  rw [iSup_range]
  refine ne_top_of_le_ne_top (hbound K hK) (iSup_mono fun k ↦ ?_)
  rw [withDensity_apply _ hK.measurableSet]
  exact lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hh k x)

/-- The real case of `TauCeti.exists_subseq_tendsto_integral_smul_of_iSup_lintegral_ne_top`. -/
private theorem exists_subseq_tendsto_integral_mul [LocallyCompactSpace α] [SigmaCompactSpace α]
    {f : ℕ → α → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hbound : ∀ K, IsCompact K → ⨆ k, ∫⁻ x in K, ‖f k x‖ₑ ∂μ ≠ ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : C_c(α, ℝ), ∃ L : ℝ,
      Tendsto (fun k ↦ ∫ x, g x * f (φ k) x ∂μ) atTop (𝓝 L) := by
  -- The positive and negative parts of `f k`, as densities with respect to `μ`.
  set p : ℕ → α → ℝ≥0 := fun k x ↦ (f k x).toNNReal
  set n : ℕ → α → ℝ≥0 := fun k x ↦ (-f k x).toNNReal
  have hp (k x) : p k x ≤ ‖f k x‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact max_le (le_abs_self _) (norm_nonneg _)
  have hn (k x) : n k x ≤ ‖f k x‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact max_le (neg_le_abs _) (norm_nonneg _)
  -- `∫ g f k` is the difference of the integrals of `g` against the two density measures.
  have key (k) (g : C_c(α, ℝ)) : ∫ x, g x * f k x ∂μ =
      ∫ x, g x ∂μ.withDensity (fun x ↦ (p k x : ℝ≥0∞)) -
        ∫ x, g x ∂μ.withDensity (fun x ↦ (n k x : ℝ≥0∞)) := by
    have hint (h : α → ℝ≥0) (hh : ∀ x, h x ≤ ‖f k x‖₊) (hm : AEMeasurable h μ) :
        Integrable (fun x ↦ h x • g x) μ := by
      have : IsFiniteMeasureOnCompacts (μ.withDensity fun x ↦ (h x : ℝ≥0∞)) := ⟨fun K hK ↦ by
        rw [withDensity_apply _ hK.measurableSet]
        refine (lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hh x)).trans_lt
          (lt_of_le_of_lt ?_ (hbound K hK).lt_top)
        exact le_iSup (fun k ↦ ∫⁻ x in K, ‖f k x‖ₑ ∂μ) k⟩
      exact (integrable_withDensity_iff_integrable_smul₀ hm).1
        (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
    have hpm : AEMeasurable (p k) μ := (hf k).aemeasurable.real_toNNReal
    have hnm : AEMeasurable (n k) μ := (hf k).aemeasurable.neg.real_toNNReal
    rw [integral_withDensity_eq_integral_smul₀ hpm, integral_withDensity_eq_integral_smul₀ hnm,
      ← integral_sub (hint _ (hp k) hpm) (hint _ (hn k) hnm)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [p, n, NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul]
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self, mul_comm]
  -- Extract vague limits of the positive parts, then of the negative parts.
  have hbound' (ψ : ℕ → ℕ) (K : Set α) (hK : IsCompact K) :
      ⨆ k, ∫⁻ x in K, ‖f (ψ k) x‖ₑ ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (hbound K hK) (iSup_comp_le (fun k ↦ ∫⁻ x in K, ‖f k x‖ₑ ∂μ) ψ)
  obtain ⟨ν₁, φ₁, -, hφ₁, -, h₁⟩ := exists_subseq_tendsto_integral_of_iSup_measure_ne_top
    (fun k ↦ μ.withDensity fun x ↦ (p k x : ℝ≥0∞))
    (fun K hK ↦ iSup_withDensity_ne_top hbound hp hK) (.of_forall fun k ↦ mem_range_self k)
  obtain ⟨ν₂, φ₂, -, hφ₂, -, h₂⟩ := exists_subseq_tendsto_integral_of_iSup_measure_ne_top
    (fun k ↦ μ.withDensity fun x ↦ (n (φ₁ k) x : ℝ≥0∞))
    (fun K hK ↦ iSup_withDensity_ne_top (f := f ∘ φ₁) (hbound' φ₁) (fun k ↦ hn (φ₁ k)) hK)
    (.of_forall fun k ↦ mem_range_self k)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun g ↦ ⟨_, (((h₁ g).comp hφ₂.tendsto_atTop).sub
    (h₂ g)).congr fun k ↦ (key _ g).symm⟩⟩

/-- **Vague compactness of sequences bounded in `L¹` on compact sets.** Let `μ` be a Borel
measure on a locally compact, σ-compact, metrizable space, and let `f k` be a sequence of
a.e.-strongly measurable functions with values in a finite-dimensional real normed space whose
integrals `∫_K ‖f k‖ dμ` over each compact set `K` are bounded independently of `k`. Then there is
a subsequence `φ` along which `∫ g • f (φ k) dμ` converges for every continuous compactly
supported real function `g`. -/
theorem exists_subseq_tendsto_integral_smul_of_iSup_lintegral_ne_top [LocallyCompactSpace α]
    [SigmaCompactSpace α] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ℕ → α → F}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hbound : ∀ K, IsCompact K → ⨆ k, ∫⁻ x in K, ‖f k x‖ₑ ∂μ ≠ ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : C_c(α, ℝ), ∃ L : F,
      Tendsto (fun k ↦ ∫ x, g x • f (φ k) x ∂μ) atTop (𝓝 L) := by
  have := FiniteDimensional.completeSpace ℝ F
  -- The coordinates `c i` of `F` in a basis.
  set e := (Module.finBasis ℝ F).equivFunL
  let c (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (e : F →L[ℝ] Fin (Module.finrank ℝ F) → ℝ)
  -- Along every subsequence the coordinates of `f k` are bounded in `L¹` on compact sets.
  have hc (i) (ψ : ℕ → ℕ) (K : Set α) (hK : IsCompact K) :
      ⨆ k, ∫⁻ x in K, ‖c i (f (ψ k) x)‖ₑ ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (eNorm_ne_top (x := c i)) (hbound K hK)) ?_
    rw [ENNReal.mul_iSup]
    refine (iSup_mono fun k ↦ ?_).trans
      (iSup_comp_le (fun k ↦ ‖c i‖ₑ * ∫⁻ x in K, ‖f k x‖ₑ ∂μ) ψ)
    rw [← lintegral_const_mul' _ _ (eNorm_ne_top (x := c i))]
    exact lintegral_mono fun x ↦ (c i).le_opENorm _
  -- A subsequence along which every coordinate converges vaguely.
  obtain ⟨φ, hφ, hconv⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun i φ ↦ ∀ g : C_c(α, ℝ), ∃ L,
      Tendsto (fun k ↦ ∫ x, g x * c i (f (φ k) x) ∂μ) atTop (𝓝 L))
    (fun i _ φ _ ↦ exists_subseq_tendsto_integral_mul (f := fun k x ↦ c i (f (φ k) x))
      (fun k ↦ (c i).continuous.comp_aestronglyMeasurable (hf (φ k))) (hc i φ))
    fun i _ φ ψ hψ h g ↦ (h g).imp fun L hL ↦ hL.comp hψ.tendsto_atTop
  refine ⟨φ, hφ, fun g ↦ ?_⟩
  choose L hL using fun i ↦ hconv i (Finset.mem_univ i) g
  refine ⟨e.symm L, ((e.symm.continuous.tendsto L).comp (tendsto_pi_nhds.2 hL)).congr
    fun k ↦ ?_⟩
  -- The coordinates of `∫ g • f k` are the integrals of `g` times the coordinates of `f k`.
  have hloc : LocallyIntegrable (f (φ k)) μ := locallyIntegrable_iff.2 fun K hK ↦
    ⟨(hf (φ k)).restrict, lt_of_le_of_lt (le_iSup (fun k ↦ ∫⁻ x in K, ‖f k x‖ₑ ∂μ) (φ k))
      (hbound K hK).lt_top⟩
  have hint := hloc.integrable_smul_left_of_hasCompactSupport g.continuous g.hasCompactSupport
  rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_eq]
  funext i
  have := (c i).integral_comp_comm hint
  simp only [map_smul, smul_eq_mul] at this
  exact this

end TauCeti
