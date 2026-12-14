/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.SimpleFunc.PrescribedRange

/-!
# Testing Fourier bounds on simple functions

A Fourier bound on a complex Banach space can be checked on simple functions with finite measure
support whose values come from a prescribed dense range. The Fourier integral is continuous
under `L¹` approximation, and Fatou's lemma passes the estimate to the limit, including an
infinite target exponent.
-/

public section

open Filter MeasureTheory
open scoped ENNReal FourierTransform NNReal Topology

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [Zero Y] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ≥0}

/-- For a finite source exponent, a Fourier bound follows from the estimate on postcompositions
of simple functions with finite measure support by a zero-preserving map with dense range. -/
theorem fourierBound_of_forall_simpleFunc_map (hp : p ≠ ∞) (L : Y → X) (hL : DenseRange L)
    (hL₀ : L 0 = 0)
    (h : ∀ u : SimpleFunc V Y, volume (Function.support u) < ∞ →
      eLpNorm (𝓕 ⇑(u.map L)) q volume ≤ A * eLpNorm (u.map L) p volume) :
    FourierBound X V p q A := by
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun f hf _ ↦ ?_
  refine (memLp_one_iff_integrable.2 hf).eLpNorm_le_of_forall_simpleFunc ENNReal.one_ne_top
    (S := fun g ↦ 𝓕 g) (C := A) (fun g hg ↦ ?_) fun g hg hgf ↦
      .of_forall fun ξ ↦ (hf.tendstoUniformly_fourier
        (fun n ↦ memLp_one_iff_integrable.1 (hg n)) hgf).tendsto_at ξ
  have hgi := memLp_one_iff_integrable.1 hg
  have hs := g.measure_support_lt_top_of_integrable hgi
  obtain ⟨u, hsu, hu⟩ := g.exists_seq_map_tendsto_eLpNorm_sub hs L hL hL₀
  have hfin (n : ℕ) : volume (Function.support (u n)) < ∞ := (measure_mono (hsu n)).trans_lt hs
  have hi (n : ℕ) : Integrable ((u n).map L) :=
    ((SimpleFunc.finMeasSupp_iff_support.2 (hfin n)).map hL₀).integrable
  have hF := hgi.tendstoUniformly_fourier hi (hu 1)
  have hnorm : Tendsto (fun n ↦ eLpNorm ((u n).map L) p volume) atTop (𝓝 (eLpNorm g p volume)) := by
    have h' := (hu p).congr fun n ↦ eLpNorm_sub_comm ..
    simpa only [sub_zero] using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0) h'
  calc eLpNorm (𝓕 ⇑g) q volume
      ≤ atTop.liminf (fun n ↦ eLpNorm (𝓕 ⇑((u n).map L)) q volume) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (hi n).continuous_fourier.aestronglyMeasurable)
          _ hgi.continuous_fourier.aestronglyMeasurable (.of_forall fun ξ ↦ hF.tendsto_at ξ)
    _ ≤ atTop.liminf (fun n ↦ (A : ℝ≥0∞) * eLpNorm ((u n).map L) p volume) :=
        liminf_le_liminf (.of_forall fun n ↦ h (u n) (hfin n))
    _ = _ := (ENNReal.Tendsto.const_mul hnorm (Or.inr ENNReal.coe_ne_top)).liminf_eq

end TauCeti
