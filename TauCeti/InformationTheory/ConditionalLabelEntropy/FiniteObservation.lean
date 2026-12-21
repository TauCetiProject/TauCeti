/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Mass
import TauCeti.MeasureTheory.MeasurableSpace.FiniteLabels

/-!
# Approximating entropy by finite observations

The first `n` bits of a measurable injection into Cantor space give
finite observations. Their atoms decrease to the exact observed atom.
Fatou's lemma transfers any common upper bound to the full entropy.
-/

public section

open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {b : X → Z}

/-- To bound a conditional entropy it suffices to bound the entropy
of every finite observation of the target label. -/
theorem conditionalLabelEntropy_le_of_forall_comp_le (hb : Measurable b) (ha : Measurable a)
    {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (p : Z → Fin n → Bool), Measurable p →
      conditionalLabelEntropy μ (p ∘ b) a ≤ c) :
    conditionalLabelEntropy μ b a ≤ c := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  let p := mapNatBoolPrefix Z
  have hp (n : ℕ) : Measurable (p n) := measurable_mapNatBoolPrefix Z n
  let f (n : ℕ) (x : X) := atomInformation (conditionalMass μ (p n ∘ b) a x)
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_atomInformation.comp (measurable_conditionalMass ((hp n).comp hb) ha)
  have ht (x : X) : Tendsto (fun n ↦ f n x) atTop
      (𝓝 (atomInformation (conditionalMass μ b a x))) := by
    let s (n : ℕ) := (p n ∘ b) ⁻¹' {p n (b x)}
    have hm : Antitone s := fun _ _ hij ↦
      preimage_mono (f := b) (antitone_preimage_mapNatBoolPrefix Z (b x) hij)
    have he : ⋂ n, s n = b ⁻¹' {b x} := by
      simp only [s, p, preimage_comp, ← preimage_iInter, iInter_preimage_mapNatBoolPrefix]
    dsimp only [f]
    simp_rw [conditionalMass_def]
    rw [← he]
    have ht := tendsto_measure_iInter_atTop (μ := conditionalMeasure μ a x) (s := s)
      (fun n ↦ (((hp n).comp hb) (measurableSet_singleton (p n (b x)))).nullMeasurableSet)
      hm ⟨0, measure_ne_top _ _⟩
    exact (continuous_atomInformation.tendsto _).comp ht
  rw [conditionalLabelEntropy_eq_lintegral_mass ha hb]
  calc
    _ = ∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ :=
      lintegral_congr fun x ↦ (ht x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le hf
    _ ≤ c := liminf_le_of_frequently_le <|
      (Eventually.of_forall fun n ↦ by
        have hn := h n (p n) (hp n)
        rwa [conditionalLabelEntropy_eq_lintegral_mass ha ((hp n).comp hb)] at hn).frequently

end TauCeti
