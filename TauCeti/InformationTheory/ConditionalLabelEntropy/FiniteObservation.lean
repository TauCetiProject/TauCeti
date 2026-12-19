/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Mass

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

/-- Atom information is continuous, including at mass zero.
It vanishes on the interval from one to infinity. -/
theorem continuous_atomInformation : Continuous atomInformation := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p = ∞
  · subst p
    have hc : ContinuousAt (fun _ : ℝ≥0∞ ↦ (0 : ℝ≥0∞)) ∞ := continuousAt_const
    apply hc.congr
    filter_upwards [lt_mem_nhds ENNReal.one_lt_top] with q hq
    rw [atomInformation_of_ne_zero (zero_lt_one.trans hq).ne']
    by_cases htop : q = ∞
    · simp [htop]
    have h : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq.le
    exact (ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (Real.log_nonneg h))).symm
  apply (continuous_atomInformation_ofReal.continuousAt.comp (ENNReal.continuousAt_toReal hp)).congr
  filter_upwards [gt_mem_nhds (lt_top_iff_ne_top.mpr hp)] with q hq
  exact congrArg atomInformation (ENNReal.ofReal_toReal hq.ne)

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {b : X → Z}

/-- To bound a conditional entropy it suffices to bound the entropy
of every finite observation of the target label. -/
theorem conditionalLabelEntropy_le_of_finite (hb : Measurable b) (ha : Measurable a)
    {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (p : Z → Fin n → Bool), Measurable p →
      conditionalLabelEntropy μ (p ∘ b) a ≤ c) :
    conditionalLabelEntropy μ b a ≤ c := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [conditionalLabelEntropy_def, Measure.eq_zero_of_isEmpty μ]
  let p (n : ℕ) (z : Z) (i : Fin n) := mapNatBool Z z i
  have hp (n : ℕ) : Measurable (p n) := measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply (i : ℕ)).comp (measurable_mapNatBool Z)
  let f (n : ℕ) (x : X) := atomInformation (conditionalMass μ (p n ∘ b) a x)
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_atomInformation.comp (measurable_conditionalMass ((hp n).comp hb) ha)
  have ht (x : X) : Tendsto (fun n ↦ f n x) atTop
      (𝓝 (atomInformation (conditionalMass μ b a x))) := by
    let s (n : ℕ) := (p n ∘ b) ⁻¹' {p n (b x)}
    have hm : Antitone s := by
      intro i j hij y hy
      apply funext
      intro k
      exact congrFun (show p j (b y) = p j (b x) from hy) ⟨k, k.isLt.trans_le hij⟩
    have he : ⋂ n, s n = b ⁻¹' {b x} := by
      ext y
      rw [mem_iInter, mem_preimage, mem_singleton_iff]
      constructor
      · intro hy
        apply injective_mapNatBool Z
        funext k
        have h' : p (k + 1) (b y) = p (k + 1) (b x) := hy (k + 1)
        exact congrFun h' ⟨k, Nat.lt_succ_self k⟩
      · intro hy n
        exact congrArg (p n) hy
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
