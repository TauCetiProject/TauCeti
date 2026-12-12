/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Count.Basic

/-!
# Translation of Bessel amplitude blocks

In an orbital sum, left and right translations send a rational term `t` to `a * t * b⁻¹`
and change the real integration variable `x` to `ι a * x`. If the translations normalize
both level lattices, the new cutoffs still have orbit sum one. A scalar multiplier of the
kernel therefore passes to the amplitude block, without requiring the cutoffs themselves
to be equivariant.

This is the change of variables in `New.Filling.amplitudeSum_besselU_mul` in
`New/Spanning/Unfolding/AmplitudeSums.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti.Bessel

variable {Γ G : Type*} [Group Γ] [Group G] [MeasurableSpace Γ] [Countable Γ]
  [MeasurableSingletonClass Γ] [MeasurableSpace G] [MeasurableMul G]

/-- The simultaneous translation of a rational term and its integration variable. -/
private def translate (ι : Γ →* G) (a b : Γ) : Γ × G ≃ᵐ Γ × G :=
  let e := (Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)
  MeasurableEquiv.prodCongr ⟨e, measurable_of_countable _, measurable_of_countable _⟩
    (MeasurableEquiv.mulLeft (ι a))

private theorem translate_apply (ι : Γ →* G) (a b : Γ) (p : Γ × G) :
    translate ι a b p = (a * p.1 * b⁻¹, ι a * p.2) := rfl

private theorem measurePreserving_translate (ι : Γ →* G) (a b : Γ) (μ : Measure G)
    [SFinite μ] [IsMulLeftInvariant μ] :
    MeasurePreserving (translate ι a b) (count.prod μ) (count.prod μ) := by
  let e := (Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)
  exact e.measurePreserving_count.prod (measurePreserving_mul_left μ (ι a))

/-- The action of the two level lattices on the term and integration variable. -/
@[instance_reducible]
private def termAction (ι : Γ →* G) (H J : Subgroup Γ) : MulAction (H × J) (Γ × G) where
  smul u p := translate ι u.1 u.2 p
  one_smul p := by
    -- These fields use the unbundled action, so expose the defining translation.
    change translate ι (1 : H) (1 : J) p = p
    simp [translate_apply]
  mul_smul u v p := by
    -- As for the identity field, expose the translation before simplifying.
    change translate ι (u.1 * v.1 : H) (u.2 * v.2 : J) p =
      translate ι u.1 u.2 (translate ι v.1 v.2 p)
    simp [translate_apply, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If the left-right translation by `a` and `b` pulls `F'` back to `c • F`, the
cutoff-weighted integral of `F'` is `c` times that of `F`. The elements `a` and `b` must
normalize `H` and `J`, respectively, and `F'` must be invariant under the action of `H × J`.
The two cutoffs may be chosen independently, as long as each has orbit sum one. -/
theorem integral_amplitude_translate (ι : Γ →* G) (H J : Subgroup Γ) {μ : Measure G}
    [SFinite μ] [IsMulLeftInvariant μ] {a b : Γ}
    (ha : a ∈ Subgroup.normalizer (H : Set Γ)) (hb : b ∈ Subgroup.normalizer (J : Set Γ))
    {α β : Γ × G → ℝ≥0∞} (hα : Measurable α) (hβ : Measurable β)
    (hαsum : ∀ t x, ∑' u : H × J, α (u.1 * t * (u.2 : Γ)⁻¹, ι u.1 * x) = 1)
    (hβsum : ∀ t x, ∑' u : H × J, β (u.1 * t * (u.2 : Γ)⁻¹, ι u.1 * x) = 1)
    {F F' : Γ × G → E} (hF' : Measurable F')
    (hinv : ∀ (u : H) (v : J) t x, F' (u * t * (v : Γ)⁻¹, ι u * x) = F' (t, x))
    {c : ℂ} (htrans : ∀ t x, F' (a * t * b⁻¹, ι a * x) = c • F (t, x)) :
    ∫ p, F' p ∂(count.prod μ).withDensity β = c • ∫ p, F p ∂(count.prod μ).withDensity α := by
  let : MulAction (H × J) (Γ × G) := termAction ι H J
  have : MeasurableSMul₂ (H × J) (Γ × G) :=
    ⟨measurable_from_prod_countable_right fun u ↦ (translate ι u.1 u.2).measurable⟩
  have : SMulInvariantMeasure (H × J) (Γ × G) (count.prod μ) :=
    (smulInvariantMeasure_iff _ _ _).2 fun u _ hs ↦
      (measurePreserving_translate ι u.1 u.2 μ).measure_preimage hs.nullMeasurableSet
  let e := translate ι a b
  let σ := (H.normalizerMonoidHom ⟨a, ha⟩).prodCongr (J.normalizerMonoidHom ⟨b, hb⟩)
  have heq (u : H × J) (p : Γ × G) : e (u • p) = σ u • e p := by
    -- Expose the local action so the coordinate formula for translation applies.
    change e (translate ι u.1 u.2 p) = translate ι (σ u).1 (σ u).2 (e p)
    -- The two coordinates of `σ` are conjugation by `a` and by `b`.
    have hσ₁ : ((σ u).1 : Γ) = a * u.1 * a⁻¹ :=
      H.normalizerMonoidHom_apply_apply_coe ⟨a, ha⟩ u.1
    have hσ₂ : ((σ u).2 : Γ) = b * u.2 * b⁻¹ :=
      J.normalizerMonoidHom_apply_apply_coe ⟨b, hb⟩ u.2
    simp [e, translate_apply, hσ₁, hσ₂, mul_assoc]
  have hcutα : IsOrbitCutoff (count : Measure (H × J)) α :=
    isOrbitCutoff_count_iff.2 ⟨hα, fun p ↦ hαsum p.1 p.2⟩
  have hcutβ : IsOrbitCutoff (count : Measure (H × J)) β :=
    isOrbitCutoff_count_iff.2 ⟨hβ, fun p ↦ hβsum p.1 p.2⟩
  have he : MeasurePreserving e (count.prod μ) (count.prod μ) :=
    measurePreserving_translate ι a b μ
  have hunfold : MeasurePreserving (fun p : (Γ × G) × (H × J) ↦ σ p.2 • e p.1)
      (((count.prod μ).withDensity α).prod count) (count.prod μ) := by
    simpa only [Function.comp_def, heq] using he.comp hcutα.measurePreserving_smul
  have hdist := hcutβ.identDistrib_withDensity_of_measurePreserving
    σ.toEquiv.measurePreserving_count hunfold hF' e.measurable (fun u p ↦ hinv u.1 u.2 p.1 p.2)
  rw [hdist.integral_eq, ← integral_smul]
  exact integral_congr_ae (.of_forall fun p ↦ by simpa [e, translate_apply] using htrans p.1 p.2)

/-- The covariance of a Bessel amplitude coefficient: if the left and right functions
transform by `c` and `d` at the respective real translations, the translated term block has
multiplier `c * star d`. The kernel is extended by zero outside each term block. The formula
applies both when the translation carries `T` to a different block `T'` and when it stabilizes
`T = T'`. Integration uses counting measure in the rational term and the left-invariant measure
in the real variable. -/
theorem integral_amplitude_mul_conj_translate (ι : Γ →* G) (H J : Subgroup Γ)
    {μ : Measure G} [SFinite μ] [IsMulLeftInvariant μ] {a b : Γ}
    (ha : a ∈ Subgroup.normalizer (H : Set Γ)) (hb : b ∈ Subgroup.normalizer (J : Set Γ))
    {β : Γ × G → ℝ≥0∞} (hβ : Measurable β)
    (hβsum : ∀ t x, ∑' u : H × J, β (u.1 * t * (u.2 : Γ)⁻¹, ι u.1 * x) = 1)
    {T T' : Set Γ} (hT : ∀ (u : H) (v : J) t, (u * t * (v : Γ)⁻¹ : Γ) ∈ T' ↔ t ∈ T')
    (htranslate : ∀ t, a * t * b⁻¹ ∈ T' ↔ t ∈ T)
    {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfH : ∀ (u : H) x, f (ι u * x) = f x) (hgJ : ∀ (v : J) x, g (ι v * x) = g x)
    {c d : ℂ} (hfa : ∀ x, f (ι a * x) = c * f x) (hgb : ∀ x, g (ι b * x) = d * g x) :
    (∫ p, {p : Γ × G | p.1 ∈ T'}.indicator (fun p ↦ f p.2 * star (g (ι p.1⁻¹ * p.2))) p
      ∂(count.prod μ).withDensity β) =
    (c * star d) * ∫ p,
      {p : Γ × G | p.1 ∈ T}.indicator (fun p ↦ f p.2 * star (g (ι p.1⁻¹ * p.2))) p
      ∂(count.prod μ).withDensity β := by
  classical
  have hkernel (a b t : Γ) (x : G) : ι (a * t * b⁻¹)⁻¹ * (ι a * x) = ι b * (ι t⁻¹ * x) := by
    simp [mul_assoc]
  refine integral_amplitude_translate ι H J ha hb hβ hβ hβsum hβsum ?_ ?_ ?_
  · have hm : Measurable fun p : Γ × G ↦ ι p.1⁻¹ * p.2 :=
      measurable_from_prod_countable_right fun t ↦ measurable_const_mul (ι t⁻¹)
    have hT' : MeasurableSet T' := (Set.to_countable _).measurableSet
    exact ((hf.comp measurable_snd).mul (continuous_star.measurable.comp (hg.comp hm))).indicator
      (hT'.preimage measurable_fst)
  · intro u v t x
    simp only [Set.indicator, Set.mem_ofPred_eq, hT, hkernel, hfH, hgJ]
  · intro t x
    simp only [Set.indicator, Set.mem_ofPred_eq, htranslate, hkernel, hfa, hgb, smul_eq_mul]
    split_ifs <;> simp [mul_assoc, mul_left_comm]

end TauCeti.Bessel
