/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LineEnsemble.AvoidingBridge
public import TauCeti.Probability.LineEnsemble.Restriction
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.ConditionalProbability

/-!
# Affine changes of line ensembles and avoiding Brownian bridges

Multiply all curves of a line configuration by a constant `c` and add the same continuous function
of time `φ` to each of them. For `c > 0` this preserves the ordering of the curves. If moreover `φ`
is an affine function `t ↦ α + γ * t`, it turns a Brownian bridge of rate `θ` into a Brownian bridge
of rate `c ^ 2 * θ` between the transformed end values. So avoiding bridges become avoiding bridges
between the transformed barriers.

## Main definitions

* `TauCeti.affineTransformLines`: the configuration `c * L (i, t) + φ t`.
* `TauCeti.affineTransformLinesHomeomorph`: this transformation as a homeomorphism, for `c ≠ 0`.
* `TauCeti.affineTime`: the affine function of time `t ↦ α + γ * t`.

## Main results

* `TauCeti.affineTransformLines_mem_avoidingEvent_iff`: the effect on the avoiding event.
* `TauCeti.map_affineTransformLines_avoidingBridgeMeasure`: the effect on avoiding Brownian bridges.

## References

* I. Corwin, A. Hammond, *Brownian Gibbs property for Airy line ensembles*, Invent. Math. 195
  (2014), Definitions 2.1–2.3.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

section Configurations

variable {ι : Type*} [TopologicalSpace ι] {T : Type*} [TopologicalSpace T] {c : ℝ}

/-- The line configuration `c * L (i, t) + φ t`: every curve is multiplied by `c`, and the same
function of time is added to it. -/
def affineTransformLines (c : ℝ) (φ : C(T, ℝ)) (L : C(ι × T, ℝ)) : C(ι × T, ℝ) :=
  c • L + φ.comp .snd

/-- The values of the transformed configuration. -/
@[simp]
theorem affineTransformLines_apply (c : ℝ) (φ : C(T, ℝ)) (L : C(ι × T, ℝ)) (p : ι × T) :
    affineTransformLines c φ L p = c * L p + φ p.2 := (rfl)

/-- The transformation of configurations is continuous. -/
@[fun_prop]
theorem continuous_affineTransformLines (c : ℝ) (φ : C(T, ℝ)) :
    Continuous (affineTransformLines (ι := ι) c φ) :=
  (continuous_const_smul c).add continuous_const

/-- The transformation commutes with the restriction to some curves and times. -/
@[simp]
theorem restrictBlock_affineTransformLines {Λ Λ' : Set T} (K : Set ι) (h : Λ' ⊆ Λ) (c : ℝ)
    (φ : C(Λ, ℝ)) (L : C(ι × Λ, ℝ)) :
    restrictBlock K h (affineTransformLines c φ L) =
      affineTransformLines c (φ.comp (.inclusion h)) (restrictBlock K h L) := by
  ext p
  simp [ContinuousMap.inclusion]

/-- The transformation commutes with the restriction in time. -/
@[simp]
theorem restrictTime_affineTransformLines {Λ Λ' : Set T} (h : Λ' ⊆ Λ) (c : ℝ) (φ : C(Λ, ℝ))
    (L : C(ι × Λ, ℝ)) :
    restrictTime h (affineTransformLines c φ L) =
      affineTransformLines c (φ.comp (.inclusion h)) (restrictTime h L) := by
  ext p
  simp [ContinuousMap.inclusion]

/-- For `c ≠ 0` the transformation is a homeomorphism of the space of line configurations. -/
noncomputable def affineTransformLinesHomeomorph (hc : c ≠ 0) (φ : C(T, ℝ)) :
    C(ι × T, ℝ) ≃ₜ C(ι × T, ℝ) :=
  (Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addRight (φ.comp .snd))

/-- The homeomorphism is given by `affineTransformLines`. -/
@[simp]
theorem coe_affineTransformLinesHomeomorph (hc : c ≠ 0) (φ : C(T, ℝ)) :
    ⇑(affineTransformLinesHomeomorph (ι := ι) hc φ) = affineTransformLines c φ := (rfl)

/-- The inverse homeomorphism is of the same form. -/
@[simp]
theorem coe_affineTransformLinesHomeomorph_symm (hc : c ≠ 0) (φ : C(T, ℝ)) :
    ⇑(affineTransformLinesHomeomorph (ι := ι) hc φ).symm =
      affineTransformLines c⁻¹ (-(c⁻¹ • φ)) := by
  ext L p
  obtain ⟨M, rfl⟩ := (affineTransformLinesHomeomorph hc φ).surjective L
  rw [Homeomorph.symm_apply_apply]
  simp only [coe_affineTransformLinesHomeomorph, affineTransformLines_apply,
    neg_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The transformation is undone by another one of the same form. -/
theorem affineTransformLines_inv_comp_affineTransformLines (hc : c ≠ 0) (φ : C(T, ℝ)) :
    affineTransformLines (ι := ι) c⁻¹ (-(c⁻¹ • φ)) ∘ affineTransformLines c φ = id := by
  simpa using (affineTransformLinesHomeomorph (ι := ι) hc φ).symm_comp_self

/-- For `c ≠ 0` the transformation is a measurable embedding. -/
theorem measurableEmbedding_affineTransformLines (hc : c ≠ 0) (φ : C(T, ℝ)) :
    MeasurableEmbedding (affineTransformLines (ι := ι) c φ) := by
  simpa using (affineTransformLinesHomeomorph (ι := ι) hc φ).measurableEmbedding

/-- Multiplication by a positive constant and addition of one function of time preserve strict
ordering. -/
@[simp]
theorem isStrictlyOrdered_affineTransformLines_iff [Preorder ι] (hc : 0 < c) (φ : C(T, ℝ))
    {L : C(ι × T, ℝ)} : (affineTransformLines c φ L).IsStrictlyOrdered ↔ L.IsStrictlyOrdered := by
  rw [affineTransformLines, ContinuousMap.isStrictlyOrdered_add_comp_snd_iff,
    ContinuousMap.isStrictlyOrdered_smul_iff hc]

/-- The transformed configuration avoids the transformed barriers if and only if the original
configuration avoids the original barriers. -/
theorem affineTransformLines_mem_avoidingEvent_iff [Preorder ι] (hc : 0 < c) (φ : C(T, ℝ))
    {f g : T → EReal} {L : C(ι × T, ℝ)} :
    affineTransformLines c φ L ∈ avoidingEvent (fun t ↦ c * f t + φ t) (fun t ↦ c * g t + φ t) ↔
      L ∈ avoidingEvent f g := by
  have hmono (d : ℝ) : StrictMono fun z : EReal ↦ (c : EReal) * z + d := fun z w hzw ↦
    EReal.add_lt_add_right_coe
      ((lt_iff_lt_of_le_iff_le (EReal.coe_mul_le_coe_mul_iff hc _ _)).2 hzw) d
  have hval (p : ι × T) : ((affineTransformLines c φ L p : ℝ) : EReal) = c * L p + φ p.2 := by
    rw [affineTransformLines_apply, EReal.coe_add, EReal.coe_mul]
  simp only [mem_avoidingEvent, isStrictlyOrdered_affineTransformLines_iff hc, hval,
    (hmono _).lt_iff_lt]

end Configurations

section AffineTime

variable {Λ Λ' : Set ℝ}

/-- The affine function of time `t ↦ α + γ * t` on the set of times `Λ`. -/
def affineTime (Λ : Set ℝ) (α γ : ℝ) : C(Λ, ℝ) := ⟨fun t ↦ α + γ * t, by fun_prop⟩

/-- The values of the affine function. -/
@[simp]
theorem affineTime_apply (α γ : ℝ) (t : Λ) : affineTime Λ α γ t = α + γ * t := (rfl)

/-- The restriction of an affine function of time to fewer times. -/
@[simp]
theorem affineTime_comp_inclusion (h : Λ' ⊆ Λ) (α γ : ℝ) :
    (affineTime Λ α γ).comp (.inclusion h) = affineTime Λ' α γ := by
  ext t
  simp

end AffineTime

section Bridges

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] {c : ℝ}

/-- The transformation turns a configuration of bridges of rate `θ` into one of bridges of rate
`c ^ 2 * θ` between the transformed end values. -/
theorem affineTransformLines_bridgeEnsemble (hc : 0 ≤ c) (a b θ α γ : ℝ) (x y : ι → ℝ)
    (X : ι → C(unitInterval, ℝ)) :
    affineTransformLines c (affineTime _ α γ) (bridgeEnsemble a b θ x y X) =
      bridgeEnsemble a b (c ^ 2 * θ) (fun i ↦ c * x i + (α + γ * a))
        (fun i ↦ c * y i + (α + γ * b)) X := by
  ext ⟨i, t, ht⟩
  have hsqrt : √(c ^ 2 * θ * (b - a)) = c * √(θ * (b - a)) := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  simp only [affineTransformLines_apply, affineTime_apply, bridgeEnsemble_apply, bridgePath_apply,
    hsqrt]
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hab
  · obtain rfl : t = a := le_antisymm ht.2 ht.1
    simp
  · have : b - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp
    ring

/-- **Affine changes of avoiding Brownian bridges.** Multiplying the curves by `c > 0` and adding
`α + γ * t` turns the avoiding law of rate `θ` into the avoiding law of rate `c ^ 2 * θ` with
transformed end values and barriers. -/
theorem map_affineTransformLines_avoidingBridgeMeasure [Fintype ι] [Preorder ι] (hc : 0 < c)
    (a b θ α γ : ℝ) (x y : ι → ℝ) (f g : Icc a b → EReal) :
    (avoidingBridgeMeasure a b θ x y f g).map (affineTransformLines c (affineTime _ α γ)) =
      avoidingBridgeMeasure a b (c ^ 2 * θ) (fun i ↦ c * x i + (α + γ * a))
        (fun i ↦ c * y i + (α + γ * b)) (fun t ↦ c * f t + (α + γ * t : ℝ))
        (fun t ↦ c * g t + (α + γ * t : ℝ)) := by
  have hpre : avoidingEvent (ι := ι) f g =
      affineTransformLines c (affineTime _ α γ) ⁻¹' avoidingEvent
        (fun t ↦ c * f t + (α + γ * t : ℝ)) (fun t ↦ c * g t + (α + γ * t : ℝ)) := by
    ext L
    simpa only [mem_preimage, affineTime_apply] using
      (affineTransformLines_mem_avoidingEvent_iff hc (affineTime _ α γ)).symm
  rw [avoidingBridgeMeasure_def, avoidingBridgeMeasure_def, hpre,
    (measurableEmbedding_affineTransformLines hc.ne' _).map_cond_preimage,
    ← (hasLaw_bridgeEnsemble a b θ x y).map_eq, ← (hasLaw_bridgeEnsemble a b _ _ _).map_eq,
    Measure.map_map (continuous_affineTransformLines _ _).measurable
      (continuous_bridgeEnsemble _ _ _ _ _).measurable]
  congr 2
  exact funext (affineTransformLines_bridgeEnsemble hc.le a b θ α γ x y)

end Bridges

end TauCeti
