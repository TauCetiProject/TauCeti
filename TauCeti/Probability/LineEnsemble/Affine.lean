/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LineEnsemble.AvoidingBridge
public import TauCeti.Probability.LineEnsemble.Restriction
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.ConditionalProbability

/-!
# Affine changes of line ensembles and avoiding Brownian bridges

Multiply all curves of a line configuration by a constant `c` and add the same affine function of
time `t ↦ α + γ * t` to each of them. For `c > 0` this preserves the ordering of the curves, and it
turns a Brownian bridge of rate `θ` into a Brownian bridge of rate `c ^ 2 * θ` between the
transformed end values. So avoiding bridges become avoiding bridges between the transformed
barriers.

## Main definitions

* `TauCeti.affineTransformLines`: the configuration `c * L (i, t) + (α + γ * t)`.
* `TauCeti.affineTransformLinesHomeomorph`: this transformation as a homeomorphism, for `c ≠ 0`.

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

variable {ι : Type*} [TopologicalSpace ι] {Λ : Set ℝ} {c : ℝ}

/-- The line configuration `c * L (i, t) + (α + γ * t)`: every curve is multiplied by `c`, and the
same affine function of time is added to it. -/
def affineTransformLines (c α γ : ℝ) (L : C(ι × Λ, ℝ)) : C(ι × Λ, ℝ) :=
  c • L + (⟨fun t : Λ ↦ α + γ * t, by fun_prop⟩ : C(Λ, ℝ)).comp .snd

/-- The values of the transformed configuration. -/
@[simp]
theorem affineTransformLines_apply (c α γ : ℝ) (L : C(ι × Λ, ℝ)) (p : ι × Λ) :
    affineTransformLines c α γ L p = c * L p + (α + γ * p.2) := (rfl)

/-- The transformation of configurations is continuous. -/
@[fun_prop]
theorem continuous_affineTransformLines (c α γ : ℝ) :
    Continuous (affineTransformLines (ι := ι) (Λ := Λ) c α γ) :=
  (continuous_const_smul c).add continuous_const

/-- The transformation commutes with the restriction to some curves and times. -/
theorem restrictLines_affineTransformLines {Λ' : Set ℝ} (K : Set ι) (h : Λ' ⊆ Λ) (c α γ : ℝ)
    (L : C(ι × Λ, ℝ)) :
    restrictLines K h (affineTransformLines c α γ L) =
      affineTransformLines c α γ (restrictLines K h L) := by
  ext p
  simp

/-- For `c ≠ 0` the transformation is a homeomorphism of the space of line configurations. -/
noncomputable def affineTransformLinesHomeomorph (hc : c ≠ 0) (α γ : ℝ) :
    C(ι × Λ, ℝ) ≃ₜ C(ι × Λ, ℝ) :=
  (Homeomorph.smulOfNeZero c hc).trans
    (Homeomorph.addRight ((⟨fun t : Λ ↦ α + γ * t, by fun_prop⟩ : C(Λ, ℝ)).comp .snd))

/-- The homeomorphism is given by `affineTransformLines`. -/
@[simp]
theorem coe_affineTransformLinesHomeomorph (hc : c ≠ 0) (α γ : ℝ) :
    ⇑(affineTransformLinesHomeomorph (ι := ι) (Λ := Λ) hc α γ) = affineTransformLines c α γ := (rfl)

/-- The inverse homeomorphism is of the same form. -/
@[simp]
theorem coe_affineTransformLinesHomeomorph_symm (hc : c ≠ 0) (α γ : ℝ) :
    ⇑(affineTransformLinesHomeomorph (ι := ι) (Λ := Λ) hc α γ).symm =
      affineTransformLines c⁻¹ (-(c⁻¹ * α)) (-(c⁻¹ * γ)) := by
  ext L p
  obtain ⟨M, rfl⟩ := (affineTransformLinesHomeomorph hc α γ).surjective L
  rw [Homeomorph.symm_apply_apply]
  simp only [coe_affineTransformLinesHomeomorph, affineTransformLines_apply]
  field_simp
  ring

/-- The transformation is undone by another one of the same form. -/
theorem affineTransformLines_inv_comp_affineTransformLines (hc : c ≠ 0) (α γ : ℝ) :
    affineTransformLines (ι := ι) (Λ := Λ) c⁻¹ (-(c⁻¹ * α)) (-(c⁻¹ * γ)) ∘
      affineTransformLines c α γ = id := by
  simpa using (affineTransformLinesHomeomorph (ι := ι) (Λ := Λ) hc α γ).symm_comp_self

/-- For `c ≠ 0` the transformation is a measurable embedding. -/
theorem measurableEmbedding_affineTransformLines (hc : c ≠ 0) (α γ : ℝ) :
    MeasurableEmbedding (affineTransformLines (ι := ι) (Λ := Λ) c α γ) := by
  simpa using (affineTransformLinesHomeomorph (ι := ι) (Λ := Λ) hc α γ).measurableEmbedding

/-- Multiplication by a positive constant and addition of one function of time preserve strict
ordering. -/
@[simp]
theorem isStrictlyOrdered_affineTransformLines_iff [Preorder ι] (hc : 0 < c) (α γ : ℝ)
    {L : C(ι × Λ, ℝ)} : (affineTransformLines c α γ L).IsStrictlyOrdered ↔ L.IsStrictlyOrdered := by
  rw [affineTransformLines, ContinuousMap.isStrictlyOrdered_add_comp_snd_iff,
    ContinuousMap.isStrictlyOrdered_smul_iff hc]

/-- The transformed configuration avoids the transformed barriers if and only if the original
configuration avoids the original barriers. -/
theorem affineTransformLines_mem_avoidingEvent_iff [Preorder ι] (hc : 0 < c) (α γ : ℝ)
    {f g : Λ → EReal} {L : C(ι × Λ, ℝ)} :
    affineTransformLines c α γ L ∈ avoidingEvent (fun t ↦ c * f t + (α + γ * t : ℝ))
        (fun t ↦ c * g t + (α + γ * t : ℝ)) ↔ L ∈ avoidingEvent f g := by
  have hmono (d : ℝ) : StrictMono fun z : EReal ↦ (c : EReal) * z + d := fun z w hzw ↦ by
    have h := EReal.strictMono_div_right_of_pos (b := ((c⁻¹ : ℝ) : EReal))
      (EReal.coe_pos.2 (inv_pos.2 hc)) (EReal.coe_ne_top _) hzw
    simp only [EReal.div_eq_inv_mul, ← EReal.coe_inv, inv_inv] at h
    exact EReal.add_lt_add_right_coe h d
  have hval (p : ι × Λ) : ((affineTransformLines c α γ L p : ℝ) : EReal) =
      c * L p + (α + γ * p.2 : ℝ) := by
    rw [affineTransformLines_apply, EReal.coe_add, EReal.coe_mul]
  simp only [mem_avoidingEvent, isStrictlyOrdered_affineTransformLines_iff hc, hval,
    (hmono _).lt_iff_lt]

end Configurations

section Bridges

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] {c : ℝ}

/-- The transformation turns a configuration of bridges of rate `θ` into one of bridges of rate
`c ^ 2 * θ` between the transformed end values. -/
theorem affineTransformLines_bridgeEnsemble (hc : 0 ≤ c) (a b θ α γ : ℝ) (x y : ι → ℝ)
    (X : ι → C(unitInterval, ℝ)) :
    affineTransformLines c α γ (bridgeEnsemble a b θ x y X) =
      bridgeEnsemble a b (c ^ 2 * θ) (fun i ↦ c * x i + (α + γ * a))
        (fun i ↦ c * y i + (α + γ * b)) X := by
  ext ⟨i, t, ht⟩
  have hsqrt : √(c ^ 2 * θ * (b - a)) = c * √(θ * (b - a)) := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  simp only [affineTransformLines_apply, bridgeEnsemble_apply, bridgePath_apply, hsqrt]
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
    (avoidingBridgeMeasure a b θ x y f g).map (affineTransformLines c α γ) =
      avoidingBridgeMeasure a b (c ^ 2 * θ) (fun i ↦ c * x i + (α + γ * a))
        (fun i ↦ c * y i + (α + γ * b)) (fun t ↦ c * f t + (α + γ * t : ℝ))
        (fun t ↦ c * g t + (α + γ * t : ℝ)) := by
  have hpre : avoidingEvent (ι := ι) f g = affineTransformLines c α γ ⁻¹'
      avoidingEvent (fun t ↦ c * f t + (α + γ * t : ℝ)) (fun t ↦ c * g t + (α + γ * t : ℝ)) := by
    ext L
    exact (affineTransformLines_mem_avoidingEvent_iff hc α γ).symm
  rw [avoidingBridgeMeasure_def, avoidingBridgeMeasure_def, hpre,
    (measurableEmbedding_affineTransformLines hc.ne' α γ).map_cond_preimage,
    ← (hasLaw_bridgeEnsemble a b θ x y).map_eq, ← (hasLaw_bridgeEnsemble a b _ _ _).map_eq,
    Measure.map_map (continuous_affineTransformLines _ _ _).measurable
      (continuous_bridgeEnsemble _ _ _ _ _).measurable]
  congr 2
  exact funext (affineTransformLines_bridgeEnsemble hc.le a b θ α γ x y)

end Bridges

end TauCeti
