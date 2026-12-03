/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Metric injections and surjections

For continuous semilinear maps, `ContinuousLinearMap.IsMetricInjection` expresses norm
preservation, and `ContinuousLinearMap.IsMetricSurjection` expresses contractivity with
arbitrarily close norm lifts. These are the linear isometries and, when the scalar homomorphism
is isometric, metric surjections are characterized by `NormedAddGroupHom.IsQuotient`.
Postcomposition with a
metric injection and precomposition with a metric surjection preserve the operator norm.

See A. Pietsch, *Operator Ideals*, North-Holland (1980), Chapter 11.
-/

public section

namespace ContinuousLinearMap

section MetricInjection

variable {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module S F]

/-- A continuous semilinear map `f` is a metric injection if it preserves every vector norm. -/
structure IsMetricInjection (f : E →SL[σ] F) : Prop where
  /-- The map `f` preserves vector norms. -/
  norm_map (x : E) : ‖f x‖ = ‖x‖

/-- A continuous semilinear map is a metric injection exactly when it preserves vector norms. -/
theorem isMetricInjection_iff (f : E →SL[σ] F) :
    f.IsMetricInjection ↔ ∀ x, ‖f x‖ = ‖x‖ := by
  constructor
  · intro hf x
    exact hf.norm_map x
  · intro hf
    exact ⟨hf⟩

/-- A metric injection is precisely the continuous semilinear map of a `LinearIsometry`. -/
theorem isMetricInjection_iff_exists_linearIsometry (f : E →SL[σ] F) :
    f.IsMetricInjection ↔ ∃ j : E →ₛₗᵢ[σ] F, j.toContinuousLinearMap = f := by
  constructor
  · intro hf
    let j : E →ₛₗᵢ[σ] F := ⟨f.toLinearMap, hf.norm_map⟩
    exact ⟨j, ContinuousLinearMap.ext fun x ↦ congrFun (j.coe_toContinuousLinearMap) x⟩
  · rintro ⟨j, rfl⟩
    refine ⟨fun x ↦ ?_⟩
    simpa only [LinearIsometry.coe_toContinuousLinearMap] using j.norm_map x

end MetricInjection

section MetricSurjection

variable {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module S F]

/-- A metric surjection is a contractive continuous semilinear map `q` for which each `y`
has a preimage of norm less than `‖y‖ + ε` for every `ε > 0`. -/
structure IsMetricSurjection (q : E →SL[σ] F) : Prop where
  /-- The map `q` does not increase vector norms. -/
  norm_le (x : E) : ‖q x‖ ≤ ‖x‖
  /-- Each vector has lifts through `q` whose norms approach its own norm. -/
  norm_lift (y : F) {ε : ℝ} (hε : 0 < ε) : ∃ x, q x = y ∧ ‖x‖ < ‖y‖ + ε

/-- A continuous semilinear map is a metric surjection exactly when it is contractive and has
arbitrarily close norm lifts. -/
theorem isMetricSurjection_iff (q : E →SL[σ] F) :
    q.IsMetricSurjection ↔ (∀ x, ‖q x‖ ≤ ‖x‖) ∧
      (∀ y {ε : ℝ}, 0 < ε → ∃ x, q x = y ∧ ‖x‖ < ‖y‖ + ε) := by
  constructor
  · intro hq
    exact ⟨hq.norm_le, hq.norm_lift⟩
  · rintro ⟨hle, hlift⟩
    exact ⟨hle, hlift⟩

end MetricSurjection

variable {𝕜₁ 𝕜₂ 𝕜₃ E F G : Type*}
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜₁ →+* 𝕜₃}

/-- Postcomposing `T` with a metric injection preserves its operator norm. -/
theorem norm_comp_eq_of_isMetricInjection [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    (T : E →SL[σ₁₂] F) {j : F →SL[σ₂₃] G} (hj : j.IsMetricInjection) :
    ‖j.comp T‖ = ‖T‖ := by
  simp only [norm_def, comp_apply, hj.norm_map]

/-- Precomposing `T` with a metric surjection preserves its operator norm. -/
theorem norm_comp_eq_of_isMetricSurjection [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    (T : F →SL[σ₂₃] G) {q : E →SL[σ₁₂] F} (hq : q.IsMetricSurjection) :
    ‖T.comp q‖ = ‖T‖ := by
  have hbound (c : ℝ) (hc : 0 ≤ c) :
      (∀ x, ‖T (q x)‖ ≤ c * ‖x‖) ↔ ∀ y, ‖T y‖ ≤ c * ‖y‖ := by
    constructor
    · intro h y
      apply le_of_forall_sub_le
      intro ε hε
      have hc' : 0 < c + 1 := by positivity
      obtain ⟨x, hx, hnorm⟩ := hq.norm_lift y (div_pos hε hc')
      have hx' : ‖T y‖ ≤ c * ‖x‖ := hx ▸ h x
      have hδ : c * (ε / (c + 1)) ≤ ε := calc
        _ ≤ (c + 1) * (ε / (c + 1)) := by gcongr; linarith
        _ = ε := by field_simp
      have hmul := mul_le_mul_of_nonneg_left hnorm.le hc
      rw [mul_add] at hmul
      linarith
    · intro h x
      exact (h (q x)).trans (mul_le_mul_of_nonneg_left (hq.norm_le x) hc)
  rw [norm_def, norm_def]
  congr 1
  ext c
  exact and_congr_right (hbound c)

/-- A map `q` is a metric surjection exactly when its underlying bounded additive map is a
normed quotient map. -/
theorem isMetricSurjection_iff_isQuotient [RingHomIsometric σ₁₂] (q : E →SL[σ₁₂] F) :
    q.IsMetricSurjection ↔ q.toNormedAddGroupHom.IsQuotient := by
  constructor
  · intro hq
    have hnoninc : q.toNormedAddGroupHom.NormNoninc := fun x ↦ by
      rw [toNormedAddGroupHom_apply]
      exact hq.norm_le x
    refine NormedAddGroupHom.IsQuotient.of_norm_lift
      (NormedAddGroupHom.NormNoninc.normNoninc_iff_norm_le_one.mp hnoninc) ?_
    intro ε hε y
    simpa only [toNormedAddGroupHom_apply] using hq.norm_lift y hε
  · intro hq
    refine ⟨fun x ↦ ?_, fun y {_} hε ↦ ?_⟩
    · simpa only [toNormedAddGroupHom_apply] using hq.norm_le x
    · simpa only [toNormedAddGroupHom_apply] using hq.norm_lift hε y

end ContinuousLinearMap

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The quotient projection `S.mkQL` by any submodule is a metric surjection. -/
theorem isMetricSurjection_mkQL (S : Submodule 𝕜 E) : S.mkQL.IsMetricSurjection := by
  exact S.mkQL.isMetricSurjection_iff_isQuotient.mpr S.isQuotient_toNormedAddGroupHom_mkQL

end Submodule
