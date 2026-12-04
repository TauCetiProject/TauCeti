/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Metric injections and surjections

For continuous semilinear maps, `ContinuousLinearMap.IsMetricInjection` expresses norm
preservation, and `ContinuousLinearMap.IsMetricSurjection` expresses contractivity with
arbitrarily close norm lifts. Metric injections are exactly the linear isometries
(`ContinuousLinearMap.isMetricInjection_iff_exists_linearIsometry`).
Postcomposition with a metric injection and precomposition with a metric surjection preserve
the operator norm.

See A. Pietsch, *Operator Ideals*, North-Holland (1980), Chapter 11.
-/

public section

namespace ContinuousLinearMap

section Predicates

variable {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module S F]

/-- A continuous semilinear map `f` is a metric injection if it preserves every vector norm. -/
structure IsMetricInjection (f : E →SL[σ] F) : Prop where
  /-- The map `f` preserves vector norms. -/
  norm_map (x : E) : ‖f x‖ = ‖x‖

/-- A continuous semilinear map is a metric injection exactly when it preserves vector norms.
Not a simp lemma: keep the bundled predicate rather than introducing a quantified goal. -/
theorem isMetricInjection_iff (f : E →SL[σ] F) : f.IsMetricInjection ↔ ∀ x, ‖f x‖ = ‖x‖ :=
  ⟨IsMetricInjection.norm_map, IsMetricInjection.mk⟩

/-- The continuous semilinear map of a linear isometry preserves norms. -/
theorem _root_.LinearIsometry.isMetricInjection_toContinuousLinearMap (j : E →ₛₗᵢ[σ] F) :
    j.toContinuousLinearMap.IsMetricInjection :=
  ⟨fun x ↦ by simpa only [LinearIsometry.coe_toContinuousLinearMap] using j.norm_map x⟩

/-- Bundle a norm-preserving continuous semilinear map as a linear isometry. -/
def IsMetricInjection.toLinearIsometry {f : E →SL[σ] F} (hf : f.IsMetricInjection) : E →ₛₗᵢ[σ] F :=
  ⟨f.toLinearMap, hf.norm_map⟩

/-- Bundling a metric injection as a linear isometry recovers the original continuous map. -/
@[simp]
theorem IsMetricInjection.toLinearIsometry_toContinuousLinearMap {f : E →SL[σ] F}
    (hf : f.IsMetricInjection) : hf.toLinearIsometry.toContinuousLinearMap = f := by
  ext x
  exact congrFun (LinearIsometry.coe_toContinuousLinearMap hf.toLinearIsometry) x |>.trans rfl

/-- A metric injection is precisely the continuous semilinear map of a `LinearIsometry`. -/
theorem isMetricInjection_iff_exists_linearIsometry (f : E →SL[σ] F) :
    f.IsMetricInjection ↔ ∃ j : E →ₛₗᵢ[σ] F, j.toContinuousLinearMap = f :=
  ⟨fun hf ↦ ⟨hf.toLinearIsometry, hf.toLinearIsometry_toContinuousLinearMap⟩,
    fun ⟨j, hj⟩ ↦ hj ▸ j.isMetricInjection_toContinuousLinearMap⟩

/-- The identity continuous linear map is a metric injection. -/
@[simp]
theorem isMetricInjection_id : (ContinuousLinearMap.id R E).IsMetricInjection :=
  ⟨fun _ ↦ rfl⟩

/-- A metric surjection is a contractive continuous semilinear map `q` for which each `y`
has a preimage of norm less than `‖y‖ + ε` for every `ε > 0`. -/
structure IsMetricSurjection (q : E →SL[σ] F) : Prop where
  /-- The map `q` does not increase vector norms. -/
  norm_le (x : E) : ‖q x‖ ≤ ‖x‖
  /-- Each vector has lifts through `q` whose norms approach its own norm. -/
  norm_lift (y : F) {ε : ℝ} (hε : 0 < ε) : ∃ x, q x = y ∧ ‖x‖ < ‖y‖ + ε

/-- A continuous semilinear map is a metric surjection exactly when it is contractive and has
arbitrarily close norm lifts. Not a simp lemma: keep the bundled predicate in normal forms. -/
theorem isMetricSurjection_iff (q : E →SL[σ] F) :
    q.IsMetricSurjection ↔ (∀ x, ‖q x‖ ≤ ‖x‖) ∧
      (∀ y {ε : ℝ}, 0 < ε → ∃ x, q x = y ∧ ‖x‖ < ‖y‖ + ε) :=
  ⟨fun hq ↦ ⟨hq.norm_le, hq.norm_lift⟩, fun ⟨hle, hlift⟩ ↦ ⟨hle, hlift⟩⟩

/-- The identity continuous linear map is a metric surjection. -/
@[simp]
theorem isMetricSurjection_id : (ContinuousLinearMap.id R E).IsMetricSurjection :=
  ⟨fun _ ↦ le_rfl, fun y _ hε ↦ ⟨y, rfl, lt_add_of_pos_right _ hε⟩⟩

end Predicates

section Composition

variable {R S U E F G : Type*} [Semiring R] [Semiring S] [Semiring U]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [Module R E] [Module S F] [Module U G]
  {σ : R →+* S} {τ : S →+* U} {ρ : R →+* U} [RingHomCompTriple σ τ ρ]

/-- Metric injections are closed under composition. -/
theorem IsMetricInjection.comp {f : E →SL[σ] F} {g : F →SL[τ] G}
    (hg : g.IsMetricInjection) (hf : f.IsMetricInjection) : (g.comp f).IsMetricInjection :=
  ⟨fun x ↦ by rw [comp_apply, hg.norm_map, hf.norm_map]⟩

/-- Metric surjections are closed under composition. -/
theorem IsMetricSurjection.comp {f : E →SL[σ] F} {g : F →SL[τ] G}
    (hg : g.IsMetricSurjection) (hf : f.IsMetricSurjection) : (g.comp f).IsMetricSurjection := by
  refine ⟨fun x ↦ ?_, fun z {_} hε ↦ ?_⟩
  · rw [comp_apply]
    exact (hg.norm_le _).trans (hf.norm_le _)
  · obtain ⟨y, hy, hny⟩ := hg.norm_lift z (half_pos hε)
    obtain ⟨x, hx, hnx⟩ := hf.norm_lift y (half_pos hε)
    exact ⟨x, by rw [comp_apply, hx, hy], by linarith⟩

end Composition

variable {𝕜₁ 𝕜₂ 𝕜₃ E F G : Type*}
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜₁ →+* 𝕜₃}

/-- Postcomposing `T` with a metric injection preserves its operator norm. -/
theorem opNorm_comp_of_isMetricInjection [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    (T : E →SL[σ₁₂] F) {j : F →SL[σ₂₃] G} (hj : j.IsMetricInjection) :
    ‖j.comp T‖ = ‖T‖ := by
  simp only [norm_def, comp_apply, hj.norm_map]

/-- Precomposing `T` with a metric surjection preserves its operator norm. -/
theorem opNorm_comp_of_isMetricSurjection [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    (T : F →SL[σ₂₃] G) {q : E →SL[σ₁₂] F} (hq : q.IsMetricSurjection) :
    ‖T.comp q‖ = ‖T‖ := by
  rw [norm_def, norm_def]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, comp_apply]
  refine and_congr_right fun hc ↦ ⟨?_, ?_⟩
  · exact TauCeti.norm_apply_le_mul_of_norm_lift (fun hε y ↦ hq.norm_lift y hε) hc
  · exact fun h x ↦ (h (q x)).trans (mul_le_mul_of_nonneg_left (hq.norm_le x) hc)

end ContinuousLinearMap
