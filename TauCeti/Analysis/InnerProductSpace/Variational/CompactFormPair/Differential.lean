/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Operator
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Differential energies on compact form pairs

For an inclusion `j : V → H` and a bounded map `D : V → K`, the differential on the
ambient space sends `j u` to `D u`. We use `LinearMap.domainOperator` for this partial map.
When the form is `⟪D u, D v⟫`, shifted coercivity controls its graph norm. Thus completeness
of the form domain suffices for closedness, even if the target of the differential is incomplete.

`TauCeti.CompactFormPair.adjointComp_differentialOperator_eq_closedFormOperator` identifies
the represented operator with the maximal composition of the differential and its partial
adjoint. The domain condition on `D u` distinguishes the operator domain from the form domain.
-/

public section

noncomputable section

open InnerProductSpace
open scoped LinearPMap

namespace TauCeti.CompactFormPair

variable {𝕜 V H K : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K]
  (P : CompactFormPair 𝕜 V H)

section
variable [NormedSpace 𝕜 K] (D : V →L[𝕜] K)

/-- The differential on the ambient space, with domain the image of the form domain. -/
def differentialOperator : H →ₗ.[𝕜] K :=
  P.inclusion.toLinearMap.domainOperator D.toLinearMap P.injective

@[simp]
theorem domain_differentialOperator :
    (P.differentialOperator D).domain = LinearMap.range P.inclusion.toLinearMap :=
  LinearMap.domain_domainOperator _ _ _

/-- Every form-domain vector gives an input to the ambient differential. -/
theorem inclusion_mem_domain_differentialOperator (u : V) :
    P.inclusion u ∈ (P.differentialOperator D).domain :=
  LinearMap.apply_mem_domain_domainOperator _ _ _ u

@[simp]
theorem differentialOperator_apply (u : V)
    (hu : P.inclusion u ∈ (P.differentialOperator D).domain) :
    P.differentialOperator D ⟨P.inclusion u, hu⟩ = D u :=
  LinearMap.domainOperator_apply_mk _ _ _ u hu

/-- The graph is parametrized by form-domain vectors. -/
theorem mem_graph_differentialOperator_iff {p : H × K} :
    p ∈ (P.differentialOperator D).graph ↔ ∃ u, P.inclusion u = p.1 ∧ D u = p.2 :=
  LinearMap.mem_graph_domainOperator_iff _ _ _

theorem dense_domain_differentialOperator :
    Dense ((P.differentialOperator D).domain : Set H) := by
  rw [domain_differentialOperator, LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  exact P.denseRange

variable {P D}

/-- Two-sided comparison of the squared graph norm with the squared form-domain norm.
Only the diagonal identity is needed. The shift in the coercivity bound may be negative. -/
theorem exists_mul_norm_sq_le_graphNorm_sq
    (hD : ∀ u, P.energy u = ‖D u‖ ^ 2) :
    ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ ‖P.inclusion u‖ ^ 2 + ‖D u‖ ^ 2 ∧
      ‖P.inclusion u‖ ^ 2 + ‖D u‖ ^ 2 ≤ (‖P.inclusion‖ ^ 2 + ‖D‖ ^ 2) * ‖u‖ ^ 2 := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  have hm : 0 < max ω 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨c / max ω 1, div_pos hc hm, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    calc
      _ ≤ P.energy u + ω * ‖P.inclusion u‖ ^ 2 := h u
      _ ≤ max ω 1 * ‖D u‖ ^ 2 + max ω 1 * ‖P.inclusion u‖ ^ 2 := by
        rw [hD]
        exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      _ = _ := by ring
  · rw [add_mul, ← mul_pow, ← mul_pow]
    gcongr
    · exact P.inclusion.le_opNorm u
    · exact D.le_opNorm u

/-- The ambient differential is closed when the form domain is complete. -/
theorem isClosed_differentialOperator [CompleteSpace V]
    (hD : ∀ u, P.energy u = ‖D u‖ ^ 2) : (P.differentialOperator D).IsClosed := by
  obtain ⟨c, hc, h⟩ := exists_mul_norm_sq_le_graphNorm_sq hD
  rw [differentialOperator]
  refine ContinuousLinearMap.isClosed_domainOperator_of_norm_le (C := (Real.sqrt c)⁻¹) ?_
  intro u
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 hc)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hc.le]
  exact (h u).1.trans (by nlinarith [mul_nonneg (norm_nonneg (P.inclusion u)) (norm_nonneg (D u))])

end

variable [InnerProductSpace 𝕜 K] [CompleteSpace H] (D : V →L[𝕜] K)

/-- Testing the partial adjoint against all form-domain vectors characterizes its graph. -/
theorem mem_graph_adjoint_differentialOperator_iff {y : K} {f : H} :
    (y, f) ∈ (P.differentialOperator D)†.graph ↔
      ∀ v, inner 𝕜 y (D v) = inner 𝕜 f (P.inclusion v) := by
  rw [LinearPMap.mem_graph_adjoint_iff (P.dense_domain_differentialOperator D)]
  constructor
  · intro h v
    have hv := P.inclusion_mem_domain_differentialOperator D v
    simpa only [differentialOperator_apply] using (h ⟨_, hv⟩).symm
  · intro h z
    obtain ⟨v, hv, hDv⟩ := (P.mem_graph_differentialOperator_iff D).1
      ((P.differentialOperator D).mem_graph z)
    dsimp only at hv hDv
    rw [← hv, ← hDv, h]

variable {P D}

/-- For a differential energy the represented operator is the restricted composite `D₀† D₀`.
No completeness of the form domain or the differential's target is required here. -/
theorem adjointComp_differentialOperator_eq_closedFormOperator
    (hD : ∀ u v, P.form u v = inner 𝕜 (D u) (D v)) :
    (P.differentialOperator D).adjointComp =
      ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form := by
  apply ContinuousLinearMap.eq_closedFormOperator_of_mem_graph_iff
  intro x f
  simp only [LinearPMap.mem_graph_adjointComp_iff, mem_graph_differentialOperator_iff,
    mem_graph_adjoint_differentialOperator_iff, hD]
  constructor
  · rintro ⟨_, ⟨u, rfl, rfl⟩, h⟩
    exact ⟨u, rfl, h⟩
  · rintro ⟨u, rfl, h⟩
    exact ⟨D u, ⟨u, rfl, rfl⟩, h⟩

/-- The extra domain condition for a form-domain vector to belong to the operator domain. -/
theorem mem_operatorDomainV_iff_mem_adjoint_domain
    (hD : ∀ u v, P.form u v = inner 𝕜 (D u) (D v)) {u : V} :
    u ∈ P.operatorDomainV ↔ D u ∈ (P.differentialOperator D)†.domain := by
  rw [← inclusion_mem_domain_closedFormOperator_iff,
    ← adjointComp_differentialOperator_eq_closedFormOperator hD, LinearPMap.mem_adjointComp_domain]
  simp only [differentialOperator_apply]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨P.inclusion_mem_domain_differentialOperator D u, h⟩⟩

/-- The partial adjoint gives the representing vector of the form. -/
theorem form_eq_inner_adjoint_differentialOperator
    (hD : ∀ u v, P.form u v = inner 𝕜 (D u) (D v)) {u : V}
    (hu : D u ∈ (P.differentialOperator D)†.domain) (v : V) :
    P.form u v = inner 𝕜 ((P.differentialOperator D)† ⟨D u, hu⟩) (P.inclusion v) := by
  rw [hD]
  exact (P.mem_graph_adjoint_differentialOperator_iff D).1
    ((P.differentialOperator D)†.mem_graph ⟨D u, hu⟩) v

end TauCeti.CompactFormPair
