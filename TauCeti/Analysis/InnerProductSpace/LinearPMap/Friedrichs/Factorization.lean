/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.OfLinearPMap

/-!
# The Friedrichs extension of an operator that factors through a closed operator

Let `S` be a densely defined symmetric operator with lower bound `γ` on a Hilbert space `E`, and
`S_F` its Friedrichs extension (`LinearPMap.friedrichsExtension`).

* The domain of `S_F` is the intersection of the form domain of `S` with the domain of the adjoint
  `S†`, and `S_F` acts there as `S†`
  (`LinearPMap.mem_graph_friedrichsExtension_iff_mem_domain_closedForm_and_mem_graph_adjoint`,
  `LinearPMap.mem_domain_friedrichsExtension_iff_mem_domain_closedForm_and_mem_domain_adjoint`).
* Suppose that `⟪S x, y⟫ = ⟪T x, T y⟫ + γ ⟪x, y⟫` for a closed operator `T : E → F` with core the
  domain of `S`; for instance `S = -div grad` on test functions and `T` the closure of `grad` on
  test functions. Then the closure of the form of `S` is the form `⟪T x, T y⟫ + γ ⟪x, y⟫` on the
  domain of `T` (`LinearPMap.friedrichsClosedForm_eq_ofLinearPMap`), and `S_F = T†T + γ`
  (`LinearPMap.friedrichsExtension_eq_adjointComp_subScalar`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3,
  Theorems 2.12 and 2.13.
-/

public section

open Filter TauCeti
open scoped InnerProductSpace Topology

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {S : E →ₗ.[𝕜] E} {γ : ℝ}
  (hS : S.IsSymmetricBoundedBelow γ)

/-- **The Friedrichs extension is the adjoint on the form domain.** A pair `(x, h)` lies on the
graph of the Friedrichs extension of `S` exactly when `x` lies in the form domain of `S` and
`(x, h)` lies on the graph of `S†`. -/
theorem mem_graph_friedrichsExtension_iff_mem_domain_closedForm_and_mem_graph_adjoint
    (hdense : Dense (S.domain : Set E)) {x h : E} :
    (x, h) ∈ (friedrichsExtension hS hdense).graph ↔
      x ∈ (friedrichsClosedForm hS).domain ∧ (x, h) ∈ S.adjoint.graph := by
  rw [domain_friedrichsClosedForm, mem_graph_friedrichsExtension_iff]
  constructor
  · rintro ⟨u, hu, hform⟩
    exact ⟨⟨u, hu⟩, le_graph_of_le (friedrichsExtension_le_adjoint hS hdense)
      ((mem_graph_friedrichsExtension_iff hS hdense).2 ⟨u, hu, hform⟩)⟩
  · rintro ⟨⟨u, rfl⟩, hadj⟩
    refine ⟨u, rfl, fun v ↦ ?_⟩
    -- Both sides are continuous in `v`, so it is enough to take `v` in the domain of `S`.
    refine (denseRange_toFriedrichsSpace hS).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
    obtain ⟨z, hz, hzh⟩ := S.adjoint.mem_graph_iff.1 hadj
    simp only [ContinuousLinearMap.coe_coe] at hz hzh
    rw [friedrichsForm_toFriedrichsSpace_right, friedrichsInclusion_toFriedrichsSpace, ← hzh,
      adjoint_isFormalAdjoint hdense z y, hz]

/-- **The domain of the Friedrichs extension** is the intersection of the form domain of `S` with
the domain of `S†`. -/
theorem mem_domain_friedrichsExtension_iff_mem_domain_closedForm_and_mem_domain_adjoint
    (hdense : Dense (S.domain : Set E)) {x : E} :
    x ∈ (friedrichsExtension hS hdense).domain ↔
      x ∈ (friedrichsClosedForm hS).domain ∧ x ∈ S.adjoint.domain := by
  simp only [mem_domain_iff, exists_and_left,
    mem_graph_friedrichsExtension_iff_mem_domain_closedForm_and_mem_graph_adjoint]

section Factorization

variable {T : E →ₗ.[𝕜] F}

omit [CompleteSpace E] in
/-- Suppose that `⟪S x, y⟫ = ⟪T x, T y⟫ + γ ⟪x, y⟫` on the domain of `S`. A sequence of the domain
of `S` is Cauchy for the form of `S` exactly when its image under `T` is a Cauchy sequence. -/
private theorem tendsto_form_sub_iff_cauchySeq (hle : S.domain ≤ T.domain)
    (h : ∀ x y : S.domain, ⟪S x, (y : E)⟫_𝕜 =
      ⟪T ⟨x, hle x.property⟩, T ⟨y, hle y.property⟩⟫_𝕜 + (γ : 𝕜) * ⟪(x : E), (y : E)⟫_𝕜)
    (s : ℕ → S.domain) :
    Tendsto (fun p : ℕ × ℕ ↦
      RCLike.re ⟪S (s p.1 - s p.2), ((s p.1 - s p.2 : S.domain) : E)⟫_𝕜 -
        γ * ‖((s p.1 - s p.2 : S.domain) : E)‖ ^ 2) atTop (𝓝 0) ↔
      CauchySeq fun n ↦ T ⟨s n, hle (s n).property⟩ := by
  have hdist (x y : S.domain) :
      RCLike.re ⟪S (x - y), ((x - y : S.domain) : E)⟫_𝕜 - γ * ‖((x - y : S.domain) : E)‖ ^ 2 =
        dist (T ⟨x, hle x.property⟩) (T ⟨y, hle y.property⟩) ^ 2 := by
    have hsub : T ⟨(x - y : S.domain), hle (x - y).property⟩ =
        T ⟨x, hle x.property⟩ - T ⟨y, hle y.property⟩ :=
      T.map_sub ⟨x, hle x.property⟩ ⟨y, hle y.property⟩
    rw [h, _root_.map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, inner_self_eq_norm_sq,
      add_sub_cancel_right, dist_eq_norm, hsub]
  simp only [hdist, cauchySeq_iff_tendsto_dist_atTop_0]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hs.sqrt
  · simpa only [zero_pow two_ne_zero] using hs.pow 2

variable [CompleteSpace F]

/-- **The closed form of an operator that factors through a closed operator.** If
`⟪S x, y⟫ = ⟪T x, T y⟫ + γ ⟪x, y⟫` on the domain of `S`, and this domain is a core of the closed
operator `T`, then the closure of the form of `S` is the form `⟪T x, T y⟫ + γ ⟪x, y⟫` on the
domain of `T`. -/
theorem friedrichsClosedForm_eq_ofLinearPMap (hT : T.IsClosed) (hcore : T.HasCore S.domain)
    (h : ∀ x y : S.domain, ⟪S x, (y : E)⟫_𝕜 =
      ⟪T ⟨x, hcore.le_domain x.property⟩, T ⟨y, hcore.le_domain y.property⟩⟫_𝕜 +
        (γ : 𝕜) * ⟪(x : E), (y : E)⟫_𝕜) :
    friedrichsClosedForm hS = SemiboundedForm.ofLinearPMap T γ := by
  have hcauchy := tendsto_form_sub_iff_cauchySeq hcore.le_domain h
  -- The domain of `S` is a core, so it contains sequences approximating each vector of `T.domain`.
  have hseq (x : T.domain) : ∃ s : ℕ → S.domain, Tendsto (fun n ↦ (s n : E)) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ T ⟨s n, hcore.le_domain (s n).property⟩) atTop (𝓝 (T x)) := by
    obtain ⟨u, hu, h₁, h₂⟩ := hcore.exists_seq_tendsto x
    exact ⟨fun n ↦ ⟨u n, hu n⟩, h₁, h₂⟩
  refine SemiboundedForm.ext_of_form_eq ?_ fun u v u' v' hu hv ↦ ?_
  · ext x
    simp only [mem_domain_friedrichsClosedForm_iff, SemiboundedForm.ofLinearPMap_domain, hcauchy]
    constructor
    · rintro ⟨s, hsx, hs⟩
      obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hs
      exact mem_domain_of_mem_graph (_root_.IsClosed.mem_of_tendsto hT (hsx.prodMk_nhds hz)
        (.of_forall fun n ↦ T.mem_graph ⟨s n, hcore.le_domain (s n).property⟩))
    · intro hx
      obtain ⟨s, h₁, h₂⟩ := hseq ⟨x, hx⟩
      exact ⟨s, h₁, h₂.cauchySeq⟩
  · obtain ⟨s, hs₁, hs₂⟩ := hseq ⟨u', (SemiboundedForm.ofLinearPMap_domain T γ).le u'.property⟩
    obtain ⟨t, ht₁, ht₂⟩ := hseq ⟨v', (SemiboundedForm.ofLinearPMap_domain T γ).le v'.property⟩
    refine tendsto_nhds_unique (tendsto_inner_friedrichsClosedForm_form hS (x := u) (y := v)
      (by rw [hu]; exact hs₁) ((hcauchy s).2 hs₂.cauchySeq) (by rw [hv]; exact ht₁)
      ((hcauchy t).2 ht₂.cauchySeq)) ?_
    simp only [h, SemiboundedForm.ofLinearPMap_form_apply]
    exact (hs₂.inner ht₂).add ((hs₁.inner ht₁).const_mul _)

/-- **The Friedrichs extension of an operator that factors through a closed operator.** If
`⟪S x, y⟫ = ⟪T x, T y⟫ + γ ⟪x, y⟫` on the domain of `S`, and this domain is a core of the closed
operator `T`, then the Friedrichs extension of `S` is `T†T + γ`. -/
theorem friedrichsExtension_eq_adjointComp_subScalar
    (hdense : Dense (S.domain : Set E)) (hT : T.IsClosed) (hcore : T.HasCore S.domain)
    (h : ∀ x y : S.domain, ⟪S x, (y : E)⟫_𝕜 =
      ⟪T ⟨x, hcore.le_domain x.property⟩, T ⟨y, hcore.le_domain y.property⟩⟫_𝕜 +
        (γ : 𝕜) * ⟪(x : E), (y : E)⟫_𝕜) :
    friedrichsExtension hS hdense = T.adjointComp.subScalar (-(γ : 𝕜)) := by
  rw [← SemiboundedForm.operator_ofLinearPMap T γ (hdense.mono hcore.le_domain),
    ← operator_friedrichsClosedForm]
  congr 1
  exact friedrichsClosedForm_eq_ofLinearPMap hS hT hcore h

end Factorization

end LinearPMap
