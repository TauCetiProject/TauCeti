/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Weight
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Intertwining

/-!
# Transport of compactness for Hilbert complexes

A change of variables can commute with the differentials without preserving their adjoints.
For example, a bi-Lipschitz chart in Picard's compact embedding theorem need not preserve
the inner product on square-integrable forms.

`LinearPMap.CompactProperty.of_intertwining` transports compactness from a model complex
to a second complex. Only the map `S` between the middle spaces needs to be an equivalence.
The incoming differential must commute in the forward direction and the outgoing one in
the reverse direction. Taking adjoints introduces the weight `S† ∘ S` on the model space.
Weight independence then lets us use unweighted compactness on the model.
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
  {d₀ : E →ₗ.[𝕜] F} {d₀' : E' →ₗ.[𝕜] F'}

variable {G G' : Type*}
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G']
  {d₁ : F →ₗ.[𝕜] G} {d₁' : F' →ₗ.[𝕜] G'}

/-- Transport compactness across an equivalence `S` of the middle spaces. It suffices
that `S` intertwines the incoming differentials via `A` and `S.symm` intertwines the
outgoing differentials via `B`. Only the source pair needs the closedness and complex
hypotheses used to change weights. -/
theorem CompactProperty.of_intertwining
    (h : CompactProperty d₀ d₁ (ContinuousLinearMap.id 𝕜 F))
    (hd : Dense (d₀.domain : Set E)) (hc : d₁.IsClosed)
    (hz : LinearMap.range d₀.toFun ≤ d₁.ker) (hd' : Dense (d₀'.domain : Set E'))
    (S : F ≃L[𝕜] F') (A : E →L[𝕜] E') (B : G' →L[𝕜] G)
    (h₀ : ∀ x : d₀.domain, (A x, S (d₀ x)) ∈ d₀'.graph)
    (h₁ : ∀ x : d₁'.domain, (S.symm x, B (d₁' x)) ∈ d₁.graph) :
    CompactProperty d₀' d₁' (ContinuousLinearMap.id 𝕜 F') := by
  have : CompleteSpace F' :=
    (completeSpace_congr (e := S.toEquiv) S.isUniformEmbedding).1 inferInstance
  let T := S.toContinuousLinearMap
  let ε := T.adjoint ∘L T
  have hε : ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪ε z, z⟫_𝕜 := by
    obtain ⟨C, hC, hbound⟩ := S.symm.toContinuousLinearMap.bound
    refine ⟨(C ^ 2)⁻¹, by positivity, fun z ↦ ?_⟩
    rw [← T.apply_norm_sq_eq_inner_adjoint_left, inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [T] using hbound (S z)) _
  have hw := (compactProperty_iff_compactProperty_id hd hc hz hε).2 h
  refine (compactProperty_iff_tendsto_subseq _ _ _).2 fun u hu hv hb ↦ ?_
  simp only [ContinuousLinearMap.id_apply] at hv hb
  have hdu (i : ℕ) : (S.symm (u i), B (d₁' ⟨u i, hu i⟩)) ∈ d₁.graph := h₁ ⟨u i, hu i⟩
  have hdv (i : ℕ) : (ε (S.symm (u i)), A.adjoint (d₀'† ⟨u i, hv i⟩)) ∈ d₀†.graph := by
    simp only [ε, T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      S.apply_symm_apply]
    exact mem_graph_adjoint_of_intertwining hd hd' (S := T) (A := A) h₀
      (d₀'†.mem_graph ⟨u i, hv i⟩)
  let M := max ‖S.symm.toContinuousLinearMap‖ (max ‖B‖ ‖A.adjoint‖)
  obtain ⟨a, φ, hφ, ha⟩ := hw.exists_tendsto_subseq (M := M) (u := fun i ↦ S.symm (u i))
    (fun i ↦ mem_domain_of_mem_graph (hdu i)) (fun i ↦ mem_domain_of_mem_graph (hdv i))
    (fun i ↦ (S.symm.toContinuousLinearMap.unit_le_opNorm _ (hb i).1).trans (le_max_left _ _))
    (fun i ↦ by
      rw [← (image_iff (mem_domain_of_mem_graph (hdu i))).2 (hdu i)]
      exact (B.unit_le_opNorm _ (hb i).2.1).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun i ↦ by
      rw [← (image_iff (mem_domain_of_mem_graph (hdv i))).2 (hdv i)]
      exact (A.adjoint.unit_le_opNorm _ (hb i).2.2).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨S a, φ, hφ, by simpa [Function.comp_def] using (S.continuous.tendsto a).comp ha⟩

end LinearPMap
