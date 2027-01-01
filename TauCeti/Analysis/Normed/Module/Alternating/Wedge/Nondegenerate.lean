/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Append
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The coefficients of a form as wedge products

On a real vector space with a basis `b` of `j + l` vectors, the wedge product pairs `j`-forms with
`l`-forms: `(β, c) ↦ (β ∧ c)(b)`. This pairing is nondegenerate, in the strong sense that every
coefficient of a `j`-form is given by one `l`-form: for all vectors `m₁, …, m_j` there is an
`l`-form `c` with `(β ∧ c)(b) = β(m₁, …, m_j)` for every `β`
(`ContinuousAlternatingMap.exists_forall_wedge_apply_basis_eq`). If the `mᵢ` are linearly dependent,
take `c = 0`. Otherwise `c` is a multiple of the determinant on a complement of their span, composed
with the projection along the span.
-/

public section

open Module

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j l : ℕ}

/-- For linearly independent vectors `m₁, …, m_j` of a space of dimension `j + l`, there are an
`l`-form `c` and a basis `B` of the space such that `(β ∧ c)(B) = β(m₁, …, m_j)` for every `j`-form
`β`: the first `j` vectors of `B` are the `mᵢ`, and `c` is the determinant in the others. -/
private theorem exists_basis_forall_wedge_apply_eq [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = j + l) {m : Fin j → E} (hm : LinearIndependent ℝ m) :
    ∃ (B : Basis (Fin (j + l)) ℝ E) (c : E [⋀^Fin l]→L[ℝ] ℝ),
      ∀ β : E [⋀^Fin j]→L[ℝ] ℝ, β.wedge c B = β m := by
  classical
  obtain ⟨K, hK⟩ := (Submodule.span ℝ (Set.range m)).exists_isCompl
  have hKl : finrank ℝ K = l := by
    have h := Submodule.finrank_add_eq_of_isCompl hK
    rw [finrank_span_eq_card hm, Fintype.card_fin, hE] at h
    omega
  let bK : Basis (Fin l) ℝ K := finBasisOfFinrankEq ℝ K hKl
  let B : Basis (Fin (j + l)) ℝ E :=
    (((Basis.span hm).prod bK).map (Submodule.prodEquivOfIsCompl _ K hK)).reindex finSumFinEquiv
  have hB : ⇑B = Fin.append m fun i ↦ (bK i : E) := by
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [B, Basis.span_apply]
  let p : E →L[ℝ] K := LinearMap.toContinuousLinearMap (Submodule.projectionOnto K _ hK.symm)
  let c : E [⋀^Fin l]→L[ℝ] ℝ :=
    (AlternatingMap.toContinuousAlternatingMap bK.det).compContinuousLinearMap p
  refine ⟨B, c, fun β ↦ ?_⟩
  rw [hB, wedge_def, pairedWedge_apply_append_of_forall _ _ _ _ m _ fun y i j ↦ ?_]
  · have hbK : (⇑p ∘ fun i ↦ (bK i : E)) = bK := by
      funext i
      simp [p]
    simp [c, hbK, Basis.det_self]
  · have h : p (m i) = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hK.symm (Submodule.subset_span ⟨i, rfl⟩)
    rw [compContinuousLinearMap_apply]
    exact map_coord_zero _ j (by simp [h])

/-- **The wedge pairing is nondegenerate.** Let `b` be a basis with `j + l` vectors of a real vector
space. For all vectors `m₁, …, m_j` there is an `l`-form `c` with `(β ∧ c)(b) = β(m₁, …, m_j)` for
every `j`-form `β`. -/
theorem exists_forall_wedge_apply_basis_eq (b : Basis (Fin (j + l)) ℝ E) (m : Fin j → E) :
    ∃ c : E [⋀^Fin l]→L[ℝ] ℝ, ∀ β : E [⋀^Fin j]→L[ℝ] ℝ, β.wedge c b = β m := by
  have : FiniteDimensional ℝ E := .of_basis b
  by_cases hm : LinearIndependent ℝ m
  · obtain ⟨B, c, hc⟩ :=
      exists_basis_forall_wedge_apply_eq (l := l) (by simp [finrank_eq_card_basis b]) hm
    -- Passing from `B` to `b` multiplies the top-degree form `β ∧ c` by a determinant.
    refine ⟨b.det B • c, fun β ↦ ?_⟩
    rw [wedge_smul_right, smul_apply, smul_eq_mul, ← apply_eq_det_mul, hc]
  · refine ⟨0, fun β ↦ ?_⟩
    rw [wedge_zero_right, zero_apply]
    exact (β.toAlternatingMap.map_linearDependent m hm).symm

end ContinuousAlternatingMap
