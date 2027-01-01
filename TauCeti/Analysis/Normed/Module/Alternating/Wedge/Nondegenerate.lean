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
# Nondegeneracy of the wedge pairing

On a real vector space with a basis `b` of `j + l` vectors, the wedge product pairs `j`-forms with
`l`-forms: `(β, c) ↦ (β ∧ c)(b)`. This pairing is nondegenerate, in the strong sense that every
coefficient of a `j`-form is given by one `l`-form: for all vectors `m₁, …, m_j` there is an
`l`-form `c` with `(β ∧ c)(b) = β(m₁, …, m_j)` for every `β`
(`ContinuousAlternatingMap.exists_forall_wedge_apply_basis_eq`). If the `mᵢ` are linearly dependent,
take `c = 0`. Otherwise `c` is a multiple of the determinant on a complement of their span, composed
with the projection along the span.

The same holds for `j`-forms with values in a normed space and the wedge product for any pairing `μ`
of the coefficients with `ℝ`, where the coefficient is `μ (β(m₁, …, m_j)) 1`
(`ContinuousAlternatingMap.exists_forall_pairedWedge_apply_basis_eq`). Hence, if `μ x 1 = 0` only
for `x = 0`, as for scalar multiplication, a `j`-form is zero as soon as its wedge products with all
real `l`-forms vanish on one basis
(`ContinuousAlternatingMap.eq_zero_of_forall_pairedWedge_apply_basis_eq_zero`). No inner product and
no orientation is used.
-/

public section

open Module

namespace ContinuousAlternatingMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {j l : ℕ}

/-- For linearly independent vectors `m₁, …, m_j` of a space of dimension `j + l`, there are an
`l`-form `c` and a basis `B` of the space such that `(β ∧ c)(B) = μ (β(m₁, …, m_j)) 1` for every
`j`-form `β`, the wedge product being taken for the pairing `μ`: the first `j` vectors of `B` are
the `mᵢ`, and `c` is the determinant in the others. -/
private theorem exists_basis_forall_pairedWedge_apply_eq [FiniteDimensional ℝ E]
    (μ : F →L[ℝ] ℝ →L[ℝ] G) (hE : finrank ℝ E = j + l) {m : Fin j → E}
    (hm : LinearIndependent ℝ m) :
    ∃ (B : Basis (Fin (j + l)) ℝ E) (c : E [⋀^Fin l]→L[ℝ] ℝ),
      ∀ β : E [⋀^Fin j]→L[ℝ] F, pairedWedge μ μ.continuous₂ β c B = μ (β m) 1 := by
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
  rw [hB, pairedWedge_apply_append_of_forall _ _ _ _ m _ fun y i j ↦ ?_]
  · have hbK : (⇑p ∘ fun i ↦ (bK i : E)) = bK := by
      funext i
      simp [p]
    simp [c, hbK, Basis.det_self]
  · have h : p (m i) = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hK.symm (Submodule.subset_span ⟨i, rfl⟩)
    rw [compContinuousLinearMap_apply]
    exact map_coord_zero _ j (by simp [h])

/-- Let `b` be a basis with `j + l` vectors of a real vector space, and `μ` a pairing of a normed
space `F` with `ℝ`. For all vectors `m₁, …, m_j` there is a real `l`-form `c` with
`(β ∧ c)(b) = μ (β(m₁, …, m_j)) 1` for every `F`-valued `j`-form `β`, the wedge product being taken
for `μ`. -/
theorem exists_forall_pairedWedge_apply_basis_eq (μ : F →L[ℝ] ℝ →L[ℝ] G)
    (b : Basis (Fin (j + l)) ℝ E) (m : Fin j → E) :
    ∃ c : E [⋀^Fin l]→L[ℝ] ℝ,
      ∀ β : E [⋀^Fin j]→L[ℝ] F, pairedWedge μ μ.continuous₂ β c b = μ (β m) 1 := by
  have : FiniteDimensional ℝ E := .of_basis b
  by_cases hm : LinearIndependent ℝ m
  · obtain ⟨B, c, hc⟩ :=
      exists_basis_forall_pairedWedge_apply_eq (l := l) μ (by simp [finrank_eq_card_basis b]) hm
    -- Passing from `B` to `b` multiplies the top-degree form `β ∧ c` by a determinant.
    refine ⟨b.det B • c, fun β ↦ ?_⟩
    have hb : AlternatingMap.toContinuousAlternatingMap b.det b = 1 := by
      simp [Basis.det_self]
    rw [pairedWedge_smul_right, smul_apply, ← hc β]
    have h := apply_eq_smul_of_apply_eq_one (finrank_eq_card_basis b)
      (pairedWedge μ μ.continuous₂ β c) _ hb B
    simpa using h.symm
  · refine ⟨0, fun β ↦ ?_⟩
    have hβ : β m = 0 := β.toAlternatingMap.map_linearDependent m hm
    simp [pairedWedge_zero_right, hβ]

/-- **The wedge pairing is nondegenerate.** Let `b` be a basis with `j + l` vectors of a real vector
space. For all vectors `m₁, …, m_j` there is an `l`-form `c` with `(β ∧ c)(b) = β(m₁, …, m_j)` for
every `j`-form `β`. -/
theorem exists_forall_wedge_apply_basis_eq (b : Basis (Fin (j + l)) ℝ E) (m : Fin j → E) :
    ∃ c : E [⋀^Fin l]→L[ℝ] ℝ, ∀ β : E [⋀^Fin j]→L[ℝ] ℝ, β.wedge c b = β m := by
  simpa [wedge_def] using
    exists_forall_pairedWedge_apply_basis_eq (l := l) (ContinuousLinearMap.mul ℝ ℝ) b m

/-- **Nondegeneracy of the paired wedge.** On a space with a basis `b` indexed by `Fin (j + l)`, a
`j`-form `φ` whose wedge product with every real `l`-form vanishes on `b` is zero. The wedge product
is taken for a pairing `μ` of the coefficients of `φ` with `ℝ` such that `μ x 1 = 0` only for
`x = 0`. -/
theorem eq_zero_of_forall_pairedWedge_apply_basis_eq_zero (μ : F →L[ℝ] ℝ →L[ℝ] G)
    (hμ : ∀ x, μ x 1 = 0 → x = 0) (b : Basis (Fin (j + l)) ℝ E) {φ : E [⋀^Fin j]→L[ℝ] F}
    (h : ∀ ω : E [⋀^Fin l]→L[ℝ] ℝ, pairedWedge μ μ.continuous₂ φ ω b = 0) : φ = 0 := by
  ext m
  obtain ⟨c, hc⟩ := exists_forall_pairedWedge_apply_basis_eq (l := l) μ b m
  exact hμ _ ((hc φ).symm.trans (h c))

end ContinuousAlternatingMap
