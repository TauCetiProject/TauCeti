/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Covectors
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Append
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Nondegeneracy of the wedge pairing

## The coefficients of a form as wedge products

On a real vector space with a basis `b` of `j + l` vectors, the wedge product pairs `j`-forms with
`l`-forms: `(β, c) ↦ (β ∧ c)(b)`. This pairing is nondegenerate, in the strong sense that every
coefficient of a `j`-form is given by one `l`-form: for all vectors `m₁, …, m_j` there is an
`l`-form `c` with `(β ∧ c)(b) = β(m₁, …, m_j)` for every `β`
(`ContinuousAlternatingMap.exists_forall_wedge_apply_basis_eq`). If the `mᵢ` are linearly dependent,
take `c = 0`. Otherwise `c` is a multiple of the determinant on a complement of their span, composed
with the projection along the span.

## Forms with values in a normed space

On a real normed space `E` of dimension `k + l`, an alternating `k`-form `φ` with values in a normed
space is determined by its wedge products with the real `l`-forms: if `φ ∧ ω` vanishes on one basis
of `E` for every real `l`-form `ω`, then `φ = 0`
(`ContinuousAlternatingMap.eq_zero_of_forall_pairedWedge_apply_basis_eq_zero`). No inner product and
no orientation is used. The wedge product is taken for any pairing `μ` of the coefficients with `ℝ`
such that `μ x 1 = 0` only for `x = 0`, such as scalar multiplication; for real forms and
multiplication it is `ContinuousAlternatingMap.wedge`.

For distinct basis vectors `b (s 0), …, b (s (k - 1))`, wedging with the product of the coordinate
covectors of the remaining `l` basis vectors reads off the coefficient
`φ (b (s 0), …, b (s (k - 1)))`, up to the sign of a permutation.
-/

public section

open Module

namespace ContinuousAlternatingMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {j k l : ℕ}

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

/-- **The wedge pairing is nondegenerate**, for forms with values in a normed space. On a space with
a basis `b` indexed by `Fin (k + l)`, a `k`-form `φ` whose wedge product with every real `l`-form
vanishes on `b` is zero. The wedge product is taken for a pairing `μ` of the coefficients of `φ`
with `ℝ` such that `μ x 1 = 0` only for `x = 0`. -/
theorem eq_zero_of_forall_pairedWedge_apply_basis_eq_zero (μ : F →L[ℝ] ℝ →L[ℝ] G)
    (hμ : ∀ x, μ x 1 = 0 → x = 0) (b : Basis (Fin (k + l)) ℝ E) {φ : E [⋀^Fin k]→L[ℝ] F}
    (h : ∀ ω : E [⋀^Fin l]→L[ℝ] ℝ, pairedWedge μ μ.continuous₂ φ ω b = 0) : φ = 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine toAlternatingMap_injective (b.ext_alternating fun s hs ↦ ?_)
  -- Extend the injective tuple of indices `s` to a permutation `σ` of all indices.
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd l) s
    (fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)) hs
  -- The product of the coordinate covectors of the remaining basis vectors.
  let ω : E [⋀^Fin l]→L[ℝ] ℝ :=
    wedgeCovectors fun j ↦ LinearMap.toContinuousLinearMap (b.coord (σ (Fin.natAdd k j)))
  have hb : (b ∘ σ : Fin (k + l) → E) =
      Fin.append (fun i ↦ b (s i)) (fun j ↦ b (σ (Fin.natAdd k j))) := by
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left, Function.comp_apply, hσ]
    · rw [Fin.append_right, Function.comp_apply]
  have hω (y : Fin l → E) (i : Fin k) (j : Fin l) :
      ω (Function.update y j (b (s i))) = 0 := by
    rw [wedgeCovectors_apply]
    refine Matrix.det_eq_zero_of_column_eq_zero j fun m ↦ ?_
    have hne : σ (Fin.castAdd l i) ≠ σ (Fin.natAdd k m) :=
      σ.injective.ne (Fin.ne_of_val_ne (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
    simp [← hσ, Finsupp.single_eq_of_ne hne.symm]
  have hω₁ : ω (fun j ↦ b (σ (Fin.natAdd k j))) = 1 := by
    rw [wedgeCovectors_apply, ← Matrix.det_one (n := Fin l) (R := ℝ)]
    congr 1
    ext m j
    simp [Matrix.one_apply, Finsupp.single_apply]
  have hval : pairedWedge μ μ.continuous₂ φ ω (b ∘ σ) = μ (φ fun i ↦ b (s i)) 1 := by
    rw [hb, pairedWedge_apply_append_of_forall _ _ _ _ _ _ hω, hω₁]
  have hperm : pairedWedge μ μ.continuous₂ φ ω (b ∘ σ) = 0 := by
    have hσ' := (pairedWedge μ μ.continuous₂ φ ω).toAlternatingMap.map_perm b σ
    rw [coe_toAlternatingMap, h ω, smul_zero] at hσ'
    exact hσ'
  exact hμ _ (hval.symm.trans hperm)

end ContinuousAlternatingMap
