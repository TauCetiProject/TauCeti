/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compactness of the additive adelic matrix quotient

The quotient of the adelic matrices by `TauCeti.GlobalNumberFields.principalMatrixSubgroup`
is compact for any row and column index types.
So is the quotient of the adelic matrices given by their archimedean and finite components by
`TauCeti.GlobalNumberFields.principalMatrixProdSubgroup`, the image of the compact set of
`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`.

The mean (`AddSubgroup.quotientMean`) over this compact quotient is unchanged by scaling by a
nonzero element of `K` (`TauCeti.GlobalNumberFields.quotientMean_comp_algebraMap_smul`) and by
`X ↦ -Xᵀ` (`TauCeti.GlobalNumberFields.quotientMean_comp_neg_transpose`).
-/

public section

open NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The additive quotient of adelic matrices by the rational matrices is compact. -/
instance compactSpace_quotient_principalMatrixSubgroup (m n : Type*) :
    CompactSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n) := by
  refine QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ
    (isCompact_closure_matrix_adeleFundamentalDomain K) (Set.eq_univ_of_forall fun M ↦ ?_)
  obtain ⟨T, hT⟩ := (existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K M).exists
  exact Set.mem_add.mpr ⟨M - T.map (algebraMap K 𝔸[K]), subset_closure hT,
    T.map (algebraMap K 𝔸[K]), by simp, sub_add_cancel _ _⟩

/-- **The quotient of the adelic matrices by the matrices over `K` is compact**: it is the image of
the compact set of `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`. -/
instance compactSpace_quotient_principalMatrixProdSubgroup (ι κ : Type*) :
    CompactSpace ((Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]) ⧸
      principalMatrixProdSubgroup K ι κ) := by
  obtain ⟨C, hC, hcover⟩ := exists_isCompact_forall_exists_add_map_mem K ι κ
  refine ⟨Set.eq_univ_of_forall (fun x ↦ ?_) ▸ hC.image continuous_quot_mk⟩
  obtain ⟨M, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨q, hq⟩ := hcover M
  exact ⟨_, hq, QuotientAddGroup.mk_add_of_mem M (b := (q.map _, q.map _))
    ((mem_principalMatrixProdSubgroup K).2 ⟨q, rfl⟩)⟩

variable {K} in
/-- **Scaling the mean over rational adelic matrices.** For `e ∈ K` nonzero and a continuous
function `F` on `M_{ι × κ}(𝔸)` invariant under the rational matrices, the mean over
`M_{ι × κ}(𝔸) / M_{ι × κ}(K)` of `M ↦ F(e M)` is the mean of `F`. -/
theorem quotientMean_comp_algebraMap_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : K} (he : e ≠ 0) {F : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K] → X}
    (hF : ∀ M, ∀ r ∈ principalMatrixProdSubgroup K ι κ, F (M + r) = F M) (hc : Continuous F) :
    ((principalMatrixProdSubgroup K ι κ).quotientMean fun M ↦
        F (algebraMap K (InfiniteAdeleRing K) e • M.1, algebraMap K 𝔸ᶠ[K] e • M.2)) =
      (principalMatrixProdSubgroup K ι κ).quotientMean F := by
  -- Scaling by `e` is a continuous additive automorphism preserving the rational matrices.
  let π : (Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]) →+
      Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K] :=
    (DistribSMul.toAddMonoidHom _ (algebraMap K (InfiniteAdeleRing K) e)).prodMap
      (DistribSMul.toAddMonoidHom _ (algebraMap K 𝔸ᶠ[K] e))
  have hπ (M : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]) :
      π M = (algebraMap K (InfiniteAdeleRing K) e • M.1, algebraMap K 𝔸ᶠ[K] e • M.2) := rfl
  have hcont : Continuous π := by
    simp only [funext hπ]
    fun_prop
  have hle : principalMatrixProdSubgroup K ι κ ≤ (principalMatrixProdSubgroup K ι κ).comap π :=
    fun M hM ↦ by
      obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup K).mp hM
      refine (mem_principalMatrixProdSubgroup K).mpr ⟨e • q, ?_⟩
      rw [hπ]
      refine Prod.ext ?_ ?_ <;> ext <;> simp
  have hsurj : Function.Surjective (QuotientAddGroup.map _ _ π hle) := by
    refine QuotientAddGroup.map_surjective_of_surjective _ _ _
      (QuotientAddGroup.mk_surjective.comp fun M ↦ ?_) hle
    refine ⟨(algebraMap K (InfiniteAdeleRing K) e⁻¹ • M.1, algebraMap K 𝔸ᶠ[K] e⁻¹ • M.2), ?_⟩
    simp only [hπ, smul_smul, ← map_mul, mul_inv_cancel₀ he, map_one, one_smul]
  exact AddSubgroup.quotientMean_comp_of_surjective _ _ hcont hle hsurj hF hc

variable {K} in
/-- **Means over adelic matrices and transposition.** For a function `F` on `M_{κ × ι}(𝔸)`
invariant under the rational matrices, the mean over `M_{ι × κ}(𝔸) / M_{ι × κ}(K)` of `X ↦ F (-Xᵀ)`
is the mean of `F`. -/
theorem quotientMean_comp_neg_transpose {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Matrix κ ι 𝔸[K] → E} (hF : ∀ Y, ∀ T ∈ principalMatrixSubgroup K κ ι, F (Y + T) = F Y) :
    (principalMatrixSubgroup K ι κ).quotientMean (fun X ↦ F (-X.transpose)) =
      (principalMatrixSubgroup K κ ι).quotientMean F := by
  let e : Matrix ι κ 𝔸[K] ≃ₜ+ Matrix κ ι 𝔸[K] :=
    { (Matrix.transposeAddEquiv ι κ 𝔸[K]).trans (AddEquiv.neg _) with
      continuous_toFun := continuous_id.matrix_transpose.neg
      continuous_invFun := continuous_neg.matrix_transpose }
  have he (X : Matrix ι κ 𝔸[K]) : e X = -X.transpose := rfl
  refine AddSubgroup.quotientMean_comp_continuousAddEquiv _ _ e ?_ hF
  ext Y
  simp only [AddSubgroup.mem_map, mem_principalMatrixSubgroup]
  constructor
  · rintro ⟨_, ⟨T, rfl⟩, rfl⟩
    exact ⟨-T.transpose, .trans (by ext; simp) (he _).symm⟩
  · rintro ⟨T, rfl⟩
    exact ⟨_, ⟨-T.transpose, rfl⟩, (he _).trans (by ext; simp)⟩

end TauCeti.GlobalNumberFields
