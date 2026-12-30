/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.CuspidalWhittaker
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Matrix.UnipotentRadical
import TauCeti.NumberTheory.NumberField.Global.Adeles.BlockUnipotent

/-!
# Constant terms on `GLₙ(𝔸)` as means over matrices

Let `K` be a number field with adeles `𝔸`. For a splitting of the coordinates of `GLₙ` into two
blocks, let `N` be the group of the matrices `[[1, X], [0, 1]]`, the unipotent radical of a maximal
parabolic subgroup. For a continuous function left invariant under `N(K)`, this file identifies the
constant term `Subgroup.constantTerm` along `N(𝔸)` for the subgroup `GLₙ(K)` of `GLₙ(𝔸)` with the
mean over the adelic matrices `X` modulo the rational matrices. So, for such functions, the
hypothesis `TauCeti.GlobalNumberFields.HasVanishingConstantTerms` of the theorem that cuspidal
functions are determined by their Whittaker coefficients says that the constant terms along the
standard maximal parabolic subgroups vanish.

## Main results

* `TauCeti.GlobalNumberFields.constantTerm_unitriangularSubgroup_eq_quotientMean`: the constant term
  along `N(𝔸)` of a continuous function left invariant under `N(K)`, as a mean over matrices.
* `TauCeti.GlobalNumberFields.hasVanishingConstantTerms_iff_constantTerm_eq_zero`: the comparison
  with `TauCeti.GlobalNumberFields.HasVanishingConstantTerms`.
-/

public section

noncomputable section

open Matrix NumberField MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

section Block

variable {m : Type*} [Fintype m] [DecidableEq m] (p : m → Prop) [DecidablePred p]

variable (K) in
/-- **Constant terms as means over matrices.** Let `N` be the group of the matrices
`[[1, X], [0, 1]]` for the blocks `p` and `¬ p` of coordinates. The constant term along `N(𝔸)`, for
the subgroup `GLₙ(K)` of `GLₙ(𝔸)`, of a continuous function `φ` left invariant under `N(K)` is the
mean of `X ↦ φ ([[1, X], [0, 1]] g)` over the adelic matrices modulo the rational matrices. -/
theorem constantTerm_unitriangularSubgroup_eq_quotientMean {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : GL m 𝔸[K] → E} (hc : Continuous φ)
    (hφ : ∀ γ ∈ (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range ⊓
      unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K], ∀ g, φ (γ * g) = φ g) (g : GL m 𝔸[K]) :
    (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.constantTerm
        (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K]) φ g =
      (principalMatrixSubgroup K {i // p i} {i // ¬ p i}).quotientMean fun X ↦
        φ ((Equiv.sumCompl p).reindexGL 𝔸[K] (upperBlockGL X) * g) := by
  borelize ↥(unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K]) (GL m 𝔸[K]) E
  let μ : Measure (Matrix {i // p i} {i // ¬ p i} 𝔸[K]) := addHaar
  have := isHaarMeasure_map_blockUnipotentHomeomorph p μ
  have : SecondCountableTopology (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K]) :=
    (blockUnipotentHomeomorph 𝔸[K] p).symm.isEmbedding.secondCountableTopology
  have hmean := AddSubgroup.quotientMean_eq_setAverage (principalMatrixSubgroup K _ _) μ
    (isAddFundamentalDomain_op_iff.2 (isAddFundamentalDomain_matrix_adeleFundamentalDomain K μ))
    (F := fun X ↦ φ (blockUnipotentHomeomorph 𝔸[K] p X * g)) (fun X Y hY ↦ by
      rw [add_comm, blockUnipotentHomeomorph_add, Subgroup.coe_mul, mul_assoc]
      exact hφ _ ⟨(blockUnipotentHomeomorph_mem_subgroupOf_range_map_iff K p).2 hY,
        SetLike.coe_mem _⟩ _)
    (hc.comp ((continuous_subtypeVal.comp (blockUnipotentHomeomorph 𝔸[K] p).continuous).mul
      continuous_const))
  simp only [← coe_blockUnipotentHomeomorph]
  rw [Subgroup.constantTerm_eq_setAverage
    (isFundamentalDomain_preimage_blockUnipotentHomeomorph_symm K p
      (μ.map (blockUnipotentHomeomorph 𝔸[K] p))) hc.measurable hφ, hmean]
  refine (setAverage_comp_preimage_of_map_eq_smul (a := 1)
    (e := (blockUnipotentHomeomorph 𝔸[K] p).toMeasurableEquiv) (one_smul _ _).symm one_ne_zero
      ENNReal.one_ne_top _ _).symm.trans ?_
  simp only [Homeomorph.toMeasurableEquiv_coe, ← Set.preimage_comp, Homeomorph.symm_comp_self,
    Set.preimage_id]

end Block

/-- **`HasVanishingConstantTerms` in terms of constant terms.** A continuous function `φ` on
`GL (n + 1)` over the adeles, invariant under the upper-unitriangular matrices over `K`, has
vanishing constant terms exactly when its constant terms along the unipotent radicals of the
standard maximal parabolic subgroups vanish. -/
theorem hasVanishingConstantTerms_iff_constantTerm_eq_zero {n : ℕ}
    {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} (hc : Continuous φ)
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) :
    HasVanishingConstantTerms φ ↔ ∀ k : Fin n,
      (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.constantTerm
        (unitriangularSubgroup (fun i ↦ decide (¬ i ≤ k.castSucc)) 𝔸[K]) φ = 0 := by
  rw [hasVanishingConstantTerms_iff]
  refine forall_congr' fun k ↦ Iff.trans (forall_congr' fun g ↦ ?_) funext_iff.symm
  rw [constantTerm_unitriangularSubgroup_eq_quotientMean K _ hc ?_, Pi.zero_apply]
  intro δ hδ g
  obtain ⟨⟨γ, rfl⟩, hγ⟩ := Subgroup.mem_inf.1 hδ
  rw [← Subgroup.mem_comap, comap_generalLinearGroupMap_unitriangularSubgroup _
    (algebraMap K 𝔸[K]).injective] at hγ
  obtain ⟨T, rfl⟩ := (mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL _).1 hγ
  have h := hφ ⟨_, reindexGL_sumCompl_upperBlockGL_mem_upperUnitriangularGroup
    (fun _ _ ↦ le_trans) T⟩ g
  rwa [UpperUnitriangularGroup.coe_map] at h

end TauCeti.GlobalNumberFields
