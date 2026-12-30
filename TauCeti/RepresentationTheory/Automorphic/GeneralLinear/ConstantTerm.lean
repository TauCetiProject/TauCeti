/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.CuspidalWhittaker
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block

/-!
# Constant terms on `GLₙ(𝔸)` as means over matrices

Let `K` be a number field with adeles `𝔸`. For a splitting of the coordinates of `GLₙ` into two
blocks, let `N` be the group of the matrices `[[1, X], [0, 1]]`, the unipotent radical of a maximal
parabolic subgroup. This file identifies the constant term `Subgroup.constantTerm` along `N(𝔸)` for
the subgroup `GLₙ(K)` of `GLₙ(𝔸)` with the mean over the adelic matrices `X` modulo the rational
matrices. So the hypothesis `TauCeti.GlobalNumberFields.HasVanishingConstantTerms` of the theorem
that cuspidal functions are determined by their Whittaker coefficients says that the constant terms
along the standard maximal parabolic subgroups vanish.

## Main results

* `TauCeti.GlobalNumberFields.constantTerm_unitriangularSubgroup_eq_quotientMean`: the constant term
  along `N(𝔸)` as a mean over matrices.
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

/-- The matrices `[[1, X], [0, 1]]` for the blocks `p` and `¬ p` of coordinates, parametrized
by `X`. -/
private def blockHomeomorph (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Matrix {i // p i} {i // ¬ p i} R ≃ₜ unitriangularSubgroup (fun i ↦ decide (¬ p i)) R where
  toFun X := ⟨(Equiv.sumCompl p).reindexGL R (upperBlockGL X),
    (mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL p).2 ⟨X, rfl⟩⟩
  invFun u := .of fun i j ↦ (u : GL m R) i j
  left_inv X := by
    ext i j
    simp [coe_reindexGL_sumCompl_upperBlockGL_apply, i.property, j.property]
  right_inv u := by
    obtain ⟨_, hu⟩ := u
    obtain ⟨X, rfl⟩ := (mem_unitriangularSubgroup_iff_exists_reindexGL_upperBlockGL p).1 hu
    congr
    ext i j
    simp [coe_reindexGL_sumCompl_upperBlockGL_apply, i.property, j.property]
  continuous_toFun := (((Equiv.sumCompl p).continuous_reindexGL (R := R)).comp
    continuous_upperBlockGL).subtype_mk _
  continuous_invFun := continuous_matrix fun i j ↦
    (Units.continuous_val.comp continuous_subtypeVal).matrix_elem i.val j.val

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

private theorem coe_blockHomeomorph (X : Matrix {i // p i} {i // ¬ p i} R) :
    (blockHomeomorph p R X : GL m R) = (Equiv.sumCompl p).reindexGL R (upperBlockGL X) :=
  rfl

private theorem blockHomeomorph_add (X Y : Matrix {i // p i} {i // ¬ p i} R) :
    blockHomeomorph p R (X + Y) = blockHomeomorph p R X * blockHomeomorph p R Y :=
  Subtype.ext (by simp [coe_blockHomeomorph])

private theorem isHaarMeasure_map_blockHomeomorph
    [MeasurableSpace (Matrix {i // p i} {i // ¬ p i} R)]
    [BorelSpace (Matrix {i // p i} {i // ¬ p i} R)]
    [MeasurableSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) R)]
    [BorelSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) R)]
    (μ : Measure (Matrix {i // p i} {i // ¬ p i} R)) [μ.IsAddHaarMeasure] :
    (μ.map (blockHomeomorph p R)).IsHaarMeasure := by
  let e := blockHomeomorph p R
  have : (μ.map e).IsMulLeftInvariant := by
    refine (forall_measure_preimage_mul_iff _).1 fun u s _ ↦ ?_
    obtain ⟨X, rfl⟩ := e.surjective u
    have hpre : e ⁻¹' ((e X * ·) ⁻¹' s) = (X + ·) ⁻¹' (e ⁻¹' s) := by
      ext Y
      simp only [Set.mem_preimage, e, blockHomeomorph_add]
    rw [e.measurableEmbedding.map_apply, e.measurableEmbedding.map_apply, hpre,
      measure_preimage_add]
  have : (μ.map e).IsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  have : IsFiniteMeasureOnCompacts (μ.map e) := Measure.IsFiniteMeasureOnCompacts.map μ e
  exact {}

variable (K) in
private theorem blockHomeomorph_mem_iff {X : Matrix {i // p i} {i // ¬ p i} 𝔸[K]} :
    blockHomeomorph p 𝔸[K] X ∈ (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.subgroupOf
      (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K]) ↔ X ∈ principalMatrixSubgroup K _ _ := by
  rw [Subgroup.mem_subgroupOf, coe_blockHomeomorph, mem_principalMatrixSubgroup]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨.of fun i j ↦ γ i j, ?_⟩
    ext i j
    have h := congrArg (fun g : GL m 𝔸[K] ↦ g i j) hγ
    simpa [coe_reindexGL_sumCompl_upperBlockGL_apply, i.property, j.property] using h
  · rintro ⟨T, rfl⟩
    exact ⟨(Equiv.sumCompl p).reindexGL K (upperBlockGL T), by simp⟩

private theorem isFundamentalDomain_blockHomeomorph
    [MeasurableSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])]
    [BorelSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])]
    (ν : Measure (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])) :
    IsFundamentalDomain ((GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.subgroupOf
        (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K]))
      ((blockHomeomorph p 𝔸[K]).symm ⁻¹' {X | ∀ i j, X i j ∈ adeleFundamentalDomain K}) ν := by
  refine .mk' ((isAddFundamentalDomain_matrix_adeleFundamentalDomain K
    (ν.map (blockHomeomorph p 𝔸[K]).symm)).nullMeasurableSet.preimage
      ((blockHomeomorph p 𝔸[K]).symm.measurable.quasiMeasurePreserving ν)) fun u ↦ ?_
  obtain ⟨X, rfl⟩ := (blockHomeomorph p 𝔸[K]).surjective u
  have hsub (T : Matrix {i // p i} {i // ¬ p i} K) :
      (blockHomeomorph p 𝔸[K]).symm (blockHomeomorph p 𝔸[K] (T.map (algebraMap K 𝔸[K])) *
        blockHomeomorph p 𝔸[K] X) = X - (-T).map (algebraMap K 𝔸[K]) := by
    rw [← blockHomeomorph_add, Homeomorph.symm_apply_apply, Matrix.map_neg _ (map_neg _),
      sub_neg_eq_add, add_comm]
  obtain ⟨T, hT, hTu⟩ := existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K X
  refine ⟨⟨blockHomeomorph p 𝔸[K] ((-T).map (algebraMap K 𝔸[K])), (blockHomeomorph_mem_iff K p).2
    ((mem_principalMatrixSubgroup K).2 ⟨-T, rfl⟩)⟩, ?_, ?_⟩
  · simpa only [Subgroup.smul_def, smul_eq_mul, Set.mem_preimage, Set.mem_ofPred_eq, hsub,
      neg_neg] using hT
  · rintro ⟨γ, hγ⟩ hγX
    obtain ⟨Y, rfl⟩ := (blockHomeomorph p 𝔸[K]).surjective γ
    obtain ⟨S, rfl⟩ := (mem_principalMatrixSubgroup K).1 ((blockHomeomorph_mem_iff K p).1 hγ)
    have hS : -S = T := hTu _ <| by
      simpa only [Subgroup.smul_def, smul_eq_mul, Set.mem_preimage, Set.mem_ofPred_eq, hsub]
        using hγX
    simp only [← hS, neg_neg]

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
  have := isHaarMeasure_map_blockHomeomorph p μ
  have : SecondCountableTopology (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K]) :=
    (blockHomeomorph p 𝔸[K]).symm.isEmbedding.secondCountableTopology
  have hmean := AddSubgroup.quotientMean_eq_setAverage (principalMatrixSubgroup K _ _) μ
    (isAddFundamentalDomain_op_iff.2 (isAddFundamentalDomain_matrix_adeleFundamentalDomain K μ))
    (F := fun X ↦ φ (blockHomeomorph p 𝔸[K] X * g)) (fun X Y hY ↦ by
      rw [add_comm, blockHomeomorph_add, Subgroup.coe_mul, mul_assoc]
      exact hφ _ ⟨(blockHomeomorph_mem_iff K p).2 hY, SetLike.coe_mem _⟩ _)
    (hc.comp ((continuous_subtypeVal.comp (blockHomeomorph p 𝔸[K]).continuous).mul
      continuous_const))
  simp only [← coe_blockHomeomorph]
  rw [Subgroup.constantTerm_eq_setAverage (isFundamentalDomain_blockHomeomorph p
    (μ.map (blockHomeomorph p 𝔸[K]))) hc.measurable hφ, hmean]
  refine (setAverage_comp_preimage_of_map_eq_smul (a := 1)
    (e := (blockHomeomorph p 𝔸[K]).toMeasurableEquiv) (one_smul _ _).symm one_ne_zero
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
