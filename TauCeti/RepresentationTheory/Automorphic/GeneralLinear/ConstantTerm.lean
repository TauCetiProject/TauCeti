/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Matrix.UnipotentRadical
import TauCeti.NumberTheory.NumberField.Global.Adeles.BlockUnipotent
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block
import TauCeti.Topology.Instances.Matrix

/-!
# Constant terms on `GLₙ(𝔸)` as means over matrices

Let `K` be a number field with adeles `𝔸`. For a splitting of the coordinates of `GLₙ` into two
blocks, let `N` be the group of the matrices `[[1, X], [0, 1]]`, the unipotent radical of a maximal
parabolic subgroup. The constant term along `N` of a function `φ` on `GLₙ(𝔸)` left invariant under
`N(K)` is the mean of `X ↦ φ ([[1, X], [0, 1]] g)` over the adelic matrices `X` modulo the rational
matrices. This file defines the functions whose constant terms along the standard maximal parabolic
subgroups vanish in terms of these means, which are convenient for computations with Fourier
coefficients, and shows that for continuous `φ` the means are the constant terms
`Subgroup.constantTerm` along `N(𝔸)` for the subgroup `GLₙ(K)` of `GLₙ(𝔸)`.

## Main definitions

* `TauCeti.GlobalNumberFields.HasVanishingConstantTerms`: the constant terms of a function on
  `GLₙ(𝔸)` along the standard maximal parabolic subgroups vanish.

## Main results

* `TauCeti.GlobalNumberFields.apply_reindexGL_upperBlockGL_add_mul_of_mem`: the integrands of the
  constant terms of a function invariant under `N(K)` are invariant under rational translations.
* `TauCeti.GlobalNumberFields.HasVanishingConstantTerms.add` and the lemmas for `0`, negatives,
  differences and scalar multiples: the condition is linear.
* `TauCeti.GlobalNumberFields.constantTerm_unitriangularSubgroup_eq_quotientMean`: the constant term
  along `N(𝔸)` of a continuous function left invariant under `N(K)`, as a mean over matrices.
* `TauCeti.GlobalNumberFields.hasVanishingConstantTerms_iff_constantTerm_eq_zero`: the comparison
  with `Subgroup.constantTerm`.
-/

public section

noncomputable section

open Matrix NumberField MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Functions with vanishing constant terms -/

section Vanishing

variable {n : ℕ}

/-- **Vanishing constant terms.** For each `k` with `0 ≤ k < n` consider the standard maximal
parabolic subgroup of `GL (n + 1)` with blocks of sizes `k + 1` and `n - k`. Its unipotent radical
consists of the matrices `[[1, X], [0, 1]]`. A function `φ` on `GL (n + 1)` over the adeles has
vanishing constant terms if for each `k` and `g` the mean of `X ↦ φ ([[1, X], [0, 1]] g)` over the
adelic matrices modulo the rational matrices is zero. -/
def HasVanishingConstantTerms (φ : GL (Fin (n + 1)) 𝔸[K] → ℂ) : Prop :=
  ∀ (k : Fin n) (g : GL (Fin (n + 1)) 𝔸[K]),
    (principalMatrixSubgroup K {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc}).quotientMean
      (fun X ↦ φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g)) = 0

/-- The definition of `HasVanishingConstantTerms`. -/
theorem hasVanishingConstantTerms_iff {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} :
    HasVanishingConstantTerms φ ↔ ∀ (k : Fin n) (g : GL (Fin (n + 1)) 𝔸[K]),
      (principalMatrixSubgroup K {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc}).quotientMean
        (fun X ↦ φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g)) = 0 :=
  Iff.rfl

variable {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ}

/-- Right translates of functions with vanishing constant terms have vanishing constant terms. -/
theorem HasVanishingConstantTerms.comp_mul_right (h : HasVanishingConstantTerms φ)
    (a : GL (Fin (n + 1)) 𝔸[K]) : HasVanishingConstantTerms fun g ↦ φ (g * a) := fun k g ↦ by
  simpa only [mul_assoc] using h k (g * a)

/-- The zero function has vanishing constant terms. -/
@[simp]
theorem hasVanishingConstantTerms_zero :
    HasVanishingConstantTerms (0 : GL (Fin (n + 1)) 𝔸[K] → ℂ) := fun _ _ ↦ by
  simp only [Pi.zero_apply, AddSubgroup.quotientMean_const]

/-- Scalar multiples of functions with vanishing constant terms have vanishing constant terms. -/
theorem HasVanishingConstantTerms.smul (h : HasVanishingConstantTerms φ) (c : ℂ) :
    HasVanishingConstantTerms (c • φ) := fun k g ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, AddSubgroup.quotientMean_const_mul, h k g, mul_zero]

/-- Negatives of functions with vanishing constant terms have vanishing constant terms. -/
theorem HasVanishingConstantTerms.neg (h : HasVanishingConstantTerms φ) :
    HasVanishingConstantTerms (-φ) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- **Periodicity of the constant term integrands.** For a function `φ` invariant under the
upper-unitriangular matrices over `K`, the function `X ↦ φ ([[1, X], [0, 1]] g)` on the unipotent
radical of a standard maximal parabolic subgroup is invariant under translation by rational
matrices. -/
theorem apply_reindexGL_upperBlockGL_add_mul_of_mem
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    (k : Fin n) (X : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K])
    {R : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K]}
    (hR : R ∈ principalMatrixSubgroup K _ _) (g : GL (Fin (n + 1)) 𝔸[K]) :
    φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL (X + R)) * g) =
      φ ((Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g) := by
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hR
  rw [reindexGL_sumCompl_upperBlockGL_add_map, mul_assoc]
  simpa only [UpperUnitriangularGroup.coe_map] using
    hφ ⟨_, reindexGL_sumCompl_upperBlockGL_mem_upperUnitriangularGroup (fun _ _ ↦ le_trans) T⟩ _

/-- Sums of continuous functions with vanishing constant terms, invariant under the
upper-unitriangular matrices over `K`, have vanishing constant terms. -/
theorem HasVanishingConstantTerms.add {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : HasVanishingConstantTerms φ₁) (h₂ : HasVanishingConstantTerms φ₂)
    (hφ₁ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ₁ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₁ g)
    (hφ₂ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ₂ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₂ g)
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂) :
    HasVanishingConstantTerms (φ₁ + φ₂) := fun k g ↦ by
  have hE : Continuous fun X : Matrix {i // i ≤ k.castSucc} {i // ¬ i ≤ k.castSucc} 𝔸[K] ↦
      (Equiv.sumCompl (· ≤ k.castSucc)).reindexGL 𝔸[K] (upperBlockGL X) * g :=
    ((Equiv.sumCompl (· ≤ k.castSucc)).continuous_reindexGL.comp continuous_upperBlockGL).mul
      continuous_const
  have h := AddSubgroup.quotientMean_add_of_continuous _
    (fun X _ hR ↦ apply_reindexGL_upperBlockGL_add_mul_of_mem hφ₁ k X hR g)
    (fun X _ hR ↦ apply_reindexGL_upperBlockGL_add_mul_of_mem hφ₂ k X hR g)
    (hc₁.comp hE) (hc₂.comp hE)
  simpa only [Pi.add_def, Function.comp_def, h₁ k g, h₂ k g, add_zero] using h

/-- Differences of continuous functions with vanishing constant terms, invariant under the
upper-unitriangular matrices over `K`, have vanishing constant terms. -/
theorem HasVanishingConstantTerms.sub {φ₁ φ₂ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (h₁ : HasVanishingConstantTerms φ₁) (h₂ : HasVanishingConstantTerms φ₂)
    (hφ₁ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ₁ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₁ g)
    (hφ₂ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ₂ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ₂ g)
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂) :
    HasVanishingConstantTerms (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg hφ₁ (fun γ g ↦ by rw [Pi.neg_apply, Pi.neg_apply, hφ₂]) hc₁ hc₂.neg

end Vanishing

/-! ### Comparison with `Subgroup.constantTerm` -/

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
      (μ.map (blockUnipotentHomeomorph 𝔸[K] p))) hφ
      (hc.comp (continuous_subtypeVal.mul continuous_const)).measurable, hmean]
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
