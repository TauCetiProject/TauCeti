/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The compact quotient of the adelic vectors by the rational vectors

Let `K` be a number field with adeles `𝔸` and `ι` an index type. The quotient `𝔸^ι / K^ι` is a
compact group. For finite `ι`, this file computes means (`AddSubgroup.quotientMean`) over it as
averages over the fundamental domain `(F × Ô)^ι`, and shows that they are unchanged by a linear
change of variables in `GL_ι(K)`.

`TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix` has the corresponding
quotient of matrices.

## Main definitions

* `TauCeti.GlobalNumberFields.principalVectorSubgroup`: the subgroup `K^ι` of `𝔸^ι`.

## Main results

* `TauCeti.GlobalNumberFields.compactSpace_quotient_principalVectorSubgroup`: `𝔸^ι / K^ι` is
  compact.
* `TauCeti.GlobalNumberFields.quotientMean_principalVectorSubgroup_eq_setAverage`: means over
  `𝔸^ι / K^ι` are averages over `(F × Ô)^ι`.
* `TauCeti.GlobalNumberFields.quotientMean_comp_map_mulVec`: change of variables by `GL_ι(K)`.
-/

public section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (ι : Type*)

/-- The vectors `K^ι` over `K` as an additive subgroup of the adelic vectors `𝔸^ι`. -/
noncomputable abbrev principalVectorSubgroup : AddSubgroup (ι → 𝔸[K]) :=
  AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K

/-- The quotient of the adelic vectors by the vectors over `K` is compact. -/
instance compactSpace_quotient_principalVectorSubgroup :
    CompactSpace ((ι → 𝔸[K]) ⧸ principalVectorSubgroup K ι) := by
  refine QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ
    (isCompact_univ_pi fun _ : ι ↦ isCompact_closure_adeleFundamentalDomain K)
    (Set.eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨ξ, hξ, -⟩ := existsUnique_sub_algebraMap_mem_pi_adeleFundamentalDomain K x
  exact Set.mem_add.mpr ⟨_, fun i hi ↦ subset_closure (hξ i hi), _,
    (mem_pi_principalSubgroup_iff K).2 ⟨ξ, rfl⟩, funext fun i ↦ sub_add_cancel _ _⟩

variable {K ι}

/-- The mean over `𝔸^ι / K^ι` of a continuous function invariant under `K^ι` is its average over the
fundamental domain `(F × Ô)^ι`, for any Haar measure. -/
theorem quotientMean_principalVectorSubgroup_eq_setAverage [Finite ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (ι → 𝔸[K])) [μ.IsAddHaarMeasure]
    {F : (ι → 𝔸[K]) → E} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ principalVectorSubgroup K ι, F (x + h) = F x) :
    (principalVectorSubgroup K ι).quotientMean F =
      ⨍ x in Set.univ.pi fun _ ↦ adeleFundamentalDomain K, F x ∂μ :=
  AddSubgroup.quotientMean_eq_setAverage _ μ
    (isAddFundamentalDomain_pi_adeleFundamentalDomain K μ) hper hF

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E]

/-- **Change of variables by a rational matrix.** For `γ ∈ GL_ι(K)` and a function `F` on `𝔸^ι`
invariant under `K^ι`, the mean over `𝔸^ι / K^ι` of `x ↦ F (γ x)` is the mean of `F`. -/
theorem quotientMean_comp_map_mulVec [NormedSpace ℝ E] [DecidableEq ι] (γ : GL ι K)
    {F : (ι → 𝔸[K]) → E} (hper : ∀ x, ∀ h ∈ principalVectorSubgroup K ι, F (x + h) = F x) :
    (principalVectorSubgroup K ι).quotientMean
        (fun x ↦ F ((γ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x)) =
      (principalVectorSubgroup K ι).quotientMean F := by
  have hmem (δ : GL ι K) {x : ι → 𝔸[K]} (hx : x ∈ principalVectorSubgroup K ι) :
      (δ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x ∈ principalVectorSubgroup K ι := by
    obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
    exact (mem_pi_principalSubgroup_iff K).2
      ⟨(δ : Matrix ι ι K) *ᵥ ξ, funext fun i ↦ RingHom.map_mulVec (algebraMap K 𝔸[K]) _ _ i⟩
  let e : (ι → 𝔸[K]) ≃ₜ+ (ι → 𝔸[K]) :=
    { toFun x := (γ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x
      invFun x := ((γ⁻¹ : GL ι K) : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x
      left_inv x := by simp [mulVec_mulVec, ← Matrix.map_mul]
      right_inv x := by simp [mulVec_mulVec, ← Matrix.map_mul]
      map_add' := mulVec_add _
      continuous_toFun := continuous_const.matrix_mulVec continuous_id
      continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  refine AddSubgroup.quotientMean_comp_continuousAddEquiv _ _ e (le_antisymm ?_ fun x hx ↦ ?_) hper
  · rintro _ ⟨x, hx, rfl⟩
    exact hmem γ hx
  · exact ⟨e.symm x, hmem γ⁻¹ hx, e.apply_symm_apply x⟩

end TauCeti.GlobalNumberFields
