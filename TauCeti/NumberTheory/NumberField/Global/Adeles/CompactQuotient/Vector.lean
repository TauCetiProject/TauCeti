/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
import TauCeti.Analysis.Matrix.GeneralLinearGroup.ContinuousLinearEquiv
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.Topology.Algebra.Group.Quotient.Basic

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

* `TauCeti.GlobalNumberFields.principalVectorSubgroup_def`: `K^ι` as a product of subgroups, and
  `TauCeti.GlobalNumberFields.mem_principalVectorSubgroup`: membership in it.
* `TauCeti.GlobalNumberFields.compactSpace_quotient_principalVectorSubgroup`: `𝔸^ι / K^ι` is
  compact.
* `TauCeti.GlobalNumberFields.addChar_add_apply_of_mem_principalVectorSubgroup`: periodicity of a
  character of `𝔸` trivial on `K` at a coordinate.
* `TauCeti.GlobalNumberFields.extendByZero_mem_principalVectorSubgroup`: extension by zero of
  vectors over `K`.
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
noncomputable def principalVectorSubgroup : AddSubgroup (ι → 𝔸[K]) :=
  AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K

/-- The subgroup `K^ι` of `𝔸^ι` is the product over `ι` of copies of the subgroup `K` of `𝔸`. -/
theorem principalVectorSubgroup_def :
    principalVectorSubgroup K ι =
      AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K :=
  (rfl)

/-- The quotient of the adelic vectors by the vectors over `K` is compact. -/
instance compactSpace_quotient_principalVectorSubgroup :
    CompactSpace ((ι → 𝔸[K]) ⧸ principalVectorSubgroup K ι) := by
  rw [principalVectorSubgroup_def]
  exact AddSubgroup.compactSpace_quotient_pi fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K

/-- For finite `ι`, the subgroup `K^ι` of `𝔸^ι` is countable. -/
instance countable_principalVectorSubgroup [Finite ι] :
    Countable (principalVectorSubgroup K ι) := by
  rw [principalVectorSubgroup_def]
  infer_instance

variable {K ι}

variable (K) in
/-- The subgroup `K^ι` of `𝔸^ι` consists of the entrywise images of the vectors over `K`. -/
@[simp]
theorem mem_principalVectorSubgroup {x : ι → 𝔸[K]} :
    x ∈ principalVectorSubgroup K ι ↔ ∃ ξ : ι → K, algebraMap K 𝔸[K] ∘ ξ = x := by
  rw [principalVectorSubgroup_def, mem_pi_principalSubgroup_iff]

/-- A character `ψ` of `𝔸` trivial on `K`, evaluated at a coordinate of a vector in `𝔸^ι`, is
invariant under translation by `K^ι`. -/
theorem addChar_add_apply_of_mem_principalVectorSubgroup {M : Type*} [Monoid M]
    {ψ : AddChar 𝔸[K] M} (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (i : ι) (x : ι → 𝔸[K])
    {y : ι → 𝔸[K]} (hy : y ∈ principalVectorSubgroup K ι) : ψ ((x + y) i) = ψ (x i) := by
  obtain ⟨ξ, rfl⟩ := (mem_principalVectorSubgroup K).1 hy
  rw [Pi.add_apply, AddChar.map_add_eq_mul, Function.comp_apply, hK, mul_one]

/-- Extension by zero along a map of index types maps `K^ι` into `K^κ`. -/
theorem extendByZero_mem_principalVectorSubgroup {κ : Type*} (e : ι → κ) {x : ι → 𝔸[K]}
    (hx : x ∈ principalVectorSubgroup K ι) :
    Function.ExtendByZero.linearMap 𝔸[K] 𝔸[K] e x ∈ principalVectorSubgroup K κ := by
  obtain ⟨ξ, rfl⟩ := (mem_principalVectorSubgroup K).1 hx
  refine (mem_principalVectorSubgroup K).2 ⟨Function.extend e ξ 0, funext fun j ↦ ?_⟩
  rw [Function.ExtendByZero.linearMap_apply, Function.comp_apply,
    Function.apply_extend (algebraMap K 𝔸[K]), Pi.comp_zero, map_zero, Function.const_zero]

/-- The mean over `𝔸^ι / K^ι` of a continuous function invariant under `K^ι` is its average over the
fundamental domain `(F × Ô)^ι`, for any Haar measure. -/
theorem quotientMean_principalVectorSubgroup_eq_setAverage [Finite ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (ι → 𝔸[K])) [μ.IsAddHaarMeasure]
    {F : (ι → 𝔸[K]) → E} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ principalVectorSubgroup K ι, F (x + h) = F x) :
    (principalVectorSubgroup K ι).quotientMean F =
      ⨍ x in Set.univ.pi fun _ ↦ adeleFundamentalDomain K, F x ∂μ := by
  have h : IsAddFundamentalDomain (principalVectorSubgroup K ι).op
      (Set.univ.pi fun _ ↦ adeleFundamentalDomain K) μ := by
    rw [principalVectorSubgroup_def]
    exact isAddFundamentalDomain_op_iff.2 (isAddFundamentalDomain_pi_adeleFundamentalDomain K μ)
  exact AddSubgroup.quotientMean_eq_setAverage _ μ h hper hF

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
    obtain ⟨ξ, rfl⟩ := (mem_principalVectorSubgroup K).1 hx
    exact (mem_principalVectorSubgroup K).2
      ⟨(δ : Matrix ι ι K) *ᵥ ξ, funext fun i ↦ RingHom.map_mulVec (algebraMap K 𝔸[K]) _ _ i⟩
  let e := (GeneralLinearGroup.toContinuousLinearEquiv
    (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ)).toContinuousAddEquiv
  have he (x) : e x = (γ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x := by simp [e]
  simp only [← he]
  refine AddSubgroup.quotientMean_comp_continuousAddEquiv _ _ e (le_antisymm ?_ fun x hx ↦ ?_) hper
  · rintro _ ⟨x, hx, rfl⟩
    exact he x ▸ hmem γ hx
  · refine ⟨_, hmem γ⁻¹ hx, (he _).trans ?_⟩
    simp [mulVec_mulVec, ← Matrix.map_mul]

end TauCeti.GlobalNumberFields
