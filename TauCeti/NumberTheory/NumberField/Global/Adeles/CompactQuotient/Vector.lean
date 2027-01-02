/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
import TauCeti.Analysis.Matrix.GeneralLinearGroup.ContinuousLinearEquiv
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The compact quotient of the adelic vectors by the rational vectors

Let `K` be a number field with adeles `𝔸` and `ι` an index type. The quotient `𝔸^ι / K^ι` is a
compact group. The subgroup `K^ι` is written as the product over `ι` of copies of
`NumberField.AdeleRing.principalSubgroup`, with membership described by
`TauCeti.GlobalNumberFields.mem_pi_principalSubgroup_iff`. For finite `ι`, this file computes the
mean (`AddSubgroup.quotientMean`) over the quotient of a continuous function invariant under `K^ι`
as its average over the fundamental domain `(F × Ô)^ι`, and shows that the mean of a function
invariant under `K^ι` is unchanged by a linear change of variables in `GL_ι(K)`.

`TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix` has the corresponding
quotient of matrices.

## Main results

* `TauCeti.GlobalNumberFields.compactSpace_quotient_pi_principalSubgroup`: `𝔸^ι / K^ι` is
  compact.
* `TauCeti.GlobalNumberFields.addChar_add_apply_of_mem_pi_principalSubgroup`: periodicity of a
  character of `𝔸` trivial on `K` at a coordinate.
* `TauCeti.GlobalNumberFields.extendByZero_mem_pi_principalSubgroup`: extension by zero of
  vectors over `K`.
* `TauCeti.GlobalNumberFields.quotientMean_pi_principalSubgroup_eq_setAverage`: for continuous
  functions invariant under `K^ι`, means over `𝔸^ι / K^ι` are averages over `(F × Ô)^ι`.
* `TauCeti.GlobalNumberFields.quotientMean_comp_map_mulVec`: change of variables by `GL_ι(K)` in the
  mean of a function invariant under `K^ι`.
* `TauCeti.GlobalNumberFields.quotientMean_comp_map_vecMul`: for a nonzero row vector `a` over `K`,
  the mean of `X ↦ F (a X)` over the adelic matrices modulo the rational matrices is the mean
  of `F`.
-/

public section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (ι : Type*)

/-- The quotient of the adelic vectors by the vectors over `K` is compact. -/
instance compactSpace_quotient_pi_principalSubgroup :
    CompactSpace ((ι → 𝔸[K]) ⧸
      AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) :=
  AddSubgroup.compactSpace_quotient_pi fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K

variable {K ι}

/-- A character `ψ` of `𝔸` trivial on `K`, evaluated at a coordinate of a vector in `𝔸^ι`, is
invariant under translation by `K^ι`. -/
theorem addChar_add_apply_of_mem_pi_principalSubgroup {M : Type*} [Monoid M]
    {ψ : AddChar 𝔸[K] M} (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (i : ι) (x : ι → 𝔸[K])
    {y : ι → 𝔸[K]}
    (hy : y ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) :
    ψ ((x + y) i) = ψ (x i) := by
  obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hy
  rw [Pi.add_apply, AddChar.map_add_eq_mul, Function.comp_apply, hK, mul_one]

/-- Extension by zero along a map of index types maps `K^ι` into `K^κ`. -/
theorem extendByZero_mem_pi_principalSubgroup {κ : Type*} (e : ι → κ) {x : ι → 𝔸[K]}
    (hx : x ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) :
    Function.ExtendByZero.linearMap 𝔸[K] 𝔸[K] e x ∈
      AddSubgroup.pi Set.univ fun _ : κ ↦ AdeleRing.principalSubgroup (𝓞 K) K := by
  obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
  refine (mem_pi_principalSubgroup_iff K).2 ⟨Function.extend e ξ 0, funext fun j ↦ ?_⟩
  rw [Function.ExtendByZero.linearMap_apply, Function.comp_apply,
    Function.apply_extend (algebraMap K 𝔸[K]), Pi.comp_zero, map_zero, Function.const_zero]

/-- The mean over `𝔸^ι / K^ι` of a continuous function invariant under `K^ι` is its average over the
fundamental domain `(F × Ô)^ι`, for any Haar measure. -/
theorem quotientMean_pi_principalSubgroup_eq_setAverage [Finite ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (ι → 𝔸[K])) [μ.IsAddHaarMeasure]
    {F : (ι → 𝔸[K]) → E} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K,
      F (x + h) = F x) :
    (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean F =
      ⨍ x in Set.univ.pi fun _ ↦ adeleFundamentalDomain K, F x ∂μ := by
  have h : IsAddFundamentalDomain
      (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K).op
      (Set.univ.pi fun _ ↦ adeleFundamentalDomain K) μ :=
    isAddFundamentalDomain_op_iff.2 (isAddFundamentalDomain_pi_adeleFundamentalDomain K μ)
  exact AddSubgroup.quotientMean_eq_setAverage _ μ h hper hF

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E]

/-- **Change of variables by a rational matrix.** For `γ ∈ GL_ι(K)` and a function `F` on `𝔸^ι`
invariant under `K^ι`, the mean over `𝔸^ι / K^ι` of `x ↦ F (γ x)` is the mean of `F`. -/
theorem quotientMean_comp_map_mulVec [NormedSpace ℝ E] [DecidableEq ι] (γ : GL ι K)
    {F : (ι → 𝔸[K]) → E}
    (hper : ∀ x, ∀ h ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K,
      F (x + h) = F x) :
    (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean
        (fun x ↦ F ((γ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x)) =
      (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean F := by
  have hmem (δ : GL ι K) {x : ι → 𝔸[K]}
      (hx : x ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) :
      (δ : Matrix ι ι K).map (algebraMap K 𝔸[K]) *ᵥ x ∈
        AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K := by
    obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
    exact (mem_pi_principalSubgroup_iff K).2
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

/-- **Means along a row.** For a nonzero row vector `a ∈ K^ι` and a continuous function `F` on `𝔸^κ`
invariant under `K^κ`, the mean over `M_{ι × κ}(𝔸) / M_{ι × κ}(K)` of `X ↦ F (a X)` is the mean of
`F` over `𝔸^κ / K^κ`. -/
theorem quotientMean_comp_map_vecMul [NormedSpace ℝ E] {κ : Type*} {a : ι → K} (ha : a ≠ 0)
    {F : (κ → 𝔸[K]) → E}
    (hF : ∀ x, ∀ h ∈ AddSubgroup.pi Set.univ fun _ : κ ↦ AdeleRing.principalSubgroup (𝓞 K) K,
      F (x + h) = F x) (hc : Continuous F) :
    (principalMatrixSubgroup K ι κ).quotientMean
        (fun X ↦ F ((fun i ↦ algebraMap K 𝔸[K] (a i)) ᵥ* X)) =
      (AddSubgroup.pi Set.univ fun _ : κ ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean F := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  let π : Matrix ι κ 𝔸[K] →+ (κ → 𝔸[K]) :=
    { toFun := fun X ↦ (fun i ↦ algebraMap K 𝔸[K] (a i)) ᵥ* X
      map_zero' := vecMul_zero _
      map_add' := fun X Y ↦ vecMul_add _ _ _ }
  have hle : principalMatrixSubgroup K ι κ ≤
      (AddSubgroup.pi Set.univ fun _ : κ ↦ AdeleRing.principalSubgroup (𝓞 K) K).comap π := by
    intro X hX
    obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hX
    exact (mem_pi_principalSubgroup_iff K).2
      ⟨a ᵥ* T, funext fun j ↦ RingHom.map_vecMul (algebraMap K 𝔸[K]) _ _ j⟩
  refine AddSubgroup.quotientMean_comp_of_surjective _ _ (π := π)
    (continuous_const.matrix_vecMul continuous_id) hle
    (QuotientAddGroup.map_surjective_of_surjective _ _ _
      (QuotientAddGroup.mk_surjective.comp fun y ↦ ?_) hle) hF hc
  -- the matrix with `i`-th row `a i⁻¹ y` and other rows zero is mapped to `y`
  refine ⟨vecMulVec (Pi.single i (algebraMap K 𝔸[K] (a i)⁻¹)) y, ?_⟩
  simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, vecMul_vecMulVec, dotProduct_single,
    ← map_mul, mul_inv_cancel₀ (show a i ≠ 0 from hi), map_one, one_smul]

end TauCeti.GlobalNumberFields
