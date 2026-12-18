/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Basic
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Galois
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.FieldTheory.Trace
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.Topology.MetricSpace.Algebra

/-!
# The cyclotomic difference on normalized-trace kernels

Tate's estimate for the difference `σ - 1` is an injectivity bound on the kernel of
the normalized trace to a fixed level of the cyclotomic tower. Every point of that kernel
belongs to a finite level, and the difference preserves the trace-zero subspace of
that level. Finite-dimensionality gives surjectivity there, and hence on the algebraic
trace kernel of the full tower.

The difference is therefore a continuous linear automorphism of the algebraic kernel with
the prescribed inverse bound. Its extension to the completion preserves that bound.
The uniform trace bound gives a normalized trace into each complete finite level from the
completed tower. The algebraic kernel is dense in the kernel of this completed trace,
so the difference extends uniquely to the completed trace-zero summand. The
completed automorphism preserves the trace to the fixed level, and the difference
there agrees on the entire completed kernel with the extended operator.

## Main results

* `exists_sub_eq_of_mem_of_normalizedTrace_eq_zero`: finite-level surjectivity.
* `exists_equiv_normalizedTraceKerToLevel_difference`: the bounded algebraic inverse.
* `exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero`: algebraic surjectivity.
* `exists_equiv_normalizedTraceCompletionToLevel_ker_restrictNormal_difference`: the completed
  Galois difference is the bounded automorphism.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1.
-/

public section

open Algebra

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => PadicAlgCl p
local notation "K" => padicCyclotomicField p Ω

private theorem injective_of_norm_le_mul_norm {𝕜 U V : Type*} [Ring 𝕜]
    [NormedAddCommGroup U] [Module 𝕜 U] [NormedAddCommGroup V] [Module 𝕜 V]
    (D : U →ₗ[𝕜] V) {C : ℝ} (h : ∀ x, ‖x‖ ≤ C * ‖D x‖) : Function.Injective D := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hbound := h x
  rw [LinearMap.mem_ker.mp hx, _root_.norm_zero, mul_zero] at hbound
  exact norm_le_zero_iff.mp hbound

/-- The difference of a successive cyclotomic generator and the identity maps each
finite-level trace kernel onto itself. -/
theorem exists_sub_eq_of_mem_of_normalizedTrace_eq_zero (n m : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ)
    {x : Ω} (hx : x ∈ K m) (h0 : normalizedTrace (K n) Ω x = 0) :
    ∃ y ∈ K m, normalizedTrace (K n) Ω y = 0 ∧ σ y - y = x := by
  have hfix := IsSuccessiveGenerator.fix_root p hσ
  let tr : K m →ₗ[ℚ_[p]] K n :=
    ((normalizedTrace (K n) Ω).restrictScalars ℚ_[p]).comp (K m).val.toLinearMap
  let X := tr.ker
  have hX (z : K m) : z ∈ X ↔ normalizedTrace (K n) Ω (z : Ω) = 0 := by
    -- `tr` is the restricted ambient normalized trace, so kernel membership is trace zero.
    change z ∈ tr.ker ↔ _
    rw [LinearMap.mem_ker]
    rfl
  let D₀ : K m →ₗ[ℚ_[p]] K m :=
    ((σ.toLinearMap - LinearMap.id).comp (K m).val.toLinearMap).codRestrict (K m).toSubmodule
      (fun z ↦ (K m).sub_mem (apply_mem p Ω m σ z.property) z.property)
  have hD₀ (z : K m) : (D₀ z : Ω) = σ (z : Ω) - z := rfl
  let D : X →ₗ[ℚ_[p]] X :=
    (D₀.comp X.subtype).codRestrict X (fun z ↦ by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, hX, hD₀, map_sub,
        normalizedTrace_apply_eq_of_fix_root p n hfix, sub_self])
  have hD (z : X) : ((D z).val : Ω) = σ (z.val : Ω) - z.val := hD₀ z
  have hlower (z : X) : ‖z‖ ≤ (p : ℝ) ^
      (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖D z‖ := by
    -- The norms on both the kernel and the finite-level field are inherited from `Ω`.
    change ‖(z.val : Ω)‖ ≤ _ * ‖((D z).val : Ω)‖
    rw [hD]
    exact norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ
      ((mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨m, z.val.property⟩)
      ((hX z).mp z.property)
  have hinj : Function.Injective D := injective_of_norm_le_mul_norm D hlower
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj
    (⟨⟨x, hx⟩, (hX ⟨x, hx⟩).mpr h0⟩ : X)
  exact ⟨y.val, y.val.property, (hX y).mp y.property,
    (hD y).symm.trans (congrArg (fun z : X ↦ (z.val : Ω)) hy)⟩

/-- The cyclotomic difference is onto the kernel of the normalized trace on the
(algebraic) infinite cyclotomic tower. -/
theorem exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ)
    {x : Ω} (hx : x ∈ cyclotomicTower p ℚ_[p] Ω)
    (h0 : normalizedTrace (K n) Ω x = 0) :
    ∃ y ∈ cyclotomicTower p ℚ_[p] Ω, normalizedTrace (K n) Ω y = 0 ∧ σ y - y = x := by
  obtain ⟨m, hm⟩ := (mem_cyclotomicTower_iff_exists_mem p Ω).mp hx
  obtain ⟨y, hy, hy0, he⟩ := exists_sub_eq_of_mem_of_normalizedTrace_eq_zero p n m hσ hm h0
  exact ⟨y, (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨m, hy⟩, hy0, he⟩

/-- On the algebraic trace kernel the cyclotomic difference is a continuous linear
equivalence, with the inverse bounded by Tate's uniform estimate. -/
theorem exists_equiv_normalizedTraceKerToLevel_difference (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    ∃ e : normalizedTraceKerToLevel p n ≃L[ℚ_[p]] normalizedTraceKerToLevel p n,
      (∀ x, (e x : Ω) = σ (x : Ω) - x) ∧
      ∀ y, ‖e.symm y‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  let X := normalizedTraceKerToLevel p n
  let F := cyclotomicTower p ℚ_[p] Ω
  have hfix := IsSuccessiveGenerator.fix_root p hσ
  let D : X →ₗ[ℚ_[p]] X :=
    ((σ.toLinearMap - LinearMap.id).comp X.subtype).codRestrict X (fun x ↦ by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
        LinearMap.id_apply, AlgEquiv.toLinearMap_apply, mem_normalizedTraceKerToLevel_iff]
      have hx := (mem_normalizedTraceKerToLevel_iff p n).mp x.property
      refine ⟨F.sub_mem (apply_mem_cyclotomicTower (p := p) σ hx.1) hx.1, ?_⟩
      rw [map_sub, normalizedTrace_apply_eq_of_fix_root p n hfix, sub_self])
  have hD (x : X) : (D x : Ω) = σ (x : Ω) - x := rfl
  let C := (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹)
  have hlower (x : X) : ‖x‖ ≤ C * ‖D x‖ := by
    rw [← Submodule.norm_coe x, ← Submodule.norm_coe (D x), hD]
    have hx := (mem_normalizedTraceKerToLevel_iff p n).mp x.property
    exact norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ hx.1 hx.2
  have hinj : Function.Injective D := injective_of_norm_le_mul_norm D hlower
  have hsur : Function.Surjective D := by
    intro x
    have hx := (mem_normalizedTraceKerToLevel_iff p n).mp x.property
    obtain ⟨y, hy, hy0, he⟩ := exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero
      p n hσ hx.1 hx.2
    exact ⟨⟨y, (mem_normalizedTraceKerToLevel_iff p n).mpr ⟨hy, hy0⟩⟩, Subtype.ext he⟩
  let e := LinearEquiv.ofBijective D ⟨hinj, hsur⟩
  have he (x : X) : e x = D x := LinearEquiv.ofBijective_apply D x
  have hupper (x : X) : ‖e x‖ ≤ 2 * ‖x‖ := by
    rw [he, ← Submodule.norm_coe (D x), ← Submodule.norm_coe x, hD, two_mul]
    exact (norm_sub_le _ _).trans (by rw [AlgEquiv.norm_apply])
  have hinv (y : X) : ‖e.symm y‖ ≤ C * ‖y‖ := by
    have h := hlower (e.symm y)
    rw [← he, e.apply_symm_apply] at h
    exact h
  exact ⟨e.toContinuousLinearEquivOfBounds 2 C hupper hinv, hD, hinv⟩

/-- The cyclotomic difference on the algebraic trace kernel extends to a continuous
linear automorphism of its completion with the same inverse bound. -/
private theorem exists_equiv_completion_normalizedTraceKerToLevel_difference (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    ∃ (e : normalizedTraceKerToLevel p n ≃L[ℚ_[p]] normalizedTraceKerToLevel p n)
      (E : UniformSpace.Completion (normalizedTraceKerToLevel p n) ≃L[ℚ_[p]]
        UniformSpace.Completion (normalizedTraceKerToLevel p n)),
      (∀ x, (e x : Ω) = σ (x : Ω) - x) ∧
      (∀ x : normalizedTraceKerToLevel p n, E x = (e x :
        UniformSpace.Completion (normalizedTraceKerToLevel p n))) ∧
      ∀ y, ‖E.symm y‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  obtain ⟨e, he, hinv⟩ := exists_equiv_normalizedTraceKerToLevel_difference p n hσ
  refine ⟨e, e.completion, he, e.completion_apply_coe, ?_⟩
  intro y
  induction y using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih y =>
    rw [ContinuousLinearEquiv.completion_symm, ContinuousLinearEquiv.completion_apply_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact hinv y

local notation "F" => cyclotomicTower p ℚ_[p] Ω

private noncomputable def normalizedTraceKerToLevelCompletionEquiv (n : ℕ) :
    UniformSpace.Completion (normalizedTraceKerToLevel p n) ≃ₗᵢ[ℚ_[p]]
      (normalizedTraceCompletionToLevel p n).ker :=
  LinearIsometryEquiv.ofSurjective (normalizedTraceKerToLevelToCompletion p n).fromCompletion
    ((normalizedTraceKerToLevelToCompletion p n).fromCompletion_surjective_of_denseRange
      (denseRange_normalizedTraceKerToLevelToCompletion p n))

/-- Tate's bounded inverse on the completed trace-zero summand, extending the
algebraic operator `σ - 1` on its dense trace-zero subspace. -/
private theorem exists_equiv_normalizedTraceCompletionToLevel_ker_difference (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    ∃ (e : normalizedTraceKerToLevel p n ≃L[ℚ_[p]] normalizedTraceKerToLevel p n)
      (E : (normalizedTraceCompletionToLevel p n).ker ≃L[ℚ_[p]]
        (normalizedTraceCompletionToLevel p n).ker),
      (∀ x, (e x : Ω) = σ (x : Ω) - x) ∧
      (∀ x, E (normalizedTraceKerToLevelToCompletion p n x) =
        normalizedTraceKerToLevelToCompletion p n (e x)) ∧
      ∀ y, ‖E.symm y‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  obtain ⟨e, E, he, hE, hbound⟩ :=
    exists_equiv_completion_normalizedTraceKerToLevel_difference p n hσ
  let j := normalizedTraceKerToLevelCompletionEquiv p n
  let J := j.toContinuousLinearEquiv
  have hj (x : normalizedTraceKerToLevel p n) :
      J x = normalizedTraceKerToLevelToCompletion p n x :=
    LinearIsometry.fromCompletion_apply_coe (normalizedTraceKerToLevelToCompletion p n) x
  -- The continuous linear equivalence `J` has the same forward and inverse maps as `j`.
  have hnorm (x) : ‖J x‖ = ‖x‖ := j.norm_map x
  have hnorm' (y) : ‖J.symm y‖ = ‖y‖ := j.symm.norm_map y
  refine ⟨e, (J.symm.trans E).trans J, he, ?_, ?_⟩
  · intro x
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, ← hj x,
      ContinuousLinearEquiv.symm_apply_apply, hE, hj]
  · intro y
    simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm]
    rw [hnorm, ← hnorm' y]
    exact hbound (J.symm y)

/-- On the completed normalized-trace kernel the actual completed cyclotomic
automorphism minus the identity is invertible, with Tate's inverse bound. -/
theorem exists_equiv_normalizedTraceCompletionToLevel_ker_restrictNormal_difference (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    ∃ E : (normalizedTraceCompletionToLevel p n).ker ≃L[ℚ_[p]]
        (normalizedTraceCompletionToLevel p n).ker,
      (∀ x, (E x : UniformSpace.Completion F) = (σ.restrictNormal F).completion x - x) ∧
      ∀ y, ‖E.symm y‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  obtain ⟨e, E, he, hE, hbound⟩ :=
    exists_equiv_normalizedTraceCompletionToLevel_ker_difference p n hσ
  refine ⟨E, ?_, hbound⟩
  intro x
  refine (denseRange_normalizedTraceKerToLevelToCompletion p n).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [hE, coe_normalizedTraceKerToLevelToCompletion, coe_normalizedTraceKerToLevelToCompletion,
    AlgEquiv.completion_coe, ← UniformSpace.Completion.coe_sub]
  congr 1
  apply Subtype.ext
  rw [AddSubgroupClass.coe_sub, AlgEquiv.restrictNormal_apply, he]

end TauCeti.padicCyclotomicField
