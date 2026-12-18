/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.FieldTheory.Trace
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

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
* `exists_equiv_normalizedTraceKernel_difference`: the bounded algebraic inverse.
* `denseRange_traceKernelToCompletion`: density in the completed trace kernel.
* `exists_equiv_completionTraceToLevel_ker_difference`: the bounded inverse on that kernel.
* `exists_equiv_completionTraceToLevel_ker_restrictNormal_difference`: the actual completed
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

/-- A cyclotomic automorphism fixing the root at level `n` preserves the normalized
trace to that level. -/
theorem normalizedTrace_apply_eq_of_fix_root (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n) (x : Ω) :
    normalizedTrace (K n) Ω (σ x) = normalizedTrace (K n) Ω x := by
  let σ' : Ω →ₐ[K n] Ω :=
    { toRingHom := σ.toRingHom
      commutes' := fun a ↦ apply_eq_self_of_mem p Ω hfix a.property }
  exact normalizedTrace_map (K n) Ω σ' x

/-- The difference of a successive cyclotomic generator and the identity maps each
finite-level trace kernel onto itself. -/
theorem exists_sub_eq_of_mem_of_normalizedTrace_eq_zero (n m : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
        compatibleCyclotomicRoot p Ω (n + k) ∧
      (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
        compatibleCyclotomicRoot p Ω (n + k + 1))
    {x : Ω} (hx : x ∈ K m) (h0 : normalizedTrace (K n) Ω x = 0) :
    ∃ y ∈ K m, normalizedTrace (K n) Ω y = 0 ∧ σ y - y = x := by
  have hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n := by
    simpa using (hσ 0).1
  let tr : K m →ₗ[ℚ_[p]] K n :=
    ((normalizedTrace (K n) Ω).restrictScalars ℚ_[p]).comp (K m).val.toLinearMap
  let X := tr.ker
  let D₀ : K m →ₗ[ℚ_[p]] K m :=
    ((σ.toLinearMap - LinearMap.id).comp (K m).val.toLinearMap).codRestrict (K m).toSubmodule
      (fun z ↦ (K m).sub_mem (apply_mem p Ω m σ z.property) z.property)
  have hD₀ (z : K m) : (D₀ z : Ω) = σ (z : Ω) - z := rfl
  let D : X →ₗ[ℚ_[p]] X :=
    (D₀.comp X.subtype).codRestrict X (fun z ↦ by
      change normalizedTrace (K n) Ω (D₀ z : Ω) = 0
      rw [hD₀, map_sub, normalizedTrace_apply_eq_of_fix_root p n hfix, sub_self])
  have hD (z : X) : ((D z).val : Ω) = σ (z.val : Ω) - z.val := hD₀ z
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hz' : D z = 0 := LinearMap.mem_ker.mp hz
    have hzero : σ (z.val : Ω) - z.val = 0 :=
      (hD z).symm.trans (congrArg (fun w : X ↦ (w.val : Ω)) hz')
    have hbound := norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ
      ((mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨m, z.val.property⟩) z.property
    rw [hzero, _root_.norm_zero, mul_zero] at hbound
    exact Subtype.ext (Subtype.ext (norm_le_zero_iff.mp hbound))
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj
    (⟨⟨x, hx⟩, h0⟩ : X)
  exact ⟨y.val, y.val.property, y.property,
    (hD y).symm.trans (congrArg (fun z : X ↦ (z.val : Ω)) hy)⟩

/-- The cyclotomic difference is onto the kernel of the normalized trace on the
(algebraic) infinite cyclotomic tower. -/
theorem exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
        compatibleCyclotomicRoot p Ω (n + k) ∧
      (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
        compatibleCyclotomicRoot p Ω (n + k + 1))
    {x : Ω} (hx : x ∈ cyclotomicTower p ℚ_[p] Ω)
    (h0 : normalizedTrace (K n) Ω x = 0) :
    ∃ y ∈ cyclotomicTower p ℚ_[p] Ω, normalizedTrace (K n) Ω y = 0 ∧ σ y - y = x := by
  obtain ⟨m, hm⟩ := (mem_cyclotomicTower_iff_exists_mem p Ω).mp hx
  obtain ⟨y, hy, hy0, he⟩ := exists_sub_eq_of_mem_of_normalizedTrace_eq_zero p n m hσ hm h0
  exact ⟨y, (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨m, hy⟩, hy0, he⟩

/-- The subspace of the full algebraic cyclotomic tower killed by the normalized trace
to the given finite level. -/
noncomputable def normalizedTraceKernel (n : ℕ) : Submodule ℚ_[p] Ω :=
  (cyclotomicTower p ℚ_[p] Ω).toSubmodule ⊓
    ((normalizedTrace (K n) Ω).restrictScalars ℚ_[p]).ker

/-- On the algebraic trace kernel the cyclotomic difference is a continuous linear
equivalence, with the inverse bounded by Tate's uniform estimate. -/
theorem exists_equiv_normalizedTraceKernel_difference (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
        compatibleCyclotomicRoot p Ω (n + k) ∧
      (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
        compatibleCyclotomicRoot p Ω (n + k + 1)) :
    ∃ e : normalizedTraceKernel p n ≃L[ℚ_[p]] normalizedTraceKernel p n,
      (∀ x, (e x : Ω) = σ (x : Ω) - x) ∧
      ∀ y, ‖e.symm y‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  let X := normalizedTraceKernel p n
  let F := cyclotomicTower p ℚ_[p] Ω
  have hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n := by
    simpa using (hσ 0).1
  let D : X →ₗ[ℚ_[p]] X :=
    ((σ.toLinearMap - LinearMap.id).comp X.subtype).codRestrict X (fun x ↦ by
      change σ (x : Ω) - x ∈ F ∧ normalizedTrace (K n) Ω (σ (x : Ω) - x) = 0
      refine ⟨F.sub_mem (apply_mem_cyclotomicTower (p := p) σ x.property.1) x.property.1, ?_⟩
      rw [map_sub, normalizedTrace_apply_eq_of_fix_root p n hfix, sub_self])
  have hD (x : X) : (D x : Ω) = σ (x : Ω) - x := rfl
  let C := (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹)
  have hlower (x : X) : ‖x‖ ≤ C * ‖D x‖ := by
    change ‖(x : Ω)‖ ≤ C * ‖(D x : Ω)‖
    rw [hD]
    exact norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ
      x.property.1 x.property.2
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have := hlower x
    rw [LinearMap.mem_ker.mp hx, _root_.norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  have hsur : Function.Surjective D := by
    intro x
    obtain ⟨y, hy, hy0, he⟩ := exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero
      p n hσ x.property.1 x.property.2
    exact ⟨⟨y, hy, hy0⟩, Subtype.ext he⟩
  let e := LinearEquiv.ofBijective D ⟨hinj, hsur⟩
  have hupper (x : X) : ‖e x‖ ≤ 2 * ‖x‖ := by
    change ‖(D x : Ω)‖ ≤ 2 * ‖(x : Ω)‖
    rw [hD, two_mul]
    exact (norm_sub_le _ _).trans (by rw [AlgEquiv.norm_apply])
  have hinv (y : X) : ‖e.symm y‖ ≤ C * ‖y‖ := by
    have h := hlower (e.symm y)
    change ‖e.symm y‖ ≤ C * ‖e (e.symm y)‖ at h
    simpa using h
  exact ⟨e.toContinuousLinearEquivOfBounds 2 C hupper hinv, hD, hinv⟩

/-- The cyclotomic difference on the algebraic trace kernel extends to a continuous
linear automorphism of its completion with the same inverse bound. -/
theorem exists_equiv_completion_normalizedTraceKernel_difference (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
        compatibleCyclotomicRoot p Ω (n + k) ∧
      (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
        compatibleCyclotomicRoot p Ω (n + k + 1)) :
    ∃ (e : normalizedTraceKernel p n ≃L[ℚ_[p]] normalizedTraceKernel p n)
      (E : UniformSpace.Completion (normalizedTraceKernel p n) ≃L[ℚ_[p]]
        UniformSpace.Completion (normalizedTraceKernel p n)),
      (∀ x, (e x : Ω) = σ (x : Ω) - x) ∧
      (∀ x : normalizedTraceKernel p n, E x = (e x :
        UniformSpace.Completion (normalizedTraceKernel p n))) ∧
      ∀ y, ‖E.symm y‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  obtain ⟨e, he, hinv⟩ := exists_equiv_normalizedTraceKernel_difference p n hσ
  refine ⟨e, e.completion, he, e.completion_apply_coe, ?_⟩
  intro y
  induction y using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih y =>
    rw [ContinuousLinearEquiv.completion_symm, ContinuousLinearEquiv.completion_apply_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact hinv y

local notation "F" => cyclotomicTower p ℚ_[p] Ω

local instance (n : ℕ) : CompleteSpace (K n) :=
  FiniteDimensional.completeSpace ℚ_[p] (K n)

/-- The bounded normalized trace from the algebraic cyclotomic tower to level `n`. -/
noncomputable def traceToLevel (n : ℕ) : F →L[ℚ_[p]] K n :=
  (((normalizedTrace (K n) Ω).restrictScalars ℚ_[p]).comp (F).val.toLinearMap).mkContinuous
    ((p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹)
    (fun x ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n x.property)

/-- The normalized trace to level `n` on the completed cyclotomic tower. -/
noncomputable def completionTraceToLevel (n : ℕ) :
    UniformSpace.Completion F →L[ℚ_[p]] K n :=
  (traceToLevel p n).fromCompletion

/-- The completed trace agrees with the ambient normalized trace on algebraic elements. -/
@[simp]
theorem completionTraceToLevel_coe (n : ℕ) (x : F) :
    completionTraceToLevel p n (x : UniformSpace.Completion F) =
      normalizedTrace (K n) Ω (x : Ω) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

private noncomputable def traceKernelEquiv (n : ℕ) :
    normalizedTraceKernel p n ≃ₗᵢ[ℚ_[p]] (traceToLevel p n).ker where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨⟨x, x.property.1⟩, x.property.2⟩
      invFun := fun x ↦ ⟨x.val, x.val.property, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun _ ↦ rfl

/-- The algebraic trace-zero subspace embeds isometrically in the kernel of the
completed normalized trace to level `n`. -/
noncomputable def traceKernelToCompletion (n : ℕ) :
    normalizedTraceKernel p n →ₗᵢ[ℚ_[p]] (completionTraceToLevel p n).ker :=
  (traceToLevel p n).kerToCompletion.comp (traceKernelEquiv p n).toLinearIsometry

/-- On underlying elements the inclusion of trace kernels is completion coercion. -/
theorem coe_traceKernelToCompletion (n : ℕ) (x : normalizedTraceKernel p n) :
    (traceKernelToCompletion p n x : UniformSpace.Completion F) =
      (⟨x, by exact x.property.1⟩ : F) := by
  exact ContinuousLinearMap.coe_kerToCompletion _ _

/-- The algebraic trace kernel is dense in the kernel of the completed trace. -/
theorem denseRange_traceKernelToCompletion (n : ℕ) :
    DenseRange (traceKernelToCompletion p n) := by
  have hd : DenseRange (traceToLevel p n).kerToCompletion := by
    apply ContinuousLinearMap.denseRange_kerToCompletion
    refine ⟨1, fun y _ ↦ ⟨⟨y, ?_⟩, ?_, ?_⟩⟩
    · exact (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨n, y.property⟩
    · change normalizedTrace (K n) Ω (y : Ω) = y
      exact Subtype.ext (Algebra.normalizedTrace_eq_self_of_mem y.property)
    · rw [one_mul]
      exact le_rfl
  exact hd.comp (traceKernelEquiv p n).surjective.denseRange
    (traceToLevel p n).kerToCompletion.continuous

-- The normed-space structure on the completed tower induces these metric bounds
-- on the subtype kernel, with its inherited metric and scalar action.
local instance (n : ℕ) : IsBoundedSMul ℚ_[p] ((completionTraceToLevel p n).ker) := by
  constructor
  · intro a x y
    change dist (a • (x : UniformSpace.Completion F)) (a • (y : UniformSpace.Completion F)) ≤
      dist a 0 * dist (x : UniformSpace.Completion F) (y : UniformSpace.Completion F)
    rw [dist_eq_norm, dist_zero_right, dist_eq_norm,
      ← smul_sub a (x : UniformSpace.Completion F) (y : UniformSpace.Completion F), norm_smul]
  · intro a b x
    change dist (a • (x : UniformSpace.Completion F)) (b • (x : UniformSpace.Completion F)) ≤
      dist a b * dist (x : UniformSpace.Completion F) 0
    rw [dist_eq_norm, dist_eq_norm, dist_zero_right,
      ← sub_smul a b (x : UniformSpace.Completion F), norm_smul]

private noncomputable def traceKernelCompletionEquiv (n : ℕ) :
    UniformSpace.Completion (normalizedTraceKernel p n) ≃ₗᵢ[ℚ_[p]]
      (completionTraceToLevel p n).ker :=
  LinearIsometryEquiv.ofSurjective (traceKernelToCompletion p n).fromCompletion
    ((traceKernelToCompletion p n).fromCompletion_surjective_of_denseRange
      (denseRange_traceKernelToCompletion p n))

/-- Tate's bounded inverse on the completed trace-zero summand, extending the
algebraic operator `σ - 1` on its dense trace-zero subspace. -/
theorem exists_equiv_completionTraceToLevel_ker_difference (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
        compatibleCyclotomicRoot p Ω (n + k) ∧
      (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
        compatibleCyclotomicRoot p Ω (n + k + 1)) :
    ∃ (e : normalizedTraceKernel p n ≃L[ℚ_[p]] normalizedTraceKernel p n)
      (E : (completionTraceToLevel p n).ker ≃L[ℚ_[p]] (completionTraceToLevel p n).ker),
      (∀ x, (e x : Ω) = σ (x : Ω) - x) ∧
      (∀ x, E (traceKernelToCompletion p n x) = traceKernelToCompletion p n (e x)) ∧
      ∀ y, ‖E.symm y‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  obtain ⟨e, E, he, hE, hbound⟩ := exists_equiv_completion_normalizedTraceKernel_difference p n hσ
  let j := traceKernelCompletionEquiv p n
  have hj (x : normalizedTraceKernel p n) :
      j x = traceKernelToCompletion p n x :=
    LinearIsometry.fromCompletion_apply_coe (traceKernelToCompletion p n) x
  let J := j.toContinuousLinearEquiv
  refine ⟨e, (J.symm.trans E).trans J, he, ?_, ?_⟩
  · intro x
    change j (E (j.symm (traceKernelToCompletion p n x))) = _
    rw [← hj x, LinearIsometryEquiv.symm_apply_apply, hE, hj]
  · intro y
    change ‖j (E.symm (j.symm y))‖ ≤ _
    rw [j.norm_map, ← j.symm.norm_map y]
    exact hbound (j.symm y)

/-- A cyclotomic automorphism fixing the root at level `n` preserves the
completed normalized trace to that level. -/
theorem completionTraceToLevel_completion_eq_of_fix_root (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n)
    (x : UniformSpace.Completion F) :
    completionTraceToLevel p n ((σ.restrictNormal F).completion x) =
      completionTraceToLevel p n x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [AlgEquiv.completion_coe, completionTraceToLevel_coe, completionTraceToLevel_coe]
    change normalizedTrace (K n) Ω ((σ.restrictNormal F) x : Ω) =
      normalizedTrace (K n) Ω (x : Ω)
    rw [show ((σ.restrictNormal F) x : Ω) = σ (x : Ω) from
      AlgEquiv.restrictNormal_commutes σ F x]
    exact normalizedTrace_apply_eq_of_fix_root p n hfix x

/-- On the completed normalized-trace kernel the actual completed cyclotomic
automorphism minus the identity is invertible, with Tate's inverse bound. -/
theorem exists_equiv_completionTraceToLevel_ker_restrictNormal_difference (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
        compatibleCyclotomicRoot p Ω (n + k) ∧
      (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
        compatibleCyclotomicRoot p Ω (n + k + 1)) :
    ∃ E : (completionTraceToLevel p n).ker ≃L[ℚ_[p]] (completionTraceToLevel p n).ker,
      (∀ x, (E x : UniformSpace.Completion F) = (σ.restrictNormal F).completion x - x) ∧
      ∀ y, ‖E.symm y‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  obtain ⟨e, E, he, hE, hbound⟩ := exists_equiv_completionTraceToLevel_ker_difference p n hσ
  refine ⟨E, ?_, hbound⟩
  intro x
  refine (denseRange_traceKernelToCompletion p n).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [hE, coe_traceKernelToCompletion, coe_traceKernelToCompletion, AlgEquiv.completion_coe,
    ← UniformSpace.Completion.coe_sub]
  congr 1
  apply Subtype.ext
  change (e y : Ω) = ((σ.restrictNormal F) ⟨y, _⟩ : Ω) - y
  rw [he, show ((σ.restrictNormal F) ⟨y, _⟩ : Ω) = σ (y : Ω) from
    AlgEquiv.restrictNormal_commutes σ F ⟨y, _⟩]

end TauCeti.padicCyclotomicField
