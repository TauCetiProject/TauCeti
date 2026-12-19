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
* `normalizedTraceToLevelKerSub`: the algebraic automorphism with its bounded inverse.
* `exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero`: algebraic surjectivity.
* `normalizedTraceCompletionToLevelKerSub`: the completed Galois difference as a continuous
  linear automorphism with its bounded inverse. Both equivalences have application and
  inverse-bound lemmas.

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
local notation "F" => cyclotomicTower p ℚ_[p] Ω

private noncomputable abbrev subInverseBound (n : ℕ) : ℝ :=
  (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹)

/-- The bounded difference `σ - 1` restricted to the trace-zero part of a stable subspace. -/
private noncomputable def traceKernelSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) {X Y : Submodule ℚ_[p] Ω}
    (hX : ∀ {x : Ω}, x ∈ X ↔ x ∈ Y ∧ normalizedTrace (K n) Ω x = 0)
    (hstable : ∀ x ∈ Y, σ x ∈ Y) : X →L[ℚ_[p]] X := by
  let D : X →ₗ[ℚ_[p]] X :=
    ((σ.toLinearMap - LinearMap.id).comp X.subtype).codRestrict X (fun x ↦ by
      have hx := hX.mp x.property
      have hy : σ (x : Ω) - x ∈ Y := Y.sub_mem (hstable x hx.1) hx.1
      have hzero := normalizedTrace_apply_sub_eq_zero_of_apply_compatibleCyclotomicRoot_eq_self
        p n (hσ.apply_compatibleCyclotomicRoot_eq_self p) x
      simpa [hX] using And.intro hy hzero)
  refine D.mkContinuous 2 fun x ↦ ?_
  have hD : ((D x : X) : Ω) = σ (x : Ω) - x := by
    simp only [D, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply]
  rw [← Submodule.norm_coe (D x), ← Submodule.norm_coe x, hD, two_mul]
  exact (norm_sub_le _ _).trans (by rw [AlgEquiv.norm_apply])

private theorem traceKernelSub_apply (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) {X Y : Submodule ℚ_[p] Ω}
    (hX : ∀ {x : Ω}, x ∈ X ↔ x ∈ Y ∧ normalizedTrace (K n) Ω x = 0)
    (hstable : ∀ x ∈ Y, σ x ∈ Y) (x : X) :
    (traceKernelSub p n hσ hX hstable x : Ω) = σ (x : Ω) - x := by
  simp only [traceKernelSub, LinearMap.mkContinuous_apply, LinearMap.codRestrict_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply, LinearMap.id_apply,
    AlgEquiv.toLinearMap_apply]

private theorem norm_le_mul_norm_traceKernelSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) {X Y : Submodule ℚ_[p] Ω}
    (hX : ∀ {x : Ω}, x ∈ X ↔ x ∈ Y ∧ normalizedTrace (K n) Ω x = 0)
    (hstable : ∀ x ∈ Y, σ x ∈ Y) (hY : Y ≤ (F).toSubmodule) (x : X) :
    ‖x‖ ≤ subInverseBound p n * ‖traceKernelSub p n hσ hX hstable x‖ := by
  rw [← Submodule.norm_coe x, ← Submodule.norm_coe (traceKernelSub p n hσ hX hstable x),
    traceKernelSub_apply]
  have hx := hX.mp x.property
  exact norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ (hY hx.1) hx.2

/-- The difference of a successive cyclotomic generator and the identity maps each
finite-level trace kernel onto itself. -/
theorem exists_sub_eq_of_mem_of_normalizedTrace_eq_zero (n m : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ)
    {x : Ω} (hx : x ∈ K m) (h0 : normalizedTrace (K n) Ω x = 0) :
    ∃ y ∈ K m, normalizedTrace (K n) Ω y = 0 ∧ σ y - y = x := by
  let Y := (K m).toSubmodule
  let X := normalizedTraceToLevelKerWithin p n Y
  have hY : Y ≤ (F).toSubmodule := fun _ h ↦
    (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨m, h⟩
  have hstable : ∀ z ∈ Y, σ z ∈ Y := fun z hz ↦ apply_mem p Ω m σ hz
  have hX {z : Ω} : z ∈ X ↔ z ∈ Y ∧ normalizedTrace (K n) Ω z = 0 :=
    mem_normalizedTraceToLevelKerWithin_iff p n Y
  let D := traceKernelSub p n hσ hX hstable
  have hinj : Function.Injective D :=
    ContinuousLinearMap.injective_of_forall_norm_le
      (norm_le_mul_norm_traceKernelSub p n hσ hX hstable hY)
  let : FiniteDimensional ℚ_[p] Y := inferInstanceAs (FiniteDimensional ℚ_[p] (K m))
  let : FiniteDimensional ℚ_[p] X :=
    Submodule.finiteDimensional_of_le (S₂ := Y) (fun _ hz ↦ (hX.mp hz).1)
  have hsur : Function.Surjective (D : X →ₗ[ℚ_[p]] X) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsur (⟨x, (mem_normalizedTraceToLevelKerWithin_iff p n Y).mpr ⟨hx, h0⟩⟩ : X)
  have hymem := (mem_normalizedTraceToLevelKerWithin_iff p n Y).mp y.property
  exact ⟨y, hymem.1, hymem.2, (traceKernelSub_apply p n hσ hX hstable y).symm.trans
    (congrArg (fun z : X ↦ (z : Ω)) hy)⟩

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

/-- The bounded difference on the algebraic trace kernel. -/
private noncomputable def normalizedTraceToLevelKerSubMap (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    normalizedTraceToLevelKer p n →L[ℚ_[p]] normalizedTraceToLevelKer p n :=
  traceKernelSub p n hσ (Y := (F).toSubmodule) (mem_normalizedTraceToLevelKer_iff p n)
    (fun _ hx ↦ apply_mem_cyclotomicTower (p := p) σ hx)

private theorem norm_le_mul_norm_normalizedTraceToLevelKerSubMap (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ) (x : normalizedTraceToLevelKer p n) :
    ‖x‖ ≤ subInverseBound p n * ‖normalizedTraceToLevelKerSubMap p n hσ x‖ :=
  norm_le_mul_norm_traceKernelSub p n hσ (Y := (F).toSubmodule)
    (mem_normalizedTraceToLevelKer_iff p n) (fun _ hx ↦ apply_mem_cyclotomicTower (p := p) σ hx)
    le_rfl x

private theorem normalizedTraceToLevelKerSubMap_surjective (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ) :
    Function.Surjective (normalizedTraceToLevelKerSubMap p n hσ) := by
  intro x
  have hx := (mem_normalizedTraceToLevelKer_iff p n).mp x.property
  obtain ⟨y, hy, hy0, he⟩ := exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero
    p n hσ hx.1 hx.2
  refine ⟨⟨y, (mem_normalizedTraceToLevelKer_iff p n).mpr ⟨hy, hy0⟩⟩, Subtype.ext ?_⟩
  rw [normalizedTraceToLevelKerSubMap, traceKernelSub_apply]
  exact he

private theorem normalizedTraceToLevelKerSubMap_isInvertible (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ) :
    (normalizedTraceToLevelKerSubMap p n hσ).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le
    (normalizedTraceToLevelKerSubMap_surjective p n hσ)
    (norm_le_mul_norm_normalizedTraceToLevelKerSubMap p n hσ)

/-- The continuous linear automorphism of the algebraic trace kernel given by `σ - 1`. -/
noncomputable def normalizedTraceToLevelKerSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    normalizedTraceToLevelKer p n ≃L[ℚ_[p]] normalizedTraceToLevelKer p n :=
  let D := normalizedTraceToLevelKerSubMap p n hσ
  let h := normalizedTraceToLevelKerSubMap_isInvertible p n hσ
  ContinuousLinearEquiv.ofContinuousLinearMap D D.inverse h.self_comp_inverse h.inverse_comp_self

/-- The algebraic kernel equivalence acts by subtracting the identity from `σ`. -/
@[simp]
theorem coe_normalizedTraceToLevelKerSub_apply (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) (x : normalizedTraceToLevelKer p n) :
    (normalizedTraceToLevelKerSub p n hσ x : Ω) = σ (x : Ω) - x := by
  rw [normalizedTraceToLevelKerSub, ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  exact traceKernelSub_apply p n hσ (Y := (F).toSubmodule) (mem_normalizedTraceToLevelKer_iff p n)
    _ x

/-- Tate's uniform bound for the inverse of the algebraic trace kernel equivalence. -/
theorem norm_normalizedTraceToLevelKerSub_symm_apply_le (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) (y : normalizedTraceToLevelKer p n) :
    ‖(normalizedTraceToLevelKerSub p n hσ).symm y‖ ≤
      (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  rw [normalizedTraceToLevelKerSub, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  exact ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le
    (normalizedTraceToLevelKerSubMap_surjective p n hσ)
    (norm_le_mul_norm_normalizedTraceToLevelKerSubMap p n hσ) y

/-- The inverse bound on the algebraic trace kernel persists on its completion. -/
private theorem norm_normalizedTraceToLevelKerSub_completion_symm_apply_le (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ)
    (y : UniformSpace.Completion (normalizedTraceToLevelKer p n)) :
    ‖(normalizedTraceToLevelKerSub p n hσ).completion.symm y‖ ≤ subInverseBound p n * ‖y‖ := by
  induction y using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih y =>
    rw [ContinuousLinearEquiv.completion_symm, ContinuousLinearEquiv.completion_apply_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact norm_normalizedTraceToLevelKerSub_symm_apply_le p n hσ y

private noncomputable def normalizedTraceToLevelKerCompletionEquiv (n : ℕ) :
    UniformSpace.Completion (normalizedTraceToLevelKer p n) ≃ₗᵢ[ℚ_[p]]
      (normalizedTraceCompletionToLevel p n).ker :=
  LinearIsometryEquiv.ofSurjective (normalizedTraceToLevelKerToCompletion p n).fromCompletion
    ((normalizedTraceToLevelKerToCompletion p n).fromCompletion_surjective_of_denseRange
      (denseRange_normalizedTraceToLevelKerToCompletion p n))

/-- The continuous linear automorphism of the completed trace kernel given by `σ - 1`. -/
noncomputable def normalizedTraceCompletionToLevelKerSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    (normalizedTraceCompletionToLevel p n).ker ≃L[ℚ_[p]]
      (normalizedTraceCompletionToLevel p n).ker :=
  let J := (normalizedTraceToLevelKerCompletionEquiv p n).toContinuousLinearEquiv
  (J.symm.trans (normalizedTraceToLevelKerSub p n hσ).completion).trans J

private theorem normalizedTraceCompletionToLevelKerSub_apply_toCompletion (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ)
    (x : normalizedTraceToLevelKer p n) :
    normalizedTraceCompletionToLevelKerSub p n hσ (normalizedTraceToLevelKerToCompletion p n x) =
      normalizedTraceToLevelKerToCompletion p n (normalizedTraceToLevelKerSub p n hσ x) := by
  have hj (y : normalizedTraceToLevelKer p n) :
      (normalizedTraceToLevelKerCompletionEquiv p n).toContinuousLinearEquiv y =
        normalizedTraceToLevelKerToCompletion p n y := by
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    unfold normalizedTraceToLevelKerCompletionEquiv
    -- The normed and seminormed structures of the completed kernel are definitionally equal.
    -- Apply the surjective isometry's coercion equation directly across these instances.
    exact (congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) _).trans
      (LinearIsometry.fromCompletion_apply_coe _ _)
  rw [← hj x, normalizedTraceCompletionToLevelKerSub, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.completion_apply_coe, hj]

/-- On the completed normalized-trace kernel the automorphism is the actual completed
cyclotomic automorphism minus the identity. -/
@[simp]
theorem coe_normalizedTraceCompletionToLevelKerSub_apply (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ)
    (x : (normalizedTraceCompletionToLevel p n).ker) :
    (normalizedTraceCompletionToLevelKerSub p n hσ x : UniformSpace.Completion F) =
      (σ.restrictNormal F).completion x - x := by
  refine (denseRange_normalizedTraceToLevelKerToCompletion p n).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  simp only [normalizedTraceCompletionToLevelKerSub_apply_toCompletion,
    coe_normalizedTraceToLevelKerToCompletion, AlgEquiv.completion_coe,
    ← UniformSpace.Completion.coe_sub]
  congr 1
  exact Subtype.ext (by simp [AlgEquiv.restrictNormal_apply])

/-- Tate's uniform bound for the inverse of the completed trace kernel equivalence. -/
theorem norm_normalizedTraceCompletionToLevelKerSub_symm_apply_le (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ)
    (y : (normalizedTraceCompletionToLevel p n).ker) :
    ‖(normalizedTraceCompletionToLevelKerSub p n hσ).symm y‖ ≤
      (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ := by
  have h := norm_normalizedTraceToLevelKerSub_completion_symm_apply_le p n hσ
    ((normalizedTraceToLevelKerCompletionEquiv p n).symm y)
  rw [LinearIsometryEquiv.norm_map] at h
  have hsymm : (normalizedTraceToLevelKerCompletionEquiv p n).toContinuousLinearEquiv.symm y =
      (normalizedTraceToLevelKerCompletionEquiv p n).symm y :=
    congrFun (LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv _) y
  rw [← hsymm] at h
  simpa only [normalizedTraceCompletionToLevelKerSub, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_symm, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map, subInverseBound] using h

end TauCeti.padicCyclotomicField
