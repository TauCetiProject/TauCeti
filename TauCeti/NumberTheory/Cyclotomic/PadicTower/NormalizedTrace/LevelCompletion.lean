/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Basic
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level
public import TauCeti.Analysis.Normed.Field.NormalizedTrace.Galois
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded normalized traces to finite levels of the completed cyclotomic tower

The algebraic normalized trace to cyclotomic level `n` satisfies Tate's uniform bound,
so it extends to the completed tower as `padicCyclotomicField.normalizedTraceCompletionToLevel`.
The normalized trace fixes the finite level, and the algebraic trace-zero subspace embeds
isometrically and densely into its completed kernel. These maps specialize the general
bounded normalized trace between intermediate fields and its kernel embedding. The completed trace
is invariant under cyclotomic automorphisms fixing the compatible root at level `n`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.1.
-/

public section

open UniformSpace Completion Algebra

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime]

local notation "F" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)

local notation "Ω" => PadicAlgCl p
local notation "K" => padicCyclotomicField p Ω

/-- The subspace of `Y` killed by the normalized trace to the given finite level. -/
noncomputable def normalizedTraceToLevelKerWithin (n : ℕ) (Y : Submodule ℚ_[p] Ω) :
    Submodule ℚ_[p] Ω :=
  Y ⊓ ((normalizedTrace (K n) Ω).restrictScalars ℚ_[p]).ker

/-- Membership in the restricted kernel consists of subspace membership and trace zero. -/
@[simp]
theorem mem_normalizedTraceToLevelKerWithin_iff (n : ℕ) (Y : Submodule ℚ_[p] Ω) {x : Ω} :
    x ∈ normalizedTraceToLevelKerWithin p n Y ↔
      x ∈ Y ∧ normalizedTrace (K n) Ω x = 0 := by
  simp [normalizedTraceToLevelKerWithin]

/-- The subspace of the full algebraic cyclotomic tower killed by the normalized trace
to the given finite level. -/
@[expose] noncomputable def normalizedTraceToLevelKer (n : ℕ) : Submodule ℚ_[p] Ω :=
  (K n).normalizedTraceKer F

/-- Membership in the algebraic kernel consists of tower membership and trace zero. -/
@[simp]
theorem mem_normalizedTraceToLevelKer_iff (n : ℕ) {x : Ω} :
    x ∈ normalizedTraceToLevelKer p n ↔
      x ∈ F ∧ normalizedTrace (K n) Ω x = 0 :=
  (K n).mem_normalizedTraceKer F

local instance (n : ℕ) : CompleteSpace (K n) :=
  FiniteDimensional.completeSpace ℚ_[p] (K n)

/-- The bounded normalized trace from the algebraic cyclotomic tower to level `n`. -/
@[expose] noncomputable def normalizedTraceToLevel (n : ℕ) : F →L[ℚ_[p]] K n :=
  (K n).normalizedTraceCLM F
    ⟨_, fun x ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n x.property⟩

/-- The bounded trace agrees with the ambient normalized trace on algebraic elements. -/
@[simp]
theorem normalizedTraceToLevel_apply (n : ℕ) (x : F) :
    normalizedTraceToLevel p n x = normalizedTrace (K n) Ω (x : Ω) :=
  IntermediateField.normalizedTraceCLM_apply _ _ _ _

/-- The algebraic normalized trace to level `n` satisfies Tate's uniform bound. -/
theorem norm_normalizedTraceToLevel_apply_le (n : ℕ) (x : F) :
    ‖normalizedTraceToLevel p n x‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ := by
  rw [normalizedTraceToLevel_apply]
  exact norm_normalizedTrace_le_of_mem_cyclotomicTower p n x.property

/-- The algebraic normalized trace to level `n` fixes that level. -/
@[simp high]
theorem normalizedTraceToLevel_apply_of_mem (n : ℕ) (x : F) (hx : (x : Ω) ∈ K n) :
    normalizedTraceToLevel p n x = ⟨x, hx⟩ := by
  rw [normalizedTraceToLevel_apply]
  exact Subtype.ext (Algebra.normalizedTrace_eq_self_of_mem hx)

/-- The bounded trace kernel is the trace-zero part of the cyclotomic tower. -/
theorem mem_ker_normalizedTraceToLevel_iff (n : ℕ) {x : F} :
    x ∈ (normalizedTraceToLevel p n).ker ↔ normalizedTrace (K n) Ω (x : Ω) = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, normalizedTraceToLevel_apply]

/-- The normalized trace to level `n` on the completed cyclotomic tower. -/
@[expose] noncomputable def normalizedTraceCompletionToLevel (n : ℕ) :
    UniformSpace.Completion F →L[ℚ_[p]] K n :=
  letI : CompleteSpace (K n) := FiniteDimensional.completeSpace ℚ_[p] (K n)
  (K n).normalizedTraceCompletion F
    ⟨_, fun x ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n x.property⟩

/-- On algebraic elements the completed trace to a finite level is the bounded algebraic trace. -/
theorem normalizedTraceCompletionToLevel_coe_eq_normalizedTraceToLevel (n : ℕ) (x : F) :
    normalizedTraceCompletionToLevel p n (x : Completion F) = normalizedTraceToLevel p n x :=
  IntermediateField.normalizedTraceCompletion_coe _ _ _ _

/-- The completed trace agrees with the ambient normalized trace on algebraic elements. -/
@[simp]
theorem normalizedTraceCompletionToLevel_coe (n : ℕ) (x : F) :
    normalizedTraceCompletionToLevel p n (x : UniformSpace.Completion F) =
      normalizedTrace (K n) Ω (x : Ω) :=
  (normalizedTraceCompletionToLevel_coe_eq_normalizedTraceToLevel p n x).trans
    (normalizedTraceToLevel_apply p n x)

/-- Tate's pointwise bound on the trace to level `n` persists on the completion. -/
theorem norm_normalizedTraceCompletionToLevel_apply_le (n : ℕ) (x : Completion F) :
    ‖normalizedTraceCompletionToLevel p n x‖ ≤
      (p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ :=
  (K n).norm_normalizedTraceCompletion_apply_le F
    ⟨_, fun y ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n y.property⟩
    (fun y ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n y.property) x

/-- The completed normalized trace to level `n` fixes that level. -/
@[simp high]
theorem normalizedTraceCompletionToLevel_coe_of_mem (n : ℕ) (x : F) (hx : (x : Ω) ∈ K n) :
    normalizedTraceCompletionToLevel p n (x : Completion F) = ⟨x, hx⟩ := by
  rw [normalizedTraceCompletionToLevel_coe_eq_normalizedTraceToLevel]
  exact normalizedTraceToLevel_apply_of_mem p n x hx

/-- The algebraic trace-zero subspace embeds isometrically in the kernel of the
completed normalized trace to level `n`. -/
@[expose] noncomputable def normalizedTraceToLevelKerToCompletion (n : ℕ) :
    normalizedTraceToLevelKer p n →ₗᵢ[ℚ_[p]] (normalizedTraceCompletionToLevel p n).ker :=
  letI : CompleteSpace (K n) := FiniteDimensional.completeSpace ℚ_[p] (K n)
  (K n).normalizedTraceKerToCompletion F
    ⟨_, fun x ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n x.property⟩

/-- On underlying elements the inclusion of trace kernels is completion coercion. -/
@[simp]
theorem coe_normalizedTraceToLevelKerToCompletion (n : ℕ) (x : normalizedTraceToLevelKer p n) :
    (normalizedTraceToLevelKerToCompletion p n x : UniformSpace.Completion F) =
      (⟨x, ((mem_normalizedTraceToLevelKer_iff p n).mp x.property).1⟩ : F) := by
  exact IntermediateField.coe_normalizedTraceKerToCompletion _ _ _ x

/-- The algebraic trace kernel is dense in the kernel of the completed trace. -/
theorem denseRange_normalizedTraceToLevelKerToCompletion (n : ℕ) :
    DenseRange (normalizedTraceToLevelKerToCompletion p n) :=
  (K n).denseRange_normalizedTraceKerToCompletion F
    ⟨_, fun x ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n x.property⟩
    (fun _ hx ↦ (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨n, hx⟩)

/-- A cyclotomic automorphism fixing the root at level `n` preserves the
completed normalized trace to that level. -/
theorem normalizedTraceCompletionToLevel_completion_eq_of_apply_compatibleCyclotomicRoot_eq_self
    (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n)
    (x : UniformSpace.Completion F) :
    normalizedTraceCompletionToLevel p n ((σ.restrictNormal F).completion x) =
      normalizedTraceCompletionToLevel p n x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [AlgEquiv.completion_coe, normalizedTraceCompletionToLevel_coe,
      normalizedTraceCompletionToLevel_coe]
    rw [AlgEquiv.restrictNormal_apply]
    exact normalizedTrace_apply_eq_of_apply_compatibleCyclotomicRoot_eq_self p n hfix x

end TauCeti.padicCyclotomicField
