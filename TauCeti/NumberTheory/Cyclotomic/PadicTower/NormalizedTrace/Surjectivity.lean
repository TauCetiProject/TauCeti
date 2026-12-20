/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.LevelCompletion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Field.NormalizedTrace.KernelSurjectivity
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
there agrees on the entire completed kernel with the extended operator. The algebraic
and completed inverse constructions specialize the general intermediate-field theorems
in `TauCeti.Analysis.Normed.Field.NormalizedTrace.KernelSurjectivity`.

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

/-- The difference of a successive cyclotomic generator and the identity maps each
finite-level trace kernel onto itself. -/
theorem exists_sub_eq_of_mem_of_normalizedTrace_eq_zero (n m : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ)
    {x : Ω} (hx : x ∈ K m) (h0 : normalizedTrace (K n) Ω x = 0) :
    ∃ y ∈ K m, normalizedTrace (K n) Ω y = 0 ∧ σ y - y = x := by
  refine (K n).exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_injective (K m) σ
    (fun a ↦ apply_eq_self_of_mem p Ω (hσ.apply_compatibleCyclotomicRoot_eq_self p) a.property)
    (fun _ hz ↦ apply_mem p Ω m σ hz) ?_ hx h0
  intro z hz htrace hzero
  have hbound := norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ
    ((mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨m, hz⟩) htrace
  simpa [hzero] using hbound

/-- The cyclotomic difference is onto the kernel of the normalized trace on the
(algebraic) infinite cyclotomic tower. -/
theorem exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ)
    {x : Ω} (hx : x ∈ cyclotomicTower p ℚ_[p] Ω)
    (h0 : normalizedTrace (K n) Ω x = 0) :
    ∃ y ∈ cyclotomicTower p ℚ_[p] Ω, normalizedTrace (K n) Ω y = 0 ∧ σ y - y = x := by
  refine (K n).exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_finiteDimensional_cover F σ
    (fun a ↦ apply_eq_self_of_mem p Ω (hσ.apply_compatibleCyclotomicRoot_eq_self p) a.property)
    K (fun m _ hz ↦ (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨m, hz⟩)
    (fun _ hz ↦ (mem_cyclotomicTower_iff_exists_mem p Ω).mp hz)
    (fun m _ hz ↦ apply_mem p Ω m σ hz) ?_ hx h0
  intro z hz htrace hzero
  have hbound := norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ hz htrace
  simpa [hzero] using hbound

private theorem exists_normalizedTraceToLevelKerSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    ∃ e : normalizedTraceToLevelKer p n ≃L[ℚ_[p]] normalizedTraceToLevelKer p n,
      (∀ x, (e x : Ω) = σ (x : Ω) - x) ∧ ∀ y, ‖e.symm y‖ ≤ subInverseBound p n * ‖y‖ :=
  (K n).exists_continuousLinearEquiv_normalizedTraceKer_sub F σ
    (fun a ↦ apply_eq_self_of_mem p Ω (hσ.apply_compatibleCyclotomicRoot_eq_self p) a.property)
    K (fun m _ hz ↦ (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨m, hz⟩)
    (fun _ hx ↦ (mem_cyclotomicTower_iff_exists_mem p Ω).mp hx)
    (fun m _ hz ↦ apply_mem p Ω m σ hz) (fun x ↦ (AlgEquiv.norm_apply σ x).le)
    (subInverseBound p n) (fun _ hx h0 ↦
      norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ hx h0)

/-- The continuous linear automorphism of the algebraic trace kernel given by `σ - 1`. -/
noncomputable def normalizedTraceToLevelKerSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    normalizedTraceToLevelKer p n ≃L[ℚ_[p]] normalizedTraceToLevelKer p n :=
  (exists_normalizedTraceToLevelKerSub p n hσ).choose

/-- The algebraic kernel equivalence acts by subtracting the identity from `σ`. -/
@[simp]
theorem coe_normalizedTraceToLevelKerSub_apply (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) (x : normalizedTraceToLevelKer p n) :
    (normalizedTraceToLevelKerSub p n hσ x : Ω) = σ (x : Ω) - x :=
  (exists_normalizedTraceToLevelKerSub p n hσ).choose_spec.1 x

/-- Tate's uniform bound for the inverse of the algebraic trace kernel equivalence. -/
theorem norm_normalizedTraceToLevelKerSub_symm_apply_le (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) (y : normalizedTraceToLevelKer p n) :
    ‖(normalizedTraceToLevelKerSub p n hσ).symm y‖ ≤
      (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ :=
  (exists_normalizedTraceToLevelKerSub p n hσ).choose_spec.2 y

local instance (n : ℕ) : CompleteSpace (K n) :=
  FiniteDimensional.completeSpace ℚ_[p] (K n)

private theorem exists_normalizedTraceCompletionToLevelKerSub (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ) :
    ∃ e : (normalizedTraceCompletionToLevel p n).ker ≃L[ℚ_[p]]
        (normalizedTraceCompletionToLevel p n).ker,
      (∀ x, e (normalizedTraceToLevelKerToCompletion p n x) =
        normalizedTraceToLevelKerToCompletion p n (normalizedTraceToLevelKerSub p n hσ x)) ∧
      ∀ y, ‖e.symm y‖ ≤ subInverseBound p n * ‖y‖ :=
  (K n).exists_continuousLinearEquiv_normalizedTraceCompletion_ker F
    ⟨_, fun x ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n x.property⟩
    (fun _ hx ↦ (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨n, hx⟩)
    (normalizedTraceToLevelKerSub p n hσ) (subInverseBound p n)
    (norm_normalizedTraceToLevelKerSub_symm_apply_le p n hσ)

/-- The continuous linear automorphism of the completed trace kernel given by `σ - 1`. -/
noncomputable def normalizedTraceCompletionToLevelKerSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    (normalizedTraceCompletionToLevel p n).ker ≃L[ℚ_[p]]
      (normalizedTraceCompletionToLevel p n).ker :=
  (exists_normalizedTraceCompletionToLevelKerSub p n hσ).choose

private theorem normalizedTraceCompletionToLevelKerSub_apply_toCompletion (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ)
    (x : normalizedTraceToLevelKer p n) :
    normalizedTraceCompletionToLevelKerSub p n hσ (normalizedTraceToLevelKerToCompletion p n x) =
      normalizedTraceToLevelKerToCompletion p n (normalizedTraceToLevelKerSub p n hσ x) :=
  (exists_normalizedTraceCompletionToLevelKerSub p n hσ).choose_spec.1 x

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
      (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) * ‖y‖ :=
  (exists_normalizedTraceCompletionToLevelKerSub p n hσ).choose_spec.2 y

end TauCeti.padicCyclotomicField
