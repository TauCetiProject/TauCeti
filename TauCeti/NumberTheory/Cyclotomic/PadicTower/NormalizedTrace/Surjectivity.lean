/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level.Completion
import TauCeti.Analysis.Normed.Field.NormalizedTrace.KernelSurjectivity
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

/-!
# The cyclotomic difference on normalized-trace kernels

The difference `σ - 1` is surjective on the trace-zero subspace of a finite cyclotomic
level `m`, for an automorphism satisfying the successive-generator condition at the
steps from the trace level `n` up to `m`. With the condition on every step, the difference
is a continuous linear automorphism of the algebraic trace kernel of the full tower,
with Tate's explicit inverse bound.

The completed level traces and dense algebraic kernel embeddings are defined in
`NormalizedTrace.Level.Completion`. The inverse extends to the completed trace-zero
summand with the same bound, and its inverse is the actual completed automorphism
minus the identity. This is the bounded inverse step in Tate's cyclotomic cohomology
calculation on the trace-zero summand of `K̂_∞`.

## Main results

* `exists_sub_eq_of_mem_of_normalizedTrace_eq_zero`: finite-level surjectivity.
* `normalizedTraceToLevelKerSub`: the algebraic automorphism with its bounded inverse.
* `exists_sub_eq_of_mem_cyclotomicTower_of_normalizedTrace_eq_zero`: algebraic surjectivity.
* `normalizedTraceCompletionToLevelKerSub`: the completed Galois difference as a continuous
  linear automorphism with its bounded inverse. Both equivalences have application and
  inverse-bound lemmas; `norm_le_mul_norm_normalizedTraceCompletionToLevelKerSub_apply` restates
  the completed bound as an a priori estimate.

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

/-- An element of the next level fixed by a generator of that step is in the preceding level. -/
private theorem mem_of_mem_succ_of_fixed (m : ℕ) {τ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hfix : τ (compatibleCyclotomicRoot p Ω m) = compatibleCyclotomicRoot p Ω m)
    (hmove : τ (compatibleCyclotomicRoot p Ω (m + 1)) ≠
      compatibleCyclotomicRoot p Ω (m + 1)) {z : Ω} (hz : z ∈ K (m + 1))
    (hτz : τ z = z) : z ∈ K m := by
  let w : Ω := normalizedTrace (K m) Ω z
  have hw : w ∈ K m := (normalizedTrace (K m) Ω z).property
  have hRw : normalizedTrace (K m) Ω w = normalizedTrace (K m) Ω z :=
    Subtype.ext (Algebra.normalizedTrace_eq_self_of_mem hw)
  have htrace : normalizedTrace (K m) Ω (z - w) = 0 := by
    rw [map_sub, hRw, sub_self]
  have hτw : τ w = w := apply_eq_self_of_mem p Ω hfix hw
  have hbound := norm_le_mul_norm_apply_sub_of_mem_succ p m hfix hmove
    (sub_mem hz (le_succ p Ω m hw)) htrace
  rw [map_sub, hτz, hτw, sub_self, _root_.norm_zero, mul_zero] at hbound
  have heq : z = w := sub_eq_zero.mp (norm_le_zero_iff.mp hbound)
  rwa [heq]

/-- The difference of a successive cyclotomic generator and the identity maps the
finite-level trace kernel onto itself, requiring only the steps up to that level. -/
theorem exists_sub_eq_of_mem_of_normalizedTrace_eq_zero (n m : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : ∀ k < m - n, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
        compatibleCyclotomicRoot p Ω (n + k) ∧
      (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
        compatibleCyclotomicRoot p Ω (n + k + 1))
    {x : Ω} (hx : x ∈ K m) (h0 : normalizedTrace (K n) Ω x = 0) :
    ∃ y ∈ K m, normalizedTrace (K n) Ω y = 0 ∧ σ y - y = x := by
  by_cases hmn : m ≤ n
  · have hx0 : x = 0 := by
      rw [← Algebra.normalizedTrace_eq_self_of_mem (monotone p Ω hmn hx), h0,
        ZeroMemClass.coe_zero]
    subst x
    exact ⟨0, zero_mem _, by simp, by simp⟩
  have hfix : σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n := by
    simpa using (hσ 0 (by omega)).1
  refine (K n).exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_injective (K m) σ
    (fun a ↦ apply_eq_self_of_mem p Ω hfix a.property)
    (fun _ hz ↦ apply_mem p Ω m σ hz) ?_ hx h0
  intro z hz htrace hzero
  have hσz : σ z = z := sub_eq_zero.mp hzero
  have hpz (k : ℕ) : (σ ^ p ^ k) z = z := by
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed hσz _
  have descend : ∀ k ≤ m - n, z ∈ K (n + k) → z ∈ K n := by
    intro k
    induction k with
    | zero =>
      intro _ hz'
      simpa only [Nat.add_zero] using hz'
    | succ k ih =>
      intro hk hz'
      have hgen := hσ k (by omega)
      have hz'' : z ∈ K (n + k + 1) := by simpa only [Nat.add_succ] using hz'
      exact ih (by omega) (mem_of_mem_succ_of_fixed p (n + k) hgen.1 hgen.2 hz'' (hpz k))
  have heq : n + (m - n) = m := by omega
  have hzn : z ∈ K n := descend (m - n) le_rfl (by simpa only [heq] using hz)
  rw [← Algebra.normalizedTrace_eq_self_of_mem hzn, htrace, ZeroMemClass.coe_zero]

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
    K (fun m _ hz ↦ le_cyclotomicTower p Ω m hz)
    (fun _ hz ↦ (mem_cyclotomicTower_iff_exists_mem p Ω).mp hz)
    (fun m _ hz ↦ apply_mem p Ω m σ hz) ?_ hx h0
  intro z hz htrace hzero
  have hbound := norm_le_mul_norm_apply_sub_of_normalizedTrace_eq_zero p n hσ hz htrace
  simpa [hzero] using hbound

private theorem exists_normalizedTraceToLevelKerSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    ∃ e : normalizedTraceToLevelKer p n ≃L[ℚ_[p]] normalizedTraceToLevelKer p n,
      (∀ x, (e x : Ω) = σ (x : Ω) - x) ∧
      ∀ y, ‖e.symm y‖ ≤ subInverseBound p n * ‖y‖ :=
  (K n).exists_continuousLinearEquiv_normalizedTraceKer_sub F σ
    (fun a ↦ apply_eq_self_of_mem p Ω (hσ.apply_compatibleCyclotomicRoot_eq_self p) a.property)
    K (fun m _ hz ↦ le_cyclotomicTower p Ω m hz)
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
    (le_cyclotomicTower p Ω n)
    (normalizedTraceToLevelKerSub p n hσ) (subInverseBound p n)
    (norm_normalizedTraceToLevelKerSub_symm_apply_le p n hσ)

/-- The continuous linear automorphism of the completed trace kernel given by `σ - 1`. -/
noncomputable def normalizedTraceCompletionToLevelKerSub (n : ℕ) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : IsSuccessiveGenerator p n σ) :
    (normalizedTraceCompletionToLevel p n).ker ≃L[ℚ_[p]]
      (normalizedTraceCompletionToLevel p n).ker :=
  (exists_normalizedTraceCompletionToLevelKerSub p n hσ).choose

/-- On embedded algebraic kernel elements the completed equivalence extends the algebraic one. -/
@[simp]
theorem normalizedTraceCompletionToLevelKerSub_apply_toCompletion (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ)
    (x : normalizedTraceToLevelKer p n) :
    normalizedTraceCompletionToLevelKerSub p n hσ (normalizedTraceToLevelKerToCompletion p n x) =
      normalizedTraceToLevelKerToCompletion p n (normalizedTraceToLevelKerSub p n hσ x) :=
  (exists_normalizedTraceCompletionToLevelKerSub p n hσ).choose_spec.1 x

/-- The inverse completed kernel equivalence extends the inverse algebraic equivalence. -/
@[simp]
theorem normalizedTraceCompletionToLevelKerSub_symm_apply_toCompletion (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ)
    (x : normalizedTraceToLevelKer p n) :
    (normalizedTraceCompletionToLevelKerSub p n hσ).symm
        (normalizedTraceToLevelKerToCompletion p n x) =
      normalizedTraceToLevelKerToCompletion p n
        ((normalizedTraceToLevelKerSub p n hσ).symm x) := by
  apply (normalizedTraceCompletionToLevelKerSub p n hσ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    normalizedTraceCompletionToLevelKerSub_apply_toCompletion,
    ContinuousLinearEquiv.apply_symm_apply]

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

/-- Tate's a priori estimate for the completed Galois difference on the trace kernel:
`‖x‖ ≤ p ^ (1 + δ) ‖σ̂ x - x‖`. -/
theorem norm_le_mul_norm_normalizedTraceCompletionToLevelKerSub_apply (n : ℕ)
    {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ)
    (x : (normalizedTraceCompletionToLevel p n).ker) :
    ‖x‖ ≤ (p : ℝ) ^ (1 + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹) *
      ‖normalizedTraceCompletionToLevelKerSub p n hσ x‖ := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    norm_normalizedTraceCompletionToLevelKerSub_symm_apply_le p n hσ
      (normalizedTraceCompletionToLevelKerSub p n hσ x)

end TauCeti.padicCyclotomicField
