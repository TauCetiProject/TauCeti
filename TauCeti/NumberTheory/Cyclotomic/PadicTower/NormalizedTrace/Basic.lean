/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Field.NormalizedTrace.Basic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.FieldTheory.Trace

/-!
# The normalized trace on the completed cyclotomic tower

The normalized trace on `ℚ_p(μ_{p^∞})` extends uniquely to a continuous `ℚ_p`-linear
retraction from its uniform completion to `ℚ_p`. Its norm is at most `p`, including at
`p = 2`. Its invariance under completed cyclotomic Galois automorphisms is developed in
`TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Galois`.
The retraction splits the completed tower as `ℚ_p × ker R₀`.

The trace-zero projection is the second coordinate of
`cyclotomicCompletionNormalizedTraceEquiv`, with formula
`cyclotomicCompletionNormalizedTraceEquiv_snd`. The algebraic trace-zero elements are dense in
the completed trace kernel (`denseRange_cyclotomicNormalizedTraceKerToCompletion`), with inclusion
bundled as `cyclotomicNormalizedTraceKerToCompletion`. This permits extending bounded operators
from the algebraic trace-zero tower to the completed kernel, with values in a complete
separated codomain.

For every finite cyclotomic level, `padicCyclotomicField.normalizedTraceToLevel` and
`padicCyclotomicField.normalizedTraceCompletionToLevel` are the corresponding bounded
normalized traces. The algebraic kernel `padicCyclotomicField.normalizedTraceToLevelKer`
embeds densely in the completed kernel.

The carrier is Mathlib's uniform completion of the full cyclotomic tower, retaining its
finite torsion Galois action. Its identification with the closure in `ℂ_p` is an instance of
`IntermediateField.completionEmbedding`, in `TauCeti.Analysis.Normed.Field.Completion`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.1,
  the discussion following Lemma 14.1.4 for completion and splitting, and the proof of
  Proposition 14.1.7 for kernel density.

The algebraic trace bound is `PadicAlgCl.norm_normalizedTrace_le`.
-/

public section

open UniformSpace Completion Algebra

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "F" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)
local notation "Fhat" => Completion F

/-- Tate's normalized trace `R₀ : completion of ℚ_p(μ_{p^∞}) → ℚ_p`. -/
noncomputable def cyclotomicCompletionNormalizedTrace : Fhat →L[ℚ_[p]] ℚ_[p] :=
  normalizedTraceCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p)

/-- On the algebraic tower, the completed trace is the field-theoretic normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTrace_coe (x : F) :
    cyclotomicCompletionNormalizedTrace p (x : Fhat) = normalizedTrace ℚ_[p] F x := by
  simp [cyclotomicCompletionNormalizedTrace]

/-- A continuous map agreeing with the algebraic trace is Tate's completed trace. -/
theorem eq_cyclotomicCompletionNormalizedTrace_of_continuous {f : Fhat → ℚ_[p]}
    (hf : Continuous f) (hf_coe : ∀ x : F, f x = normalizedTrace ℚ_[p] F x) :
    f = ⇑(cyclotomicCompletionNormalizedTrace p) :=
  eq_normalizedTraceCompletion_of_continuous ℚ_[p] F p
    (norm_normalizedTrace_cyclotomicTower_le p) hf hf_coe

/-- The operator norm of `R₀` is at most `p`. -/
theorem norm_cyclotomicCompletionNormalizedTrace_le :
    ‖cyclotomicCompletionNormalizedTrace p‖ ≤ p :=
  norm_normalizedTraceCompletion_le ℚ_[p] F p
    (norm_normalizedTrace_cyclotomicTower_le p)

/-- The completed trace fixes the scalar field. -/
@[simp]
theorem cyclotomicCompletionNormalizedTrace_algebraMap (a : ℚ_[p]) :
    cyclotomicCompletionNormalizedTrace p (algebraMap ℚ_[p] Fhat a) = a :=
  normalizedTraceCompletion_algebraMap ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) a

/-- The continuous splitting of the completed tower into constants and trace-zero elements. -/
noncomputable def cyclotomicCompletionNormalizedTraceEquiv :
    Fhat ≃L[ℚ_[p]] ℚ_[p] × (cyclotomicCompletionNormalizedTrace p).ker :=
  normalizedTraceCompletionEquiv ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p)

/-- The scalar coordinate of the splitting is the completed normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_fst (x : Fhat) :
    (cyclotomicCompletionNormalizedTraceEquiv p x).1 = cyclotomicCompletionNormalizedTrace p x :=
  normalizedTraceCompletionEquiv_fst ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) x

/-- The kernel coordinate subtracts the scalar inclusion of the completed normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_snd (x : Fhat) :
    ((cyclotomicCompletionNormalizedTraceEquiv p x).2 : Fhat) =
      x - algebraMap ℚ_[p] Fhat (cyclotomicCompletionNormalizedTrace p x) :=
  normalizedTraceCompletionEquiv_snd ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) x

/-- The inverse splitting adds the scalar and trace-zero components. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_symm_apply
    (x : ℚ_[p] × (cyclotomicCompletionNormalizedTrace p).ker) :
    (cyclotomicCompletionNormalizedTraceEquiv p).symm x = algebraMap ℚ_[p] Fhat x.1 + x.2 :=
  normalizedTraceCompletionEquiv_symm_apply ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) x

/-- The isometric inclusion of the algebraic trace-zero tower in the completed kernel. -/
noncomputable def cyclotomicNormalizedTraceKerToCompletion :
    (normalizedTrace ℚ_[p] F).ker →ₗᵢ[ℚ_[p]] (cyclotomicCompletionNormalizedTrace p).ker :=
  normalizedTraceKerToCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p)

/-- On underlying vectors the trace-kernel inclusion is the completion coercion. -/
@[simp]
theorem coe_cyclotomicNormalizedTraceKerToCompletion (x : (normalizedTrace ℚ_[p] F).ker) :
    (cyclotomicNormalizedTraceKerToCompletion p x : Fhat) = (x : F) :=
  coe_normalizedTraceKerToCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) x

/-- Algebraic trace-zero elements are dense in the completed trace-zero summand. -/
theorem denseRange_cyclotomicNormalizedTraceKerToCompletion :
    DenseRange (cyclotomicNormalizedTraceKerToCompletion p) :=
  denseRange_normalizedTraceKerToCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p)

namespace padicCyclotomicField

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
noncomputable def normalizedTraceToLevelKer (n : ℕ) : Submodule ℚ_[p] Ω :=
  normalizedTraceToLevelKerWithin p n (F).toSubmodule

/-- Membership in the algebraic kernel consists of tower membership and trace zero. -/
@[simp]
theorem mem_normalizedTraceToLevelKer_iff (n : ℕ) {x : Ω} :
    x ∈ normalizedTraceToLevelKer p n ↔
      x ∈ F ∧ normalizedTrace (K n) Ω x = 0 :=
  mem_normalizedTraceToLevelKerWithin_iff p n (F).toSubmodule

local instance (n : ℕ) : CompleteSpace (K n) :=
  FiniteDimensional.completeSpace ℚ_[p] (K n)

/-- The bounded normalized trace from the algebraic cyclotomic tower to level `n`. -/
noncomputable def normalizedTraceToLevel (n : ℕ) : F →L[ℚ_[p]] K n :=
  (((normalizedTrace (K n) Ω).restrictScalars ℚ_[p]).comp (F).val.toLinearMap).mkContinuous
    ((p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹)
    (fun x ↦ norm_normalizedTrace_le_of_mem_cyclotomicTower p n x.property)

/-- The bounded trace agrees with the ambient normalized trace on algebraic elements. -/
@[simp]
theorem normalizedTraceToLevel_apply (n : ℕ) (x : F) :
    normalizedTraceToLevel p n x = normalizedTrace (K n) Ω (x : Ω) := by
  simp [normalizedTraceToLevel]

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
noncomputable def normalizedTraceCompletionToLevel (n : ℕ) :
    UniformSpace.Completion F →L[ℚ_[p]] K n :=
  (normalizedTraceToLevel p n).fromCompletion

/-- The completed trace agrees with the ambient normalized trace on algebraic elements. -/
@[simp]
theorem normalizedTraceCompletionToLevel_coe (n : ℕ) (x : F) :
    normalizedTraceCompletionToLevel p n (x : UniformSpace.Completion F) =
      normalizedTrace (K n) Ω (x : Ω) :=
  (ContinuousLinearMap.fromCompletion_apply_coe _ _).trans (normalizedTraceToLevel_apply p n x)

/-- Tate's pointwise bound on the trace to level `n` persists on the completion. -/
theorem norm_normalizedTraceCompletionToLevel_apply_le (n : ℕ) (x : Completion F) :
    ‖normalizedTraceCompletionToLevel p n x‖ ≤
      (p : ℝ) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    simpa only [normalizedTraceCompletionToLevel_coe, Completion.norm_coe,
      ← normalizedTraceToLevel_apply] using norm_normalizedTraceToLevel_apply_le p n x

/-- The completed normalized trace to level `n` fixes that level. -/
@[simp high]
theorem normalizedTraceCompletionToLevel_coe_of_mem (n : ℕ) (x : F) (hx : (x : Ω) ∈ K n) :
    normalizedTraceCompletionToLevel p n (x : Completion F) = ⟨x, hx⟩ := by
  rw [normalizedTraceCompletionToLevel_coe, ← normalizedTraceToLevel_apply]
  exact normalizedTraceToLevel_apply_of_mem p n x hx

private noncomputable def normalizedTraceToLevelKerEquiv (n : ℕ) :
    normalizedTraceToLevelKer p n ≃ₗᵢ[ℚ_[p]] (normalizedTraceToLevel p n).ker where
  toLinearEquiv :=
    { toFun := fun x ↦
        let hx := (mem_normalizedTraceToLevelKer_iff p n).mp x.property
        ⟨⟨x, hx.1⟩, (mem_ker_normalizedTraceToLevel_iff p n).mpr hx.2⟩
      invFun := fun x ↦ ⟨x.val, (mem_normalizedTraceToLevelKer_iff p n).mpr
        ⟨x.val.property, (mem_ker_normalizedTraceToLevel_iff p n).mp x.property⟩⟩
      -- Both maps only change subtype membership proofs. Addition, scalar multiplication,
      -- and the norm are all inherited from `Ω`, also through the nested subtype of `F`.
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun _ ↦ rfl

@[simp]
private theorem coe_normalizedTraceToLevelKerEquiv_apply (n : ℕ)
    (x : normalizedTraceToLevelKer p n) :
    (normalizedTraceToLevelKerEquiv p n x : F) =
      ⟨x, ((mem_normalizedTraceToLevelKer_iff p n).mp x.property).1⟩ := rfl

/-- The algebraic trace-zero subspace embeds isometrically in the kernel of the
completed normalized trace to level `n`. -/
noncomputable def normalizedTraceToLevelKerToCompletion (n : ℕ) :
    normalizedTraceToLevelKer p n →ₗᵢ[ℚ_[p]] (normalizedTraceCompletionToLevel p n).ker :=
  (normalizedTraceToLevel p n).kerToCompletion.comp
    (normalizedTraceToLevelKerEquiv p n).toLinearIsometry

/-- On underlying elements the inclusion of trace kernels is completion coercion. -/
@[simp]
theorem coe_normalizedTraceToLevelKerToCompletion (n : ℕ) (x : normalizedTraceToLevelKer p n) :
    (normalizedTraceToLevelKerToCompletion p n x : UniformSpace.Completion F) =
      (⟨x, ((mem_normalizedTraceToLevelKer_iff p n).mp x.property).1⟩ : F) := by
  -- Expose the completed trace in the implicit kernel type before rewriting the composition.
  change ((normalizedTraceToLevel p n).kerToCompletion.comp
    (normalizedTraceToLevelKerEquiv p n).toLinearIsometry x : UniformSpace.Completion F) = _
  rw [LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.coe_kerToCompletion]
  simp only [coe_normalizedTraceToLevelKerEquiv_apply]

/-- The algebraic trace kernel is dense in the kernel of the completed trace. -/
theorem denseRange_normalizedTraceToLevelKerToCompletion (n : ℕ) :
    DenseRange (normalizedTraceToLevelKerToCompletion p n) := by
  have hd : DenseRange (normalizedTraceToLevel p n).kerToCompletion := by
    apply ContinuousLinearMap.denseRange_kerToCompletion
    refine ⟨1, fun y _ ↦ ⟨⟨y, ?_⟩, ?_, ?_⟩⟩
    · exact (mem_cyclotomicTower_iff_exists_mem p Ω).mpr ⟨n, y.property⟩
    · exact normalizedTraceToLevel_apply_of_mem p n _ y.property
    · rw [one_mul]
      exact le_rfl
  -- Expose the completed trace in the implicit codomain kernel before rewriting.
  change DenseRange ((normalizedTraceToLevel p n).kerToCompletion.comp
    (normalizedTraceToLevelKerEquiv p n).toLinearIsometry)
  rw [LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry]
  exact hd.comp (normalizedTraceToLevelKerEquiv p n).surjective.denseRange
    (normalizedTraceToLevel p n).kerToCompletion.continuous

end padicCyclotomicField

end TauCeti
