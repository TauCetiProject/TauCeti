/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.FieldTheory.Trace
import TauCeti.Topology.Algebra.LinearMapCompletion

/-!
# Surjectivity on normalized trace kernels and their completions

Let `K` be a characteristic-zero field and `L/K` algebraic. Let `E`, `F` be intermediate fields
and `σ` a `K`-automorphism of `L` fixing `E` pointwise. If `F` is an increasing union of
finite-dimensional invariant subfields, injectivity of `σ - 1` on the kernel of the normalized
trace to `E` implies surjectivity on that kernel. Indeed the restriction to each finite-dimensional
kernel is an injective endomorphism, hence surjective.

For normed fields, a uniform inverse bound and nonexpansion of `σ` give a continuous linear
equivalence of the algebraic trace kernel. When `E ≤ F`, `E` is complete and the normalized
trace is bounded on `F`, the kernel of the completed trace is isometrically the completion of
the algebraic kernel. A continuous linear equivalence of the algebraic kernel therefore extends
to one of the completed kernel, with the same bound on its inverse.

## Main results

* `TauCeti.exists_sub_eq_of_mem_of_trace_eq_zero_of_finite_cover`: algebraic surjectivity.
* `TauCeti.exists_equiv_intermediateFieldTraceKernel_difference`: the inverse bound gives a
  continuous linear equivalence of the algebraic trace kernel.
* `TauCeti.intermediateFieldTraceKernelCompletionEquiv`: identification of the completed kernel.
* `TauCeti.exists_equiv_intermediateFieldTraceCompletion_ker`: the continuous linear equivalence
  on the completed kernel with the same inverse bound.
-/

open Algebra IntermediateField UniformSpace

public section

namespace TauCeti

section Fields

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Algebra.IsAlgebraic K L]

/-- The subspace of an intermediate field on which the normalized trace to another
intermediate field vanishes. -/
noncomputable def intermediateFieldTraceKernel (E F : IntermediateField K L) : Submodule K L :=
  F.toSubmodule ⊓ ((normalizedTrace E L).restrictScalars K).ker

/-- A field automorphism fixing the target intermediate field preserves its normalized trace. -/
theorem normalizedTrace_apply_eq_of_fix_intermediateField (E : IntermediateField K L)
    (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a) (x : L) :
    normalizedTrace E L (σ x) = normalizedTrace E L x := by
  let σ' : L →ₐ[E] L := { toRingHom := σ.toRingHom, commutes' := hfix }
  exact normalizedTrace_map E L σ' x

/-- An injective difference on the trace kernel of a finite-dimensional invariant subfield
is surjective on the same kernel. -/
theorem exists_sub_eq_of_mem_of_trace_eq_zero_of_injective
    (E F : IntermediateField K L) [FiniteDimensional K F] (σ : L ≃ₐ[K] L)
    (hfix : ∀ a : E, σ (a : L) = a) (hF : ∀ x ∈ F, σ x ∈ F)
    (hinj : ∀ x ∈ F, normalizedTrace E L x = 0 → σ x - x = 0 → x = 0)
    {x : L} (hx : x ∈ F) (h0 : normalizedTrace E L x = 0) :
    ∃ y ∈ F, normalizedTrace E L y = 0 ∧ σ y - y = x := by
  let tr : F →ₗ[K] E := ((normalizedTrace E L).restrictScalars K).comp F.val.toLinearMap
  let X := tr.ker
  let D₀ : F →ₗ[K] F :=
    ((σ.toLinearMap - LinearMap.id).comp F.val.toLinearMap).codRestrict F.toSubmodule
      (fun z ↦ F.sub_mem (hF z z.property) z.property)
  have hD₀ (z : F) : (D₀ z : L) = σ (z : L) - z := rfl
  let D : X →ₗ[K] X :=
    (D₀.comp X.subtype).codRestrict X (fun z ↦ by
      change normalizedTrace E L (D₀ z : L) = 0
      rw [hD₀, map_sub, normalizedTrace_apply_eq_of_fix_intermediateField E σ hfix, sub_self])
  have hD (z : X) : ((D z).val : L) = σ (z.val : L) - z.val := hD₀ z
  have h : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hz' : D z = 0 := LinearMap.mem_ker.mp hz
    have hzero : σ (z.val : L) - z.val = 0 :=
      (hD z).symm.trans (congrArg (fun w : X ↦ (w.val : L)) hz')
    exact Subtype.ext (Subtype.ext (hinj z.val z.val.property z.property hzero))
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp h (⟨⟨x, hx⟩, h0⟩ : X)
  exact ⟨y.val, y.val.property, y.property,
    (hD y).symm.trans (congrArg (fun z : X ↦ (z.val : L)) hy)⟩

/-- An injective difference on the trace kernel of a union of invariant finite-dimensional
subfields is surjective on the kernel of that union. -/
theorem exists_sub_eq_of_mem_of_trace_eq_zero_of_finite_cover
    (E F : IntermediateField K L) (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a)
    (A : ℕ → IntermediateField K L) [∀ n, FiniteDimensional K (A n)]
    (hAF : ∀ n, A n ≤ F) (hcover : ∀ x ∈ F, ∃ n, x ∈ A n)
    (hA : ∀ n x, x ∈ A n → σ x ∈ A n)
    (hinj : ∀ x ∈ F, normalizedTrace E L x = 0 → σ x - x = 0 → x = 0)
    {x : L} (hx : x ∈ F) (h0 : normalizedTrace E L x = 0) :
    ∃ y ∈ F, normalizedTrace E L y = 0 ∧ σ y - y = x := by
  obtain ⟨m, hm⟩ := hcover x hx
  obtain ⟨y, hy, hy0, he⟩ := exists_sub_eq_of_mem_of_trace_eq_zero_of_injective E (A m) σ hfix
    (hA m) (fun z hz ↦ hinj z (hAF m hz)) hm h0
  exact ⟨y, hAF m hy, hy0, he⟩

end Fields

section Normed

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  [CharZero K] [Algebra.IsAlgebraic K L]

/-- A uniform inverse estimate for the difference of a nonexpanding automorphism and the
identity on the trace kernel of a union of invariant finite-dimensional subfields gives a
continuous linear equivalence of the kernel, with the same bound on its inverse. -/
theorem exists_equiv_intermediateFieldTraceKernel_difference
    (E F : IntermediateField K L) (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a)
    (A : ℕ → IntermediateField K L) [∀ n, FiniteDimensional K (A n)]
    (hAF : ∀ n, A n ≤ F) (hcover : ∀ x ∈ F, ∃ n, x ∈ A n)
    (hA : ∀ n x, x ∈ A n → σ x ∈ A n) (hnorm : ∀ x, ‖σ x‖ ≤ ‖x‖) (C : ℝ)
    (hbound : ∀ x ∈ F, normalizedTrace E L x = 0 → ‖x‖ ≤ C * ‖σ x - x‖) :
    ∃ e : intermediateFieldTraceKernel E F ≃L[K] intermediateFieldTraceKernel E F,
      (∀ x, (e x : L) = σ (x : L) - x) ∧ ∀ y, ‖e.symm y‖ ≤ C * ‖y‖ := by
  let X := intermediateFieldTraceKernel E F
  have hF (x : L) (hx : x ∈ F) : σ x ∈ F := by
    obtain ⟨n, hn⟩ := hcover x hx
    exact hAF n (hA n x hn)
  let D : X →ₗ[K] X :=
    ((σ.toLinearMap - LinearMap.id).comp X.subtype).codRestrict X (fun x ↦ by
      change σ (x : L) - x ∈ F ∧ normalizedTrace E L (σ (x : L) - x) = 0
      refine ⟨F.sub_mem (hF x x.property.1) x.property.1, ?_⟩
      rw [map_sub, normalizedTrace_apply_eq_of_fix_intermediateField E σ hfix, sub_self])
  have hD (x : X) : (D x : L) = σ (x : L) - x := rfl
  have hlower (x : X) : ‖x‖ ≤ C * ‖D x‖ := by
    change ‖(x : L)‖ ≤ C * ‖(D x : L)‖
    rw [hD]
    exact hbound x x.property.1 x.property.2
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have := hlower x
    rw [LinearMap.mem_ker.mp hx, _root_.norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  have hsur : Function.Surjective D := by
    intro x
    obtain ⟨y, hy, hy0, he⟩ := exists_sub_eq_of_mem_of_trace_eq_zero_of_finite_cover E F σ hfix
      A hAF hcover hA (fun z hz hz0 hzero ↦ by simpa [hzero] using hbound z hz hz0)
      x.property.1 x.property.2
    exact ⟨⟨y, hy, hy0⟩, Subtype.ext he⟩
  let e := LinearEquiv.ofBijective D ⟨hinj, hsur⟩
  have hupper (x : X) : ‖e x‖ ≤ 2 * ‖x‖ := by
    change ‖(D x : L)‖ ≤ 2 * ‖(x : L)‖
    rw [hD, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left (hnorm x) _)
  have hinv (y : X) : ‖e.symm y‖ ≤ C * ‖y‖ := by
    have h := hlower (e.symm y)
    change ‖e.symm y‖ ≤ C * ‖e (e.symm y)‖ at h
    simpa using h
  exact ⟨e.toContinuousLinearEquivOfBounds 2 C hupper hinv, hD, hinv⟩

end Normed

section Completion

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  [CharZero K] [Algebra.IsAlgebraic K L]
  (E F : IntermediateField K L) (R : ℝ)
  (htrace : ∀ x : F, ‖normalizedTrace E L (x : L)‖ ≤ R * ‖x‖)

/-- The continuous normalized trace on an intermediate field, with a given bound. -/
noncomputable def intermediateFieldTrace : F →L[K] E :=
  (((normalizedTrace E L).restrictScalars K).comp F.val.toLinearMap).mkContinuous R htrace

variable [CompleteSpace E]

/-- The normalized trace from the completion of an intermediate field to a complete
intermediate field, assuming the algebraic trace satisfies a norm bound. -/
noncomputable def intermediateFieldTraceCompletion : Completion F →L[K] E :=
  (intermediateFieldTrace E F R htrace).fromCompletion

private noncomputable def intermediateFieldTraceKernelEquiv :
    intermediateFieldTraceKernel E F ≃ₗᵢ[K] (intermediateFieldTrace E F R htrace).ker where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨⟨x, x.property.1⟩, x.property.2⟩
      invFun := fun x ↦ ⟨x.val, x.val.property, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun _ ↦ rfl

/-- The algebraic normalized trace kernel embeds isometrically in the completed kernel. -/
noncomputable def intermediateFieldTraceKernelToCompletion :
    intermediateFieldTraceKernel E F →ₗᵢ[K] (intermediateFieldTraceCompletion E F R htrace).ker :=
  (intermediateFieldTrace E F R htrace).kerToCompletion.comp
    (intermediateFieldTraceKernelEquiv E F R htrace).toLinearIsometry

/-- On underlying elements the kernel inclusion is completion coercion. -/
theorem coe_intermediateFieldTraceKernelToCompletion (x : intermediateFieldTraceKernel E F) :
    (intermediateFieldTraceKernelToCompletion E F R htrace x : Completion F) =
      (⟨x, by exact x.property.1⟩ : F) :=
  ContinuousLinearMap.coe_kerToCompletion _ _

/-- If the complete target field lies in the source field, the algebraic trace kernel is
dense in the completed kernel. -/
theorem denseRange_intermediateFieldTraceKernelToCompletion (hEF : E ≤ F) :
    DenseRange (intermediateFieldTraceKernelToCompletion E F R htrace) := by
  have hd : DenseRange (intermediateFieldTrace E F R htrace).kerToCompletion := by
    apply ContinuousLinearMap.denseRange_kerToCompletion
    refine ⟨1, fun y _ ↦ ⟨⟨y, hEF y.property⟩, ?_, ?_⟩⟩
    · change normalizedTrace E L (y : L) = y
      exact Subtype.ext (TauCeti.Algebra.normalizedTrace_eq_self_of_mem y.property)
    · rw [one_mul]
      exact le_rfl
  exact hd.comp (intermediateFieldTraceKernelEquiv E F R htrace).surjective.denseRange
    (intermediateFieldTrace E F R htrace).kerToCompletion.continuous

local instance : IsBoundedSMul K ((intermediateFieldTraceCompletion E F R htrace).ker) := by
  constructor
  · intro a x y
    change dist (a • (x : Completion F)) (a • (y : Completion F)) ≤
      dist a 0 * dist (x : Completion F) (y : Completion F)
    rw [dist_eq_norm, dist_zero_right, dist_eq_norm,
      ← smul_sub a (x : Completion F) (y : Completion F), norm_smul]
  · intro a b x
    change dist (a • (x : Completion F)) (b • (x : Completion F)) ≤
      dist a b * dist (x : Completion F) 0
    rw [dist_eq_norm, dist_eq_norm, dist_zero_right,
      ← sub_smul a b (x : Completion F), norm_smul]

/-- The completion of the algebraic trace kernel identifies isometrically with the kernel of
the completed normalized trace. -/
noncomputable def intermediateFieldTraceKernelCompletionEquiv (hEF : E ≤ F) :
    Completion (intermediateFieldTraceKernel E F) ≃ₗᵢ[K]
      (intermediateFieldTraceCompletion E F R htrace).ker :=
  LinearIsometryEquiv.ofSurjective
    (intermediateFieldTraceKernelToCompletion E F R htrace).fromCompletion
    ((intermediateFieldTraceKernelToCompletion E F R htrace).fromCompletion_surjective_of_denseRange
      (denseRange_intermediateFieldTraceKernelToCompletion E F R htrace hEF))

/-- The bounded inverse of a continuous linear automorphism of the algebraic trace kernel
extends to such an inverse on the completed trace kernel, preserving the bound. -/
theorem exists_equiv_intermediateFieldTraceCompletion_ker (hEF : E ≤ F)
    (e : intermediateFieldTraceKernel E F ≃L[K] intermediateFieldTraceKernel E F)
    (C : ℝ) (hinv : ∀ y, ‖e.symm y‖ ≤ C * ‖y‖) :
    ∃ e' : (intermediateFieldTraceCompletion E F R htrace).ker ≃L[K]
        (intermediateFieldTraceCompletion E F R htrace).ker,
      (∀ x, e' (intermediateFieldTraceKernelToCompletion E F R htrace x) =
        intermediateFieldTraceKernelToCompletion E F R htrace (e x)) ∧
      ∀ y, ‖e'.symm y‖ ≤ C * ‖y‖ := by
  let j := intermediateFieldTraceKernelCompletionEquiv E F R htrace hEF
  have hj (x : intermediateFieldTraceKernel E F) :
      j x = intermediateFieldTraceKernelToCompletion E F R htrace x := by
    change (intermediateFieldTraceKernelToCompletion E F R htrace).fromCompletion
      (x : Completion (intermediateFieldTraceKernel E F)) = _
    exact LinearIsometry.fromCompletion_apply_coe _ _
  let J := j.toContinuousLinearEquiv
  let X := intermediateFieldTraceKernel E F
  let Y := Completion X
  have hnorm : Continuous (fun y : Y ↦ ‖y‖) := by
    change Continuous (Completion.extension (norm : X → ℝ))
    exact Completion.continuous_extension
  have hbound (y : Y) : ‖e.completion.symm y‖ ≤ C * ‖y‖ := by
    rw [ContinuousLinearEquiv.completion_symm]
    induction y using Completion.induction_on with
    | hp =>
      exact isClosed_le (hnorm.comp e.symm.completion.continuous) (continuous_const.mul hnorm)
    | ih y =>
      rw [ContinuousLinearEquiv.completion_apply_coe]
      change ‖((e.symm y : X) : Completion X)‖ ≤ C * ‖(y : Completion X)‖
      rw [Completion.norm_coe, Completion.norm_coe]
      exact hinv y
  refine ⟨(J.symm.trans e.completion).trans J, ?_, ?_⟩
  · intro x
    change j (e.completion (j.symm (intermediateFieldTraceKernelToCompletion E F R htrace x))) = _
    rw [← hj x, LinearIsometryEquiv.symm_apply_apply,
      ContinuousLinearEquiv.completion_apply_coe, hj]
  · intro y
    change ‖j (e.completion.symm (j.symm y))‖ ≤ _
    rw [j.norm_map, ← j.symm.norm_map y]
    exact hbound (j.symm y)

end Completion

end TauCeti
