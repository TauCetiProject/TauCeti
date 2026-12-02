/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.Topology.Algebra.UniformRing

/-!
# Bounded normalized traces on completions

A uniform norm bound on the normalized trace of an algebraic extension `L/K`, with `K`
complete of characteristic zero, extends it to a continuous linear retraction on `Completion L`.
`Algebra.normalizedTraceCompletionEquiv` splits that completion into constants and the trace
kernel. This construction applies at complete stages of a tower satisfying the stated normed-field
hypotheses, once their algebraic trace bound is known.

Compatibility with continuous algebra homomorphisms allows comparison between subextensions.
Invariance under completed automorphisms over an ultrametric base is developed in
`TauCeti.Analysis.Normed.Field.NormalizedTrace.Galois`.
-/

public section

open UniformSpace Completion

namespace Algebra

section

variable (K L : Type*) [NormedField K] [CompleteSpace K] [CharZero K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsIntegral K L]
  (C : ℝ) (h : ∀ x : L, ‖normalizedTrace K L x‖ ≤ C * ‖x‖)

/-- The continuous extension of a bounded normalized trace to the completion. -/
noncomputable def normalizedTraceCompletion : Completion L →L[K] K :=
  ((normalizedTrace K L).mkContinuous C h).fromCompletion

/-- The completed normalized trace agrees with the algebraic normalized trace. -/
@[simp]
theorem normalizedTraceCompletion_coe (x : L) :
    normalizedTraceCompletion K L C h (x : Completion L) = normalizedTrace K L x := by
  simp [normalizedTraceCompletion]

/-- A continuous map agreeing with the algebraic trace is the completed normalized trace.
In particular, the extension is independent of the chosen bound. -/
theorem eq_normalizedTraceCompletion_of_continuous {f : Completion L → K}
    (hf : Continuous f) (hf_coe : ∀ x : L, f x = normalizedTrace K L x) :
    f = normalizedTraceCompletion K L C h :=
  Completion.ext hf (normalizedTraceCompletion K L C h).continuous fun x ↦ by
    rw [hf_coe, normalizedTraceCompletion_coe]

/-- The completed normalized trace fixes the scalar field. -/
@[simp]
theorem normalizedTraceCompletion_algebraMap (a : K) :
    normalizedTraceCompletion K L C h (algebraMap K (Completion L) a) = a := by
  rw [Completion.algebraMap_def, normalizedTraceCompletion_coe]
  exact normalizedTrace_algebraMap_apply_eq_self K L a

/-- Completed normalized traces commute with continuous algebra homomorphisms. -/
theorem normalizedTraceCompletion_mapAlgHom {E : Type*} [NormedField E]
    [NormedAlgebra K E] [Algebra.IsIntegral K E]
    (D : ℝ) (hE : ∀ x : E, ‖normalizedTrace K E x‖ ≤ D * ‖x‖)
    (f : E →ₐ[K] L) (hf : Continuous f) (x : Completion E) :
    normalizedTraceCompletion K L C h (Completion.mapAlgHom f hf x) =
      normalizedTraceCompletion K E D hE x := by
  refine congrFun (eq_normalizedTraceCompletion_of_continuous K E D hE
    ((normalizedTraceCompletion K L C h).continuous.comp
      (Completion.continuous_mapAlgHom f hf)) ?_) x
  intro y
  rw [Function.comp_apply, Completion.mapAlgHom_coe, normalizedTraceCompletion_coe]
  exact normalizedTrace_map K L f y

/-- The algebraic pointwise bound persists on the completion, even over a trivially normed base. -/
theorem norm_normalizedTraceCompletion_apply_le (x : Completion L) :
    ‖normalizedTraceCompletion K L C h x‖ ≤ C * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x => simpa only [normalizedTraceCompletion_coe, Completion.norm_coe] using h x

/-- The continuous splitting into scalars and the kernel of the completed normalized trace. -/
noncomputable def normalizedTraceCompletionEquiv :
    Completion L ≃L[K] K × (normalizedTraceCompletion K L C h).ker :=
  ContinuousLinearEquiv.equivOfRightInverse (normalizedTraceCompletion K L C h)
    (algebraMapCLM K (Completion L)) (normalizedTraceCompletion_algebraMap K L C h)

/-- The scalar coordinate of the splitting is the completed normalized trace. -/
@[simp]
theorem normalizedTraceCompletionEquiv_fst (x : Completion L) :
    (normalizedTraceCompletionEquiv K L C h x).1 = normalizedTraceCompletion K L C h x :=
  ContinuousLinearEquiv.fst_equivOfRightInverse _ _ _ x

/-- The kernel coordinate subtracts the scalar inclusion of the completed normalized trace. -/
@[simp]
theorem normalizedTraceCompletionEquiv_snd (x : Completion L) :
    ((normalizedTraceCompletionEquiv K L C h x).2 : Completion L) =
      x - algebraMap K (Completion L) (normalizedTraceCompletion K L C h x) :=
  ContinuousLinearEquiv.snd_equivOfRightInverse _ _ _ x

/-- The inverse splitting adds the scalar and trace-zero components. -/
@[simp]
theorem normalizedTraceCompletionEquiv_symm_apply
    (x : K × (normalizedTraceCompletion K L C h).ker) :
    (normalizedTraceCompletionEquiv K L C h).symm x =
      algebraMap K (Completion L) x.1 + x.2 :=
  ContinuousLinearEquiv.equivOfRightInverse_symm_apply _ _ _ x

/-- The kernel transport induced by the bounded realization of the algebraic trace. -/
private noncomputable def normalizedTraceKerEquiv :
    (normalizedTrace K L).ker ≃ₗᵢ[K] ((normalizedTrace K L).mkContinuous C h).ker :=
  LinearIsometryEquiv.ofEq _ _
    (congrArg LinearMap.ker ((normalizedTrace K L).mkContinuous_coe C h)).symm

/-- The isometric inclusion of the algebraic normalized-trace kernel in the completed kernel. -/
noncomputable def normalizedTraceKerToCompletion :
    (normalizedTrace K L).ker →ₗᵢ[K] (normalizedTraceCompletion K L C h).ker :=
  ((normalizedTrace K L).mkContinuous C h).kerToCompletion.comp
    (normalizedTraceKerEquiv K L C h).toLinearIsometry

/-- On underlying vectors the kernel inclusion is the completion coercion. -/
@[simp]
theorem coe_normalizedTraceKerToCompletion (x : (normalizedTrace K L).ker) :
    (normalizedTraceKerToCompletion K L C h x : Completion L) = (x : L) := by
  -- Unfold the completed trace in the implicit kernel type before rewriting the composition.
  change (((normalizedTrace K L).mkContinuous C h).kerToCompletion.comp
    (normalizedTraceKerEquiv K L C h).toLinearIsometry x : Completion L) = (x : L)
  rw [LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.coe_kerToCompletion]
  simp only [normalizedTraceKerEquiv, LinearIsometryEquiv.coe_ofEq_apply]

/-- The algebraic normalized-trace kernel is dense in the completed trace kernel. -/
theorem denseRange_normalizedTraceKerToCompletion :
    DenseRange (normalizedTraceKerToCompletion K L C h) := by
  have hd : DenseRange ((normalizedTrace K L).mkContinuous C h).kerToCompletion := by
    apply ContinuousLinearMap.denseRange_kerToCompletion
    refine ⟨1, fun y _ ↦ ⟨algebraMap K L y, ?_, by simp⟩⟩
    rw [LinearMap.mkContinuous_apply, normalizedTrace_algebraMap_apply_eq_self]
  -- As above, expose the completed trace in the implicit codomain kernel before rewriting.
  change DenseRange (((normalizedTrace K L).mkContinuous C h).kerToCompletion.comp
    (normalizedTraceKerEquiv K L C h).toLinearIsometry)
  rw [LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry]
  exact hd.comp (normalizedTraceKerEquiv K L C h).surjective.denseRange
    ((normalizedTrace K L).mkContinuous C h).kerToCompletion.continuous

end

variable (K L : Type*) [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsIntegral K L]
  (C : ℝ) (h : ∀ x : L, ‖normalizedTrace K L x‖ ≤ C * ‖x‖)

/-- The algebraic bound also bounds the operator norm of the completed trace. -/
theorem norm_normalizedTraceCompletion_le :
    ‖normalizedTraceCompletion K L C h‖ ≤ C := by
  rw [normalizedTraceCompletion, ContinuousLinearMap.norm_fromCompletion]
  have hC : (1 : ℝ) ≤ C := by
    have h1 := h (algebraMap K L 1)
    rw [normalizedTrace_algebraMap_apply_eq_self] at h1
    simpa using h1
  exact (normalizedTrace K L).mkContinuous_norm_le (zero_le_one.trans hC) h

end Algebra
