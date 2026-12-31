/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.Topology.Algebra.UniformRing
public import TauCeti.FieldTheory.Trace
import TauCeti.Analysis.Normed.Field.NormalizedTrace.Bound

/-!
# Bounded normalized traces on completions

A uniform norm bound on the normalized trace of an algebraic extension `L/K`, with `K`
complete of characteristic zero, extends it to a continuous linear retraction on `Completion L`.
`Algebra.normalizedTraceCompletionEquiv` splits that completion into constants and the trace
kernel. This construction applies at complete stages of a tower satisfying the stated normed-field
hypotheses, once their algebraic trace bound is known.

Compatibility with continuous algebra homomorphisms allows comparison between subextensions.
The same completion construction applies to the bounded normalized trace from one intermediate
field to another complete intermediate field, with the original trace kernel viewed as a
subspace of the ambient field. `IntermediateField.normalizedTraceKerCompletionEquiv` identifies
the completion of the algebraic trace kernel isometrically with the completed trace kernel
when `E ≤ F`; then `IntermediateField.inclusionToCompletion` is a section of the completed trace,
and `IntermediateField.sub_inclusionToCompletion_mem_ker` splits the completion as `E` plus the
completed trace kernel.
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
  rw [normalizedTraceCompletion]
  exact ContinuousLinearMap.norm_fromCompletion_apply_le _ h x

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
  ((normalizedTrace K L).mkContinuous C h).kerToCompletionOfEquiv
    (normalizedTraceKerEquiv K L C h)

/-- On underlying vectors the kernel inclusion is the completion coercion. -/
@[simp]
theorem coe_normalizedTraceKerToCompletion (x : (normalizedTrace K L).ker) :
    (normalizedTraceKerToCompletion K L C h x : Completion L) = (x : L) := by
  -- Unfold the completed trace in the implicit kernel type before rewriting the inclusion.
  change (((normalizedTrace K L).mkContinuous C h).kerToCompletionOfEquiv
    (normalizedTraceKerEquiv K L C h) x : Completion L) = (x : L)
  rw [ContinuousLinearMap.coe_kerToCompletionOfEquiv]
  simp only [normalizedTraceKerEquiv, LinearIsometryEquiv.coe_ofEq_apply]

/-- The algebraic normalized-trace kernel is dense in the completed trace kernel. -/
theorem denseRange_normalizedTraceKerToCompletion :
    DenseRange (normalizedTraceKerToCompletion K L C h) := by
  -- Expose the completed trace in the implicit codomain kernel.
  change DenseRange (((normalizedTrace K L).mkContinuous C h).kerToCompletionOfEquiv
    (normalizedTraceKerEquiv K L C h))
  apply ContinuousLinearMap.denseRange_kerToCompletionOfEquiv
  refine ⟨1, fun y _ ↦ ⟨algebraMap K L y, ?_, by simp⟩⟩
  rw [LinearMap.mkContinuous_apply, normalizedTrace_algebraMap_apply_eq_self]

end

variable (K L : Type*) [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsIntegral K L]
  (C : ℝ) (h : ∀ x : L, ‖normalizedTrace K L x‖ ≤ C * ‖x‖)

/-- The algebraic bound also bounds the operator norm of the completed trace. -/
theorem norm_normalizedTraceCompletion_le :
    ‖normalizedTraceCompletion K L C h‖ ≤ C := by
  rw [normalizedTraceCompletion, ContinuousLinearMap.norm_fromCompletion]
  have hC := one_le_of_norm_normalizedTrace_one_le K L (h 1)
  exact (normalizedTrace K L).mkContinuous_norm_le (zero_le_one.trans hC) h

end Algebra

namespace IntermediateField

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  [CharZero K] [Algebra.IsAlgebraic K L]
  (E F : IntermediateField K L)
  (htrace : ∃ R : ℝ, ∀ x : F, ‖Algebra.normalizedTrace E L (x : L)‖ ≤ R * ‖x‖)

include htrace in
private theorem normalizedTraceCLM_hasBound :
    ∃ R : ℝ, ∀ x : F,
      ‖(((Algebra.normalizedTrace E L).restrictScalars K).comp F.val.toLinearMap) x‖ ≤ R * ‖x‖ := by
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
    IntermediateField.coe_val] using htrace

/-- The continuous normalized trace on an intermediate field, assuming it is bounded. -/
noncomputable def normalizedTraceCLM : F →L[K] E :=
  LinearMap.mkContinuousOfExistsBound
    (((Algebra.normalizedTrace E L).restrictScalars K).comp F.val.toLinearMap)
    (E.normalizedTraceCLM_hasBound F htrace)

/-- The bounded realization agrees with the algebraic normalized trace. -/
@[simp]
theorem normalizedTraceCLM_apply (x : F) :
    E.normalizedTraceCLM F htrace x = Algebra.normalizedTrace E L (x : L) := by
  simp [normalizedTraceCLM]

omit [CharZero K] [Algebra.IsAlgebraic K L] in
/-- The inclusion of an intermediate field `E ≤ F` into the completion of `F`. When `E` is
complete it is a section of `IntermediateField.normalizedTraceCompletion`. -/
noncomputable def inclusionToCompletion (hEF : E ≤ F) : E →L[K] Completion F :=
  (Completion.toComplₗᵢ.comp
    { toLinearMap := (IntermediateField.inclusion hEF).toLinearMap
      norm_map' := fun _ ↦ rfl }).toContinuousLinearMap

omit [CharZero K] [Algebra.IsAlgebraic K L] in
/-- The inclusion of `E` into the completion of `F` is the coercion of the element, viewed in
`F`. -/
theorem inclusionToCompletion_apply (hEF : E ≤ F) (y : E) :
    E.inclusionToCompletion F hEF y = ((⟨(y : L), hEF y.property⟩ : F) : Completion F) :=
  (rfl)

variable [CompleteSpace E]

/-- The normalized trace from the completion of an intermediate field to a complete
intermediate field, assuming the algebraic trace is bounded. -/
noncomputable def normalizedTraceCompletion : Completion F →L[K] E :=
  (E.normalizedTraceCLM F htrace).fromCompletion

/-- A pointwise bound on the algebraic normalized trace persists on the completion. -/
theorem norm_normalizedTraceCompletion_apply_le {C : ℝ}
    (h : ∀ x : F, ‖Algebra.normalizedTrace E L (x : L)‖ ≤ C * ‖x‖) (x : Completion F) :
    ‖E.normalizedTraceCompletion F ⟨C, h⟩ x‖ ≤ C * ‖x‖ := by
  rw [normalizedTraceCompletion]
  exact ContinuousLinearMap.norm_fromCompletion_apply_le _
    (fun y ↦ by simpa only [normalizedTraceCLM_apply] using h y) x

/-- The completed trace agrees with the bounded algebraic trace. -/
@[simp]
theorem normalizedTraceCompletion_coe (x : F) :
    E.normalizedTraceCompletion F htrace (x : Completion F) =
      E.normalizedTraceCLM F htrace x :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

/-- The completed normalized trace is a retraction of the inclusion of `E ≤ F` into the
completion of `F`. -/
@[simp]
theorem normalizedTraceCompletion_inclusionToCompletion (hEF : E ≤ F) (y : E) :
    E.normalizedTraceCompletion F htrace (E.inclusionToCompletion F hEF y) = y := by
  rw [inclusionToCompletion_apply, normalizedTraceCompletion_coe, normalizedTraceCLM_apply]
  exact Subtype.ext (TauCeti.Algebra.normalizedTrace_eq_self_of_mem y.property)

/-- An element of the completion of `F` differs from the image of its trace by an element of the
trace kernel: the decomposition `Completion F = E ⊕ ker`. -/
theorem sub_inclusionToCompletion_mem_ker (hEF : E ≤ F) (x : Completion F) :
    x - E.inclusionToCompletion F hEF (E.normalizedTraceCompletion F htrace x) ∈
      (E.normalizedTraceCompletion F htrace).ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    normalizedTraceCompletion_inclusionToCompletion, sub_self]

private noncomputable def normalizedTraceKerEquiv :
    E.normalizedTraceKer F ≃ₗᵢ[K] (E.normalizedTraceCLM F htrace).ker
    where
  toLinearEquiv :=
    { toFun := fun x ↦
        let hx := (E.mem_normalizedTraceKer F).mp x.property
        ⟨⟨x, hx.1⟩, LinearMap.mem_ker.mpr (by
          simpa only [ContinuousLinearMap.coe_coe, normalizedTraceCLM_apply] using
            hx.2)⟩
      invFun := fun x ↦ ⟨x.val, (E.mem_normalizedTraceKer F).mpr
        ⟨x.val.property, by
          simpa only [ContinuousLinearMap.coe_coe, normalizedTraceCLM_apply] using
            LinearMap.mem_ker.mp x.property⟩⟩
      -- Both maps only change subtype membership proofs, with all operations inherited from L.
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun _ ↦ rfl

omit [CompleteSpace E] in
@[simp]
private theorem coe_normalizedTraceKerEquiv_apply (x : E.normalizedTraceKer F) :
    (E.normalizedTraceKerEquiv F htrace x : F) =
      ⟨x, ((E.mem_normalizedTraceKer F).mp x.property).1⟩ := rfl

/-- The algebraic normalized trace kernel embeds isometrically in the completed kernel. -/
noncomputable def normalizedTraceKerToCompletion :
    E.normalizedTraceKer F →ₗᵢ[K]
      (E.normalizedTraceCompletion F htrace).ker :=
  -- The target kernel is definitionally that of `(E.normalizedTraceCLM F htrace).fromCompletion`,
  -- by `normalizedTraceCompletion`.
  (E.normalizedTraceCLM F htrace).kerToCompletionOfEquiv
    (E.normalizedTraceKerEquiv F htrace)

/-- On underlying elements the kernel inclusion is completion coercion. -/
@[simp]
theorem coe_normalizedTraceKerToCompletion
    (x : E.normalizedTraceKer F) :
    (E.normalizedTraceKerToCompletion F htrace x : Completion F) =
      (⟨x, ((E.mem_normalizedTraceKer F).mp x.property).1⟩ : F) := by
  -- Expose the completed trace in the implicit kernel type before using the generic inclusion.
  change ((E.normalizedTraceCLM F htrace).kerToCompletionOfEquiv
    (E.normalizedTraceKerEquiv F htrace) x : Completion F) = _
  rw [ContinuousLinearMap.coe_kerToCompletionOfEquiv]
  simp only [coe_normalizedTraceKerEquiv_apply]

omit [CompleteSpace E] in
private theorem normalizedTraceCLM_bounded_lifts (hEF : E ≤ F) :
    ∃ C : ℝ, ∀ y ∈ Set.range (E.normalizedTraceCLM F htrace),
      ∃ x, E.normalizedTraceCLM F htrace x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  refine ⟨1, fun y _ ↦ ⟨⟨y, hEF y.property⟩, ?_, ?_⟩⟩
  · rw [normalizedTraceCLM_apply]
    exact Subtype.ext (TauCeti.Algebra.normalizedTrace_eq_self_of_mem y.property)
  · rw [one_mul]
    exact le_rfl

/-- If the complete target field lies in the source field, the algebraic trace kernel is
dense in the completed kernel. -/
theorem denseRange_normalizedTraceKerToCompletion (hEF : E ≤ F) :
    DenseRange (E.normalizedTraceKerToCompletion F htrace) := by
  -- Expose the completed trace in the implicit codomain kernel.
  change DenseRange ((E.normalizedTraceCLM F htrace).kerToCompletionOfEquiv
    (E.normalizedTraceKerEquiv F htrace))
  exact ContinuousLinearMap.denseRange_kerToCompletionOfEquiv _ _
    (E.normalizedTraceCLM_bounded_lifts F htrace hEF)

/-- The completion of the algebraic trace kernel identifies isometrically with the kernel of
the completed normalized trace. -/
noncomputable def normalizedTraceKerCompletionEquiv (hEF : E ≤ F) :
    Completion (E.normalizedTraceKer F) ≃ₗᵢ[K]
      (E.normalizedTraceCompletion F htrace).ker :=
  (E.normalizedTraceCLM F htrace).kerCompletionEquiv
    (E.normalizedTraceKerEquiv F htrace)
    (E.normalizedTraceCLM_bounded_lifts F htrace hEF)

/-- On algebraic elements the completion equivalence is the kernel inclusion. -/
@[simp]
theorem normalizedTraceKerCompletionEquiv_coe (hEF : E ≤ F)
    (x : E.normalizedTraceKer F) :
    E.normalizedTraceKerCompletionEquiv F htrace hEF x =
      E.normalizedTraceKerToCompletion F htrace x :=
  ContinuousLinearMap.kerCompletionEquiv_coe _ _ _ _

end IntermediateField
