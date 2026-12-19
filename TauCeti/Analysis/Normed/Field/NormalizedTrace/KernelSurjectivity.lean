/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.FieldTheory.Trace

/-!
# Surjectivity on normalized trace kernels and their completions

Let `K` be a characteristic-zero field and `L/K` algebraic. Let `E`, `F` be intermediate fields
and `σ` a `K`-automorphism of `L` fixing `E` pointwise. If `F` is a union of finite-dimensional
invariant subfields, injectivity of `σ - 1` on the kernel of the normalized trace to `E` implies
surjectivity on that kernel. Indeed the restriction to each finite-dimensional kernel is an
injective endomorphism, hence surjective, by
`exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_finite_cover`.

For normed fields, a uniform inverse bound and nonexpansion of `σ` give a continuous linear
equivalence of the algebraic trace kernel. When `E ≤ F`, `E` is complete and the normalized
trace is bounded on `F`, the kernel of the completed trace is isometrically the completion of
the algebraic kernel. A continuous linear equivalence of the algebraic kernel therefore extends
to one of the completed kernel, with the same bound on its inverse. This abstracts Tate's
invertibility argument for `γ - 1` on the trace-zero part of the cyclotomic tower.

## Main results

* `TauCeti.exists_equiv_intermediateFieldNormalizedTraceKer_difference`: the inverse bound gives
  a continuous linear equivalence of the algebraic trace kernel.
* `TauCeti.intermediateFieldNormalizedTraceKerCompletionEquiv`: identification of the completed
  kernel.
* `TauCeti.exists_equiv_intermediateFieldNormalizedTraceCompletion_ker`: the continuous linear
  equivalence on the completed kernel with the same inverse bound.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.1, §3.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.3,
  Lemma 14.3.1 and Proposition 14.3.3.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Proposition 4.46.
-/

open Algebra IntermediateField UniformSpace

public section

namespace TauCeti

section Normed

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  [CharZero K] [Algebra.IsAlgebraic K L]

/-- A uniform inverse estimate for the difference of a nonexpanding automorphism and the
identity on the trace kernel of a union of invariant finite-dimensional subfields gives a
continuous linear equivalence of the kernel, with the same bound on its inverse. -/
theorem exists_equiv_intermediateFieldNormalizedTraceKer_difference {ι : Sort*}
    (E F : IntermediateField K L) (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a)
    (A : ι → IntermediateField K L) [∀ n, FiniteDimensional K (A n)]
    (hAF : ∀ n, A n ≤ F) (hcover : ∀ x ∈ F, ∃ n, x ∈ A n)
    (hA : ∀ n x, x ∈ A n → σ x ∈ A n) (hnorm : ∀ x, ‖σ x‖ ≤ ‖x‖) (C : ℝ)
    (hbound : ∀ x ∈ F, normalizedTrace E L x = 0 → ‖x‖ ≤ C * ‖σ x - x‖) :
    ∃ e : intermediateFieldNormalizedTraceKer E F ≃L[K] intermediateFieldNormalizedTraceKer E F,
      (∀ x, (e x : L) = σ (x : L) - x) ∧ ∀ y, ‖e.symm y‖ ≤ C * ‖y‖ := by
  let X := intermediateFieldNormalizedTraceKer E F
  have hF (x : L) (hx : x ∈ F) : σ x ∈ F := by
    obtain ⟨n, hn⟩ := hcover x hx
    exact hAF n (hA n x hn)
  let D : X →ₗ[K] X := intermediateFieldNormalizedTraceKerSub E F σ hfix hF
  have hD (x : X) : (D x : L) = σ (x : L) - x :=
    coe_intermediateFieldNormalizedTraceKerSub_apply E F σ hfix hF x
  have hlower (x : X) : ‖x‖ ≤ C * ‖D x‖ := by
    have hx := (mem_intermediateFieldNormalizedTraceKer E F).mp x.property
    rw [← Submodule.norm_coe x, ← Submodule.norm_coe (D x), hD]
    exact hbound x hx.1 hx.2
  have hinj' (x : L) (hx : x ∈ F) (h0 : normalizedTrace E L x = 0)
      (hzero : σ x - x = 0) : x = 0 := by
    simpa [hzero] using hbound x hx h0
  have hinj : Function.Injective D :=
    intermediateFieldNormalizedTraceKerSub_injective E F σ hfix hF hinj'
  have hsur : Function.Surjective D := by
    intro x
    have hx := (mem_intermediateFieldNormalizedTraceKer E F).mp x.property
    obtain ⟨y, hy, hy0, he⟩ :=
      exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_finite_cover E F σ hfix
        A hAF hcover hA hinj' hx.1 hx.2
    exact ⟨⟨y, (mem_intermediateFieldNormalizedTraceKer E F).mpr ⟨hy, hy0⟩⟩,
      Subtype.ext (by rw [hD]; exact he)⟩
  let e := LinearEquiv.ofBijective D ⟨hinj, hsur⟩
  have he (x : X) : e x = D x := LinearEquiv.ofBijective_apply D x
  have hupper (x : X) : ‖e x‖ ≤ 2 * ‖x‖ := by
    rw [he, ← Submodule.norm_coe (D x), ← Submodule.norm_coe x, hD, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left (hnorm x) _)
  have hinv (y : X) : ‖e.symm y‖ ≤ C * ‖y‖ := by
    have h := hlower (e.symm y)
    rw [← he, LinearEquiv.apply_symm_apply] at h
    exact h
  exact ⟨e.toContinuousLinearEquivOfBounds 2 C hupper hinv,
    fun x ↦ (congrArg Subtype.val (he x)).trans (hD x), hinv⟩

end Normed

section Completion

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  [CharZero K] [Algebra.IsAlgebraic K L]
  (E F : IntermediateField K L)
  (htrace : ∃ R : ℝ, ∀ x : F, ‖normalizedTrace E L (x : L)‖ ≤ R * ‖x‖)

include htrace in
private theorem intermediateFieldNormalizedTrace_hasBound :
    ∃ R : ℝ, ∀ x : F,
      ‖(((normalizedTrace E L).restrictScalars K).comp F.val.toLinearMap) x‖ ≤ R * ‖x‖ :=
  htrace

/-- The continuous normalized trace on an intermediate field, assuming it is bounded. -/
noncomputable def intermediateFieldNormalizedTrace : F →L[K] E :=
  (((normalizedTrace E L).restrictScalars K).comp F.val.toLinearMap).mkContinuousOfExistsBound
    (intermediateFieldNormalizedTrace_hasBound E F htrace)

/-- The bounded realization agrees with the algebraic normalized trace. -/
@[simp]
theorem intermediateFieldNormalizedTrace_apply (x : F) :
    intermediateFieldNormalizedTrace E F htrace x = normalizedTrace E L (x : L) := by
  rw [intermediateFieldNormalizedTrace, LinearMap.mkContinuousOfExistsBound_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
    IntermediateField.coe_val]

variable [CompleteSpace E]

/-- The normalized trace from the completion of an intermediate field to a complete
intermediate field, assuming the algebraic trace is bounded. -/
noncomputable def intermediateFieldNormalizedTraceCompletion : Completion F →L[K] E :=
  (intermediateFieldNormalizedTrace E F htrace).fromCompletion

/-- The completed trace agrees with the bounded algebraic trace. -/
@[simp]
theorem intermediateFieldNormalizedTraceCompletion_coe (x : F) :
    intermediateFieldNormalizedTraceCompletion E F htrace (x : Completion F) =
      intermediateFieldNormalizedTrace E F htrace x :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

private noncomputable def intermediateFieldNormalizedTraceKerEquiv :
    intermediateFieldNormalizedTraceKer E F ≃ₗᵢ[K] (intermediateFieldNormalizedTrace E F htrace).ker
    where
  toLinearEquiv :=
    { toFun := fun x ↦
        let hx := (mem_intermediateFieldNormalizedTraceKer E F).mp x.property
        ⟨⟨x, hx.1⟩, LinearMap.mem_ker.mpr (by
          simpa only [ContinuousLinearMap.coe_coe, intermediateFieldNormalizedTrace_apply] using
            hx.2)⟩
      invFun := fun x ↦ ⟨x.val, (mem_intermediateFieldNormalizedTraceKer E F).mpr
        ⟨x.val.property, by
          simpa only [ContinuousLinearMap.coe_coe, intermediateFieldNormalizedTrace_apply] using
            LinearMap.mem_ker.mp x.property⟩⟩
      -- Both maps only change subtype membership proofs, with all operations inherited from L.
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun _ ↦ rfl

/-- The algebraic normalized trace kernel embeds isometrically in the completed kernel. -/
noncomputable def intermediateFieldNormalizedTraceKerToCompletion :
    intermediateFieldNormalizedTraceKer E F →ₗᵢ[K]
      (intermediateFieldNormalizedTraceCompletion E F htrace).ker :=
  (intermediateFieldNormalizedTrace E F htrace).kerToCompletionOfEquiv
    (intermediateFieldNormalizedTraceKerEquiv E F htrace)

/-- On underlying elements the kernel inclusion is completion coercion. -/
@[simp]
theorem coe_intermediateFieldNormalizedTraceKerToCompletion
    (x : intermediateFieldNormalizedTraceKer E F) :
    (intermediateFieldNormalizedTraceKerToCompletion E F htrace x : Completion F) =
      (⟨x, ((mem_intermediateFieldNormalizedTraceKer E F).mp x.property).1⟩ : F) := by
  -- Expose the completed trace in the implicit kernel type before using the generic inclusion.
  change ((intermediateFieldNormalizedTrace E F htrace).kerToCompletionOfEquiv
    (intermediateFieldNormalizedTraceKerEquiv E F htrace) x : Completion F) = _
  rw [ContinuousLinearMap.coe_kerToCompletionOfEquiv]
  -- The remaining equivalence only changes membership proofs of the same element.
  simp [intermediateFieldNormalizedTraceKerEquiv]
  rfl

omit [CompleteSpace E] in
private theorem intermediateFieldNormalizedTrace_bounded_lifts (hEF : E ≤ F) :
    ∃ C : ℝ, ∀ y ∈ Set.range (intermediateFieldNormalizedTrace E F htrace),
      ∃ x, intermediateFieldNormalizedTrace E F htrace x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  refine ⟨1, fun y _ ↦ ⟨⟨y, hEF y.property⟩, ?_, ?_⟩⟩
  · rw [intermediateFieldNormalizedTrace_apply]
    exact Subtype.ext (TauCeti.Algebra.normalizedTrace_eq_self_of_mem y.property)
  · rw [one_mul]
    exact le_rfl

/-- If the complete target field lies in the source field, the algebraic trace kernel is
dense in the completed kernel. -/
theorem denseRange_intermediateFieldNormalizedTraceKerToCompletion (hEF : E ≤ F) :
    DenseRange (intermediateFieldNormalizedTraceKerToCompletion E F htrace) := by
  -- Expose the completed trace in the implicit codomain kernel.
  change DenseRange ((intermediateFieldNormalizedTrace E F htrace).kerToCompletionOfEquiv
    (intermediateFieldNormalizedTraceKerEquiv E F htrace))
  exact ContinuousLinearMap.denseRange_kerToCompletionOfEquiv _ _
    (intermediateFieldNormalizedTrace_bounded_lifts E F htrace hEF)

/-- The completion of the algebraic trace kernel identifies isometrically with the kernel of
the completed normalized trace. -/
noncomputable def intermediateFieldNormalizedTraceKerCompletionEquiv (hEF : E ≤ F) :
    Completion (intermediateFieldNormalizedTraceKer E F) ≃ₗᵢ[K]
      (intermediateFieldNormalizedTraceCompletion E F htrace).ker :=
  (intermediateFieldNormalizedTrace E F htrace).kerCompletionEquiv
    (intermediateFieldNormalizedTraceKerEquiv E F htrace)
    (intermediateFieldNormalizedTrace_bounded_lifts E F htrace hEF)

/-- On algebraic elements the completion equivalence is the kernel inclusion. -/
@[simp]
theorem intermediateFieldNormalizedTraceKerCompletionEquiv_coe (hEF : E ≤ F)
    (x : intermediateFieldNormalizedTraceKer E F) :
    intermediateFieldNormalizedTraceKerCompletionEquiv E F htrace hEF x =
      intermediateFieldNormalizedTraceKerToCompletion E F htrace x :=
  ContinuousLinearMap.kerCompletionEquiv_coe _ _ _ _

/-- The bounded inverse of a continuous linear automorphism of the algebraic trace kernel
extends to such an inverse on the completed trace kernel, preserving the bound. -/
theorem exists_equiv_intermediateFieldNormalizedTraceCompletion_ker (hEF : E ≤ F)
    (e : intermediateFieldNormalizedTraceKer E F ≃L[K] intermediateFieldNormalizedTraceKer E F)
    (C : ℝ) (hinv : ∀ y, ‖e.symm y‖ ≤ C * ‖y‖) :
    ∃ e' : (intermediateFieldNormalizedTraceCompletion E F htrace).ker ≃L[K]
        (intermediateFieldNormalizedTraceCompletion E F htrace).ker,
      (∀ x, e' (intermediateFieldNormalizedTraceKerToCompletion E F htrace x) =
        intermediateFieldNormalizedTraceKerToCompletion E F htrace (e x)) ∧
      ∀ y, ‖e'.symm y‖ ≤ C * ‖y‖ := by
  let j := intermediateFieldNormalizedTraceKerCompletionEquiv E F htrace hEF
  let J := j.toContinuousLinearEquiv
  have hj (x : intermediateFieldNormalizedTraceKer E F) :
      J x = intermediateFieldNormalizedTraceKerToCompletion E F htrace x := by
    simpa only [J, LinearIsometryEquiv.coe_toContinuousLinearEquiv, j] using
      intermediateFieldNormalizedTraceKerCompletionEquiv_coe E F htrace hEF x
  refine ⟨(J.symm.trans e.completion).trans J, ?_, ?_⟩
  · intro x
    rw [← hj x, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.completion_apply_coe, hj]
  · intro y
    have h := e.norm_completion_symm_apply_le hinv (j.symm y)
    rw [LinearIsometryEquiv.norm_map] at h
    have hsymm : J.symm y = j.symm y :=
      congrFun (LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv j) y
    rw [← hsymm] at h
    simpa only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm, J,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using h

end Completion

end TauCeti
