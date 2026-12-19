/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.NormalizedTrace.Basic

/-!
# Surjectivity on normalized trace kernels and their completions

Let `K` be a characteristic-zero field and `L/K` algebraic. Let `E`, `F` be intermediate fields
and `σ` a `K`-automorphism of `L` fixing `E` pointwise. If `F` is a union of finite-dimensional
invariant subfields, injectivity of `σ - 1` on the kernel of the normalized trace to `E` implies
surjectivity on that kernel. Indeed the restriction to each finite-dimensional kernel is an
injective endomorphism, hence surjective, by
`IntermediateField.exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_finite_cover`.

For normed fields, a uniform inverse bound and nonexpansion of `σ` give a continuous linear
equivalence of the algebraic trace kernel. When `E ≤ F`, `E` is complete and the normalized
trace is bounded on `F`, the kernel of the completed trace is isometrically the completion of
the algebraic kernel. A continuous linear equivalence of the algebraic kernel therefore extends
to one of the completed kernel, with the same bound on its inverse. This abstracts Tate's
invertibility argument for `γ - 1` on the trace-zero part of the cyclotomic tower.

## Main results

* `IntermediateField.exists_continuousLinearEquiv_normalizedTraceKer_sub`: the inverse bound gives
  a continuous linear equivalence of the algebraic trace kernel.
* `IntermediateField.normalizedTraceKerCompletionEquiv`: identification of the completed
  kernel.
* `IntermediateField.exists_continuousLinearEquiv_normalizedTraceCompletion_ker`:
  the continuous linear equivalence on the completed kernel with the same inverse bound.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.1, §3.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.3,
  Lemma 14.3.1 and Proposition 14.3.3.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Proposition 4.46.
-/

open UniformSpace

public section

namespace IntermediateField

section Normed

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  [CharZero K] [Algebra.IsAlgebraic K L]

/-- A uniform inverse estimate for the difference of a nonexpanding automorphism and the
identity on the trace kernel of a union of invariant finite-dimensional subfields gives a
continuous linear equivalence of the kernel, with the same bound on its inverse. -/
theorem exists_continuousLinearEquiv_normalizedTraceKer_sub {ι : Sort*}
    (E F : IntermediateField K L) (σ : L ≃ₐ[K] L) (hfix : ∀ a : E, σ (a : L) = a)
    (A : ι → IntermediateField K L) [∀ n, FiniteDimensional K (A n)]
    (hAF : ∀ n, A n ≤ F) (hcover : ∀ x ∈ F, ∃ n, x ∈ A n)
    (hA : ∀ n x, x ∈ A n → σ x ∈ A n) (hnorm : ∀ x, ‖σ x‖ ≤ ‖x‖) (C : ℝ)
    (hbound : ∀ x ∈ F, Algebra.normalizedTrace E L x = 0 → ‖x‖ ≤ C * ‖σ x - x‖) :
    ∃ e : E.normalizedTraceKer F ≃L[K] E.normalizedTraceKer F,
      (∀ x, (e x : L) = σ (x : L) - x) ∧ ∀ y, ‖e.symm y‖ ≤ C * ‖y‖ := by
  let X := E.normalizedTraceKer F
  have hF (x : L) (hx : x ∈ F) : σ x ∈ F := by
    obtain ⟨n, hn⟩ := hcover x hx
    exact hAF n (hA n x hn)
  let D : X →ₗ[K] X := E.normalizedTraceKerSub F σ hfix hF
  have hD (x : X) : (D x : L) = σ (x : L) - x :=
    E.coe_normalizedTraceKerSub_apply F σ hfix hF x
  have hlower (x : X) : ‖x‖ ≤ C * ‖D x‖ := by
    have hx := (E.mem_normalizedTraceKer F).mp x.property
    rw [← Submodule.norm_coe x, ← Submodule.norm_coe (D x), hD]
    exact hbound x hx.1 hx.2
  have hinj' (x : L) (hx : x ∈ F) (h0 : Algebra.normalizedTrace E L x = 0)
      (hzero : σ x - x = 0) : x = 0 := by
    simpa [hzero] using hbound x hx h0
  have hinj : Function.Injective D :=
    E.normalizedTraceKerSub_injective F σ hfix hF hinj'
  have hsur : Function.Surjective D := by
    intro x
    have hx := (E.mem_normalizedTraceKer F).mp x.property
    obtain ⟨y, hy, hy0, he⟩ :=
      E.exists_sub_eq_of_mem_of_normalizedTrace_eq_zero_of_finite_cover F σ hfix
        A hAF hcover hA hinj' hx.1 hx.2
    exact ⟨⟨y, (E.mem_normalizedTraceKer F).mpr ⟨hy, hy0⟩⟩,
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
  (htrace : ∃ R : ℝ, ∀ x : F, ‖Algebra.normalizedTrace E L (x : L)‖ ≤ R * ‖x‖)

variable [CompleteSpace E]

/-- The bounded inverse of a continuous linear automorphism of the algebraic trace kernel
extends to such an inverse on the completed trace kernel, preserving the bound. -/
theorem exists_continuousLinearEquiv_normalizedTraceCompletion_ker (hEF : E ≤ F)
    (e : E.normalizedTraceKer F ≃L[K] E.normalizedTraceKer F)
    (C : ℝ) (hinv : ∀ y, ‖e.symm y‖ ≤ C * ‖y‖) :
    ∃ e' : (E.normalizedTraceCompletion F htrace).ker ≃L[K]
        (E.normalizedTraceCompletion F htrace).ker,
      (∀ x, e' (E.normalizedTraceKerToCompletion F htrace x) =
        E.normalizedTraceKerToCompletion F htrace (e x)) ∧
      ∀ y, ‖e'.symm y‖ ≤ C * ‖y‖ := by
  let j := E.normalizedTraceKerCompletionEquiv F htrace hEF
  let J := j.toContinuousLinearEquiv
  have hj (x : E.normalizedTraceKer F) :
      J x = E.normalizedTraceKerToCompletion F htrace x := by
    simpa only [J, LinearIsometryEquiv.coe_toContinuousLinearEquiv, j] using
      E.normalizedTraceKerCompletionEquiv_coe F htrace hEF x
  refine ⟨(J.symm.trans e.completion).trans J, ?_, ?_⟩
  · intro x
    rw [← hj x, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.completion_apply_coe, hj]
  · intro y
    have hJ : ⇑J = ⇑j := LinearIsometryEquiv.coe_toContinuousLinearEquiv j
    have hJ_symm : ⇑J.symm = ⇑j.symm := LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv j
    rw [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_symm, hJ_symm, hJ, LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using e.norm_completion_symm_apply_le hinv (j.symm y)

end Completion

end IntermediateField
