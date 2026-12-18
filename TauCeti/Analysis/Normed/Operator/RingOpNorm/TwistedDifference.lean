/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RingOpNorm.Banach

/-!
# Small scalar twists of ultrametric difference operators

For Tate's cyclotomic Banach calculation, the difference between a generator and the identity
has a bounded inverse on the normalized-trace kernel. A sufficiently small scalar twist of
the generator preserves this invertibility. In an ultrametric space the correcting Neumann
operator is an isometry, so the inverse has exactly the same pointwise norm as the original
inverse.

The first lemma gives the general perturbation criterion, and the second applies it to
`a • g - 1` when `g - 1` has a bounded inverse and `a` is close enough to one.
-/

public section

namespace ContinuousLinearEquiv

open scoped TauCeti.RingOpNorm

variable {R E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [IsUltrametricDist E]

section Ring

variable [SeminormedRing R] [TauCeti.NormedRing.IsTate R]
  [Module R E] [IsBoundedSMul R E]

/-- A perturbation whose composite with the original inverse has norm less than one
is invertible, with the pointwise norm of its inverse unchanged. -/
theorem exists_equiv_add_and_norm_symm_apply_eq_of_norm_symm_apply_le
    (e : E ≃L[R] E) (r : E →L[R] E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (h : ∀ x, ‖e.symm (r x)‖ ≤ δ * ‖x‖) :
    ∃ f : E ≃L[R] E, (∀ x, f x = e x + r x) ∧
      ∀ y, ‖f.symm y‖ = ‖e.symm y‖ := by
  let t : E →L[R] E := -(e.symm.toContinuousLinearMap.comp r)
  have ht : ‖t‖ < 1 := (ContinuousLinearMap.ringOpNorm_le_bound t hδ
    (fun x ↦ by simpa [t] using h x)).trans_lt hδ'
  let u := ContinuousLinearMap.oneSub t ht
  refine ⟨u.trans e, ?_, ?_⟩
  · intro x
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearMap.oneSub_apply, map_sub]
    simp [t]
  · intro y
    rw [ContinuousLinearEquiv.symm_trans_apply]
    exact ContinuousLinearMap.norm_oneSub_symm_apply t ht _

end Ring

section CommRing

variable [SeminormedCommRing R] [TauCeti.NormedRing.IsTate R]
  [Module R E] [IsBoundedSMul R E]

/-- If the difference of a contraction and the identity has inverse bound `C`, a scalar
twist with `C * ‖a - 1‖ < 1` is again invertible with the same inverse bound. -/
theorem exists_equiv_smul_sub_and_norm_symm_apply_eq_of_norm_symm_apply_le
    (e : E ≃L[R] E) (g : E →L[R] E)
    (he : ∀ x, e x = g x - x) (hg : ∀ x, ‖g x‖ ≤ ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ y, ‖e.symm y‖ ≤ C * ‖y‖)
    (a : R) (ha : C * ‖a - 1‖ < 1) :
    ∃ f : E ≃L[R] E, (∀ x, f x = a • g x - x) ∧
      (∀ y, ‖f.symm y‖ = ‖e.symm y‖) ∧
      ∀ y, ‖f.symm y‖ ≤ C * ‖y‖ := by
  let r : E →L[R] E := (a - 1) • g
  have hr (x : E) : ‖e.symm (r x)‖ ≤ (C * ‖a - 1‖) * ‖x‖ := by
    calc
      ‖e.symm (r x)‖ ≤ C * ‖r x‖ := hbound _
      _ ≤ C * (‖a - 1‖ * ‖g x‖) :=
        mul_le_mul_of_nonneg_left (norm_smul_le _ _) hC
      _ ≤ C * (‖a - 1‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _)) hC
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨f, hf, hn⟩ := e.exists_equiv_add_and_norm_symm_apply_eq_of_norm_symm_apply_le r
    (mul_nonneg hC (norm_nonneg _)) ha hr
  refine ⟨f, ?_, hn, fun y ↦ (hn y).le.trans (hbound y)⟩
  intro x
  rw [hf, he, ← ContinuousLinearMap.coe_coe r]
  simp only [r, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe]
  rw [sub_smul, one_smul]
  abel

end CommRing

end ContinuousLinearEquiv
