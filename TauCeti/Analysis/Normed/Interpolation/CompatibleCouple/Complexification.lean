/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.Analysis.Normed.Module.Complexification

/-!
# Complexifying a real compatible couple

Complex interpolation of a compatible couple `(X₀, X₁)` of *real* normed spaces goes through a
compatible couple `(Y₀, Y₁)` of complex normed spaces with real-linear maps `J₀ : X₀ → Y₀`,
`J₁ : X₁ → Y₁` that agree on the intersection. This file provides the intersection-level API for
such data:

* `TauCeti.CompatibleCouple.interOfReal`: the induced real-linear map `X₀ ∩ X₁ → Y₀ ∩ Y₁`;
* `TauCeti.CompatibleCouple.complexify`: the canonical choice, the couple of complexifications
  `X₀_ℂ = X₀ ⊕ i X₀` and `X₁_ℂ` with their Taylor norms, inside the complexification of the real
  sum space `X₀ + X₁`. Its intersection consists of the pairs whose real parts and imaginary parts
  lie in `X₀ ∩ X₁` (`TauCeti.CompatibleCouple.mem_complexify_inter_iff`), and complexified real
  maps that agree on `X₀ ∩ X₁` agree on it
  (`TauCeti.CompatibleCouple.complexify_fstToSum_complexify_interFst`).

## References

* G. A. Muñoz, Y. Sarantopoulos, A. Tonge, *Complexifications of real Banach spaces,
  polynomials and multilinear maps*, Studia Math. 134 (1999), 1–33.
-/

public noncomputable section

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-! ### Real-linear maps into a complex couple -/

section InterOfReal

variable {C : CompatibleCouple ℝ X₀ X₁ V}
  {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace ℂ Y₁] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {D : CompatibleCouple ℂ Y₀ Y₁ W}
  (J₀ : X₀ →L[ℝ] Y₀) (J₁ : X₁ →L[ℝ] Y₁)
  (hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x)))

/-- Real-linear maps `J₀ : X₀ → Y₀`, `J₁ : X₁ → Y₁` from the endpoints of a real couple to those
of a complex couple, agreeing on the intersection, map `X₀ ∩ X₁` real-linearly into `Y₀ ∩ Y₁` by
`x ↦ (J₀ x, J₁ x)`. -/
def interOfReal : C.inter →L[ℝ] D.inter where
  toFun x := ⟨(J₀ (C.interFst x), J₁ (C.interSnd x)), D.mem_inter_iff.2 (hJ x)⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  cont := by fun_prop

@[simp]
theorem coe_interOfReal (x : C.inter) :
    (interOfReal J₀ J₁ hJ x : Y₀ × Y₁) = (J₀ (C.interFst x), J₁ (C.interSnd x)) :=
  -- the pair defining `interOfReal J₀ J₁ hJ x`
  (rfl)

theorem interFst_interOfReal (x : C.inter) :
    D.interFst (interOfReal J₀ J₁ hJ x) = J₀ (C.interFst x) := by
  rw [interFst_apply, coe_interOfReal]

theorem interSnd_interOfReal (x : C.inter) :
    D.interSnd (interOfReal J₀ J₁ hJ x) = J₁ (C.interSnd x) := by
  rw [interSnd_apply, coe_interOfReal]

end InterOfReal

/-! ### The Taylor complexification -/

section Complexify

variable [ContinuousAdd V] (C : CompatibleCouple ℝ X₀ X₁ V)

/-- The complexification of a real couple `(X₀, X₁)`: the couple of complexifications
`X₀_ℂ = X₀ ⊕ i X₀` and `X₁_ℂ`, with their Taylor norms, in the complexification of the sum space
`X₀ + X₁`. -/
def complexify : CompatibleCouple ℂ (Complexification X₀) (Complexification X₁)
    (Complexification C.SumSpace) where
  embed₀ := C.fstToSum.complexify
  embed₁ := C.sndToSum.complexify
  embed₀_injective := C.fstToSum.injective_complexify_iff.2 C.fstToSum_injective
  embed₁_injective := C.sndToSum.injective_complexify_iff.2 C.sndToSum_injective

@[simp]
theorem complexify_embed₀ : C.complexify.embed₀ = C.fstToSum.complexify :=
  (rfl)

@[simp]
theorem complexify_embed₁ : C.complexify.embed₁ = C.sndToSum.complexify :=
  (rfl)

variable {C}

/-- A pair of elements of `X₀_ℂ` and `X₁_ℂ` lies in the intersection of the complexified couple
exactly when the pairs of their real parts and of their imaginary parts lie in `X₀ ∩ X₁`. -/
theorem mem_complexify_inter_iff {z : Complexification X₀ × Complexification X₁} :
    z ∈ C.complexify.inter ↔ (z.1.re, z.2.re) ∈ C.inter ∧ (z.1.im, z.2.im) ∈ C.inter := by
  simp only [mem_inter_iff, complexify_embed₀, complexify_embed₁, Complexification.ext_iff,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    fstToSum_eq_sndToSum_iff]

/-- The real embeddings `X₀ → X₀_ℂ` and `X₁ → X₁_ℂ` agree on `X₀ ∩ X₁`. -/
theorem complexify_embed₀_ofRealLI_interFst (x : C.inter) :
    C.complexify.embed₀ ((Complexification.ofRealLI X₀).toContinuousLinearMap (C.interFst x)) =
      C.complexify.embed₁
        ((Complexification.ofRealLI X₁).toContinuousLinearMap (C.interSnd x)) := by
  simpa using congrArg Complexification.ofReal (C.fstToSum_interFst x)

variable {X₀' X₁' V' : Type*} [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀']
  [NormedAddCommGroup X₁'] [NormedSpace ℝ X₁'] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
  [ContinuousAdd V'] {C' : CompatibleCouple ℝ X₀' X₁' V'}
  (T₀ : X₀ →L[ℝ] X₀') (T₁ : X₁ →L[ℝ] X₁')
  (hT : ∀ x : C.inter, C'.embed₀ (T₀ (C.interFst x)) = C'.embed₁ (T₁ (C.interSnd x)))

include hT in
/-- Complexified real maps that agree on `X₀ ∩ X₁` agree on the intersection of the complexified
couple. -/
theorem complexify_fstToSum_complexify_interFst (y : C.complexify.inter) :
    C'.complexify.fstToSum (T₀.complexify (C.complexify.interFst y)) =
      C'.complexify.sndToSum (T₁.complexify (C.complexify.interSnd y)) := by
  -- the real and imaginary parts of `y` are elements of `X₀ ∩ X₁`
  obtain ⟨hre, him⟩ := mem_complexify_inter_iff.1 y.property
  rw [fstToSum_eq_sndToSum_iff, complexify_embed₀, complexify_embed₁, interFst_apply,
    interSnd_apply, Complexification.ext_iff]
  simp only [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    fstToSum_eq_sndToSum_iff]
  constructor
  · simpa only [interFst_apply, interSnd_apply] using hT ⟨_, hre⟩
  · simpa only [interFst_apply, interSnd_apply] using hT ⟨_, him⟩

end Complexify

end TauCeti.CompatibleCouple
