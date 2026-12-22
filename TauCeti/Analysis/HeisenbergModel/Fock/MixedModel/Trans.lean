/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel

/-!
# Composites of mixed Schrödinger–Fock models

Let `h₁` be a mixed model from the signs `ε'` to the signs `ε₁` along `p`, and `h₂` one from `ε₁` to
`ε` along `r`. Reading a vector first through `h₁` and then its values through `h₂` gives a mixed
model from `ε'` to `ε` along `p ⊕ r`: its value at `(a, b)` is `slice₂ b (slice₁ a v)`.

## Main definitions

* `TauCeti.Fock.MixedModel.trans`: the composite of two mixed models.

## References

The community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean) composes the isotropic splittings instead, in
`New.Exchange.lineTermSplitting` in `src/Lib/Weil/MixedModel/Slices.lean`, and takes the mixed model
of the composite splitting.
-/

public section
noncomputable section

open Complex Matrix

namespace TauCeti.Fock.MixedModel

variable {ι ι₁ ι' p r : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι'] [DecidableEq ι'] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  {ε' : ι' → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε : ι → ℤˣ}

/-- The **composite of two mixed models**: a vector is read as the function
`(a, b) ↦ slice₂ b (slice₁ a v)` on `ℂ^p × ℂ^r`. The directions of the second model are those of
`ℂ^{ι₁}`, embedded by the matrix `I` of the first. -/
def trans (h₁ : MixedModel p ε' ε₁) (h₂ : MixedModel r ε₁ ε) : MixedModel (p ⊕ r) ε' ε where
  L := fromCols h₁.L (h₁.I * h₂.L)
  K := fromCols h₁.K (h₁.I * h₂.K)
  I := h₁.I * h₂.I
  slice a := h₂.slice (a ∘ Sum.inr) ∘L h₁.slice (a ∘ Sum.inl)
  exists_decomp := by
    obtain ⟨A₁, W₁, B₁, h_one⟩ := h₁.exists_decomp
    obtain ⟨A₂, W₂, B₂, h_two⟩ := h₂.exists_decomp
    refine ⟨fromRows A₁ (A₂ * W₁), W₂ * W₁, fromRows B₁ (B₂ * W₁), fun y ↦ ?_⟩
    -- Expand `W₁ y` along the second model inside the expansion of `y` along the first.
    conv_rhs => rw [← h_one y, ← h_two (W₁ *ᵥ y)]
    simp only [fromCols_mulVec, fromRows_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      ← mulVec_mulVec, mulVec_add]
    abel
  slice_heisenbergRep a a' w b v := by
    have h_arg : fromCols h₁.L (h₁.I * h₂.L) *ᵥ a' + (h₁.I * h₂.I) *ᵥ w +
        fromCols h₁.K (h₁.I * h₂.K) *ᵥ b =
        h₁.L *ᵥ (a' ∘ Sum.inl) + h₁.I *ᵥ (h₂.L *ᵥ (a' ∘ Sum.inr) + h₂.I *ᵥ w +
          h₂.K *ᵥ (b ∘ Sum.inr)) + h₁.K *ᵥ (b ∘ Sum.inl) := by
      simp only [fromCols_mulVec, ← mulVec_mulVec, mulVec_add]
      abel
    -- The phase of a sum of coordinates is the product of the phases.
    have h_phase : heisenbergDatum (1 : p ⊕ r → ℤˣ) (2 • a + a') b =
        heisenbergDatum (1 : p → ℤˣ) (2 • (a ∘ Sum.inl) + a' ∘ Sum.inl) (b ∘ Sum.inl) *
          heisenbergDatum (1 : r → ℤˣ) (2 • (a ∘ Sum.inr) + a' ∘ Sum.inr) (b ∘ Sum.inr) := by
      simp only [heisenbergDatum_apply, signMatrix_one, one_mulVec, ← Complex.exp_add, dotProduct,
        Fintype.sum_sum_type, Pi.star_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
      congr 1
      ring
    rw [h_arg, ContinuousLinearMap.comp_apply, h₁.slice_heisenbergRep, map_smul,
      h₂.slice_heisenbergRep, smul_smul, h_phase]
    simp only [Pi.add_comp, ContinuousLinearMap.comp_apply]
  slice_vacuum a := by
    rw [ContinuousLinearMap.comp_apply, h₁.slice_vacuum, map_smul, h₂.slice_vacuum, smul_smul,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Function.comp_apply]
    ring

variable (h₁ : MixedModel p ε' ε₁) (h₂ : MixedModel r ε₁ ε)

@[simp]
theorem trans_L : (h₁.trans h₂).L = fromCols h₁.L (h₁.I * h₂.L) := (rfl)

@[simp]
theorem trans_K : (h₁.trans h₂).K = fromCols h₁.K (h₁.I * h₂.K) := (rfl)

@[simp]
theorem trans_I : (h₁.trans h₂).I = h₁.I * h₂.I := (rfl)

/-- The value of the composite at `(a, b)` is the value at `b` of the second model after the value
at `a` of the first. -/
@[simp]
theorem trans_slice (a : p ⊕ r → ℂ) :
    (h₁.trans h₂).slice a = h₂.slice (a ∘ Sum.inr) ∘L h₁.slice (a ∘ Sum.inl) := (rfl)

end TauCeti.Fock.MixedModel
