/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Finite sequence spaces over a normed field

The canonical linear isometric equivalence between finite `lp` and `PiLp` spaces
works over any normed field. Mathlib's `lpPiLpₗᵢ` currently requires a nontrivially
normed field; here we bundle the same field-independent equivalence and norm identity.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
  (𝕜 : Type*) [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The canonical linear isometric equivalence between finite `lp` and `PiLp` spaces,
over an arbitrary normed field. -/
def lpPiLpₗᵢ : lp E p ≃ₗᵢ[𝕜] PiLp p E :=
  { AddEquiv.lpPiLp with
    map_smul' := fun _ _ ↦ rfl
    norm_map' := equiv_lpPiLp_norm }

/-- The finite sequence-space equivalence preserves the coordinate function. -/
@[simp] theorem coe_lpPiLpₗᵢ (x : lp E p) :
    WithLp.ofLp (lpPiLpₗᵢ E 𝕜 x) = ⇑x := (rfl)

/-- The inverse finite sequence-space equivalence preserves the coordinate function. -/
@[simp] theorem coe_lpPiLpₗᵢ_symm (x : PiLp p E) :
    ⇑((lpPiLpₗᵢ E 𝕜).symm x) = WithLp.ofLp x := (rfl)

end TauCeti
