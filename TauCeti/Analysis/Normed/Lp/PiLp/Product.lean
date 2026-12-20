/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Norms of finite arrays

The matching iterated finite sequence norm equals the norm on the product index type.
This is the product-index form of `LinearIsometryEquiv.piLpCurry`, and lets block
estimates use rows without choosing an enumeration of the whole array.
-/

public section

open scoped ENNReal

namespace PiLp

/-- Taking the finite `ℓᵖ` norm first along rows and then along columns is the same
as taking it on the product index type, for every `p ≥ 1`, including infinity. -/
@[simp]
theorem norm_toLp_prod {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ι × κ → E) :
    ‖WithLp.toLp p (fun i ↦ WithLp.toLp p (fun j ↦ x (i, j)))‖ =
      ‖WithLp.toLp p x‖ := by
  have h := (LinearIsometryEquiv.piLpCurry ℤ p (fun _ : ι ↦ fun _ : κ ↦ E)).norm_map
    (WithLp.toLp p (x ∘ Equiv.sigmaEquivProd ι κ))
  have hrow : Sigma.curry (x ∘ Equiv.sigmaEquivProd ι κ) = fun i j ↦ x (i, j) := by
    funext i j
    simp only [Sigma.curry, Function.comp_apply, Equiv.sigmaEquivProd_apply]
  simpa only [LinearIsometryEquiv.piLpCurry_apply, hrow, norm_toLp_comp_equiv] using h

end PiLp
