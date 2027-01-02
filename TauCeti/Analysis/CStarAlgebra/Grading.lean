/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Grading.Basic
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The even projection of a C⋆-algebra grading

The even projection is contractive, and positive for the star order.
-/

public section

namespace TauCeti.StarGrading

variable {E : Type*} [NonUnitalCStarAlgebra E] (γ : StarGrading E)

/-- The even projection of a grading is contractive. -/
theorem norm_evenPart_le (e : E) : ‖γ.evenPart e‖ ≤ ‖e‖ := by
  have h := norm_add_le e (γ e)
  have h' := StarAlgEquiv.norm_map γ e
  rw [evenPart_apply, norm_smul, norm_inv, RCLike.norm_ofNat]
  linarith

variable [PartialOrder E] [StarOrderedRing E]

/-- The even projection of a grading is positive. -/
theorem evenPart_nonneg {e : E} (he : 0 ≤ e) : 0 ≤ γ.evenPart e := by
  rw [evenPart_apply, ← coe_toStarAlgEquiv]
  have h : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  simpa [← Complex.coe_smul] using smul_nonneg h (add_nonneg he (map_nonneg γ.toStarAlgEquiv he))

end TauCeti.StarGrading
