/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# The corona extension

The canonical copy of a C⋆-algebra `A` in its multiplier algebra is a closed two-sided ideal.
The quotient by this ideal is the corona algebra. The exactness statement uses `A` itself as
the kernel, so it applies directly to maps into `A` implemented by multipliers.
-/

public section

open scoped MultiplierAlgebra

namespace DoubleCentralizer

/-- The canonical ideal of a complete regular normed algebra is closed. -/
instance isClosed_coeTwoSidedIdeal (𝕜 A : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A]
    [FaithfulSMul Aᵐᵒᵖ A] [FaithfulSMul A A] [RegularNormedAlgebra 𝕜 A] [CompleteSpace A] :
    IsClosed (coeTwoSidedIdeal 𝕜 A : Set 𝓜(𝕜, A)) := by
  rw [coe_coeTwoSidedIdeal]
  exact isometry_coe.isClosedEmbedding.isClosed_range

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The canonical inclusion and the quotient onto the corona algebra are exact. -/
theorem exact_coeHom_mkStarAlgHom :
    Function.Exact (coeHom (𝕜 := ℂ) (A := A))
      (TwoSidedIdeal.Quotient.mkStarAlgHom (coeTwoSidedIdeal ℂ A)) := fun m ↦ by
  rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
    mem_coeTwoSidedIdeal]
  simp only [Set.mem_range, coeHom_apply]

end DoubleCentralizer
