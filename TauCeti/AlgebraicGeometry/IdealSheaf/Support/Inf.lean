/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# The support of an intersection of ideal sheaves

The closed subscheme `V(I ⊓ J)` is the union of `V(I)` and `V(J)`: its underlying closed set is the
union of theirs (`AlgebraicGeometry.Scheme.IdealSheafData.support_inf`). Mathlib has the same
statement for the product `I * J`, which defines a scheme structure on the same closed set that is
larger in general.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The support of `I ⊓ J` is the union of the supports of `I` and `J`. -/
@[simp]
theorem support_inf (I J : X.IdealSheafData) : (I ⊓ J).support = I.support ⊔ J.support := by
  refine le_antisymm ?_ (sup_le (support_antitone inf_le_left) (support_antitone inf_le_right))
  rw [← support_mul]
  exact support_antitone fun _ ↦ Ideal.mul_le_inf

/-- The points of `V(I ⊓ J)` are the points of `V(I)` and the points of `V(J)`. -/
theorem range_subschemeι_inf (I J : X.IdealSheafData) :
    Set.range (I ⊓ J).subschemeι = Set.range I.subschemeι ∪ Set.range J.subschemeι := by
  simp only [range_subschemeι, support_inf, TopologicalSpace.Closeds.coe_sup]

end AlgebraicGeometry.Scheme.IdealSheafData
