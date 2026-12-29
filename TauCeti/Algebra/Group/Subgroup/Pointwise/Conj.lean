/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Recognizing a conjugate of a subgroup

`Subgroup.map_conj_eq_iff`: the conjugate `k P k⁻¹` of a subgroup `P`, written as the image of `P`
under `MulAut.conj k`, is `Q` exactly when `k g k⁻¹ ∈ Q ↔ g ∈ P` for every `g`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- `k P k⁻¹ = Q` exactly when conjugation by `k` carries the elements of `P`, and no others,
into `Q`. -/
theorem map_conj_eq_iff {P Q : Subgroup G} {k : G} :
    P.map (MulAut.conj k).toMonoidHom = Q ↔ ∀ g, k * g * k⁻¹ ∈ Q ↔ g ∈ P := by
  constructor
  · rintro rfl g
    simp
  · intro h
    ext x
    rw [mem_map_equiv, MulAut.conj_symm_apply, ← h]
    simp [mul_assoc]

end Subgroup
