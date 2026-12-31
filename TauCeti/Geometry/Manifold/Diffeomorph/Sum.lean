/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms of disjoint unions

`Diffeomorph.sumSumSumComm` exchanges the two middle summands of a fourfold disjoint union. It is
the smooth version of `Homeomorph.sumSumSumComm`, and complements Mathlib's `Diffeomorph.sumComm`
and `Diffeomorph.sumAssoc`.

## References

* M. Rothgang proposes the same diffeomorphism for Mathlib, for the same purpose, in
  https://github.com/leanprover-community/mathlib4/pull/35342.
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (k : WithTop ℕ∞) (A B C D : Type*) [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace D] [ChartedSpace H D]

/-- Exchange of the two middle summands of a fourfold disjoint union, as a diffeomorphism. -/
def sumSumSumComm : ((A ⊕ B) ⊕ (C ⊕ D)) ≃ₘ^k⟮I, I⟯ ((A ⊕ C) ⊕ (B ⊕ D)) where
  toEquiv := Equiv.sumSumSumComm A B C D
  contMDiff_toFun := ((ContMDiff.inl.sumMap .inl).sumElim (ContMDiff.inr.sumMap .inr)).congr
    (by rintro ((_ | _) | (_ | _)) <;> rfl)
  contMDiff_invFun := ((ContMDiff.inl.sumMap .inl).sumElim (ContMDiff.inr.sumMap .inr)).congr
    (by rintro ((_ | _) | (_ | _)) <;> rfl)

@[simp]
theorem coe_sumSumSumComm : ⇑(sumSumSumComm I k A B C D) = Equiv.sumSumSumComm A B C D := (rfl)

@[simp]
theorem sumSumSumComm_symm : (sumSumSumComm I k A B C D).symm = sumSumSumComm I k A C B D :=
  (rfl)

end Diffeomorph
