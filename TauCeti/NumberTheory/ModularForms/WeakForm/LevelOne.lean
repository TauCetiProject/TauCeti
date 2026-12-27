/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# The modular invariant as a weak form

`j` is a scalar weak form of weight zero on the full modular group. The existing
`IsWeakForm.aeval` then gives every polynomial in `j` as a weak form of weight zero.
-/

public section

open scoped Manifold MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti

/-- The modular invariant `j` is a weak form of weight zero on the full modular group. -/
theorem isWeakForm_j : IsWeakForm ⊤ 0 ModularForm.j := by
  have hslash (g : SL(2, ℤ)) : ModularForm.j ∣[(0 : ℤ)] g = ModularForm.j := by
    rw [ModularForm.SL_slash_zero]
    funext τ
    exact ModularForm.j_smul_SL2Z g τ
  refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨ModularForm.j_mdifferentiable, fun g _ ↦ hslash g, fun g ↦ ⟨1, one_pos, ?_, ?_⟩⟩
  · rw [hslash, Nat.cast_one]
    exact ModularForm.periodic_j_comp_ofComplex
  · rw [hslash, Nat.cast_one]
    exact ModularForm.meromorphicAt_cuspFunction_j

end TauCeti
