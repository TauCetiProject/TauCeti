/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
public import TauCeti.Algebra.Lie.Centralizer
import TauCeti.Algebra.Lie.BaseChange.MaxTrivSubmodule

/-!
# Extension of scalars of the centralizer of a Lie subalgebra

For a flat extension of scalars `R → A` and a Lie subalgebra `H` that is finitely generated as a
module, the extension of scalars of the centralizer of `H` is the centralizer of the extension of
scalars of `H`. This is the comparison of invariants
`LieModule.mem_baseChange_maxTrivSubmodule_iff` for the action of `H` on `L`.

## Main results

* `LieSubalgebra.mem_baseChange_centralizer_iff`: the extension of the centralizer of `H` consists
  of the elements that commute with every `1 ⊗ y`, for `y ∈ H`.
* `LieSubalgebra.baseChange_centralizer`: the centralizer commutes with extension of scalars.
-/

public section

open scoped TensorProduct

namespace LieSubalgebra

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]
  [Module.Flat R A] {H : LieSubalgebra R L} [Module.Finite R H]

/-- **The extension of a centralizer, elementwise.** Over a flat coefficient algebra, and for a
finitely generated Lie subalgebra `H`, an element of `A ⊗ L` lies in the extension of the
centralizer of `H` exactly when it commutes with every `1 ⊗ y` for `y ∈ H`. -/
theorem mem_baseChange_centralizer_iff {x : A ⊗[R] L} :
    x ∈ H.centralizer.baseChange A ↔ ∀ y ∈ H, ⁅(1 : A) ⊗ₜ[R] y, x⁆ = 0 := by
  have h (y : H) : ⁅(1 : A) ⊗ₜ[R] y, x⁆ = ⁅(1 : A) ⊗ₜ[R] (y : L), x⁆ := by
    rw [← LieModule.toEnd_apply_apply A (A ⊗[R] H) (A ⊗[R] L),
      ← LieModule.toEnd_apply_apply A (A ⊗[R] L) (A ⊗[R] L),
      LieModule.toEnd_baseChange, LieModule.toEnd_baseChange, toEnd_eq]
  rw [mem_baseChange_iff, toSubmodule_centralizer]
  refine LieModule.mem_baseChange_maxTrivSubmodule_iff.trans ?_
  rw [Subtype.forall]
  exact forall₂_congr fun y hy ↦ by rw [h ⟨y, hy⟩]

variable (A H) in
/-- **The centralizer commutes with flat extension of scalars**, for a finitely generated Lie
subalgebra. -/
theorem baseChange_centralizer :
    H.centralizer.baseChange A = (H.baseChange A).centralizer := by
  ext x
  rw [mem_baseChange_centralizer_iff, mem_centralizer_iff]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ h _ (tmul_mem_baseChange 1 hy)⟩
  rw [mem_baseChange_iff, Submodule.baseChange_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    exact h y hy
  | zero => exact zero_lie x
  | add y z _ _ hy hz => rw [add_lie, hy, hz, add_zero]
  | smul a y _ hy => rw [smul_lie, hy, smul_zero]

end LieSubalgebra
