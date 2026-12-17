/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range

import TauCeti.GroupTheory.Coset.Fiber

/-!
# Fibers of linear maps

An inhabited fiber of a linear map is a translate of its kernel. This file records the exact
criterion for a realizable target to have a unique preimage.

## Main results

* `LinearMap.existsUnique_preimage_iff_ker_eq_bot`: a realizable target has a unique preimage
  exactly when the kernel is trivial.
-/

public section

namespace LinearMap

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- A target in the range of a linear map has a unique preimage exactly when the kernel is
trivial. The range hypothesis supplies existence; no surjectivity assumption is required. -/
theorem existsUnique_preimage_iff_ker_eq_bot (f : M →ₗ[R] N) {y : N}
    (hy : y ∈ LinearMap.range f) : (∃! x, f x = y) ↔ LinearMap.ker f = ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hy
  constructor
  · intro h
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hFiber : Subsingleton {x : M // f x = y} :=
      ⟨fun a b ↦ Subtype.ext (h.unique a.property b.property)⟩
    have hKer : Subsingleton f.toAddMonoidHom.ker :=
      (f.toAddMonoidHom.subtypeFiberEquivKer hx₀).subsingleton_congr.mp hFiber
    exact congrArg Subtype.val
      (@Subsingleton.elim f.toAddMonoidHom.ker hKer ⟨x, hx⟩ 0)
  · intro hker
    have hKer : Subsingleton f.toAddMonoidHom.ker := ⟨fun a b ↦ by
      apply Subtype.ext
      have ha : (a : M) = 0 := LinearMap.ker_eq_bot'.mp hker a a.property
      have hb : (b : M) = 0 := LinearMap.ker_eq_bot'.mp hker b b.property
      exact ha.trans hb.symm⟩
    have hFiber : Subsingleton {x : M // f x = y} :=
      (f.toAddMonoidHom.subtypeFiberEquivKer hx₀).subsingleton_congr.mpr hKer
    refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
    exact congrArg Subtype.val
      (@Subsingleton.elim {x : M // f x = y} hFiber ⟨x, hx⟩ ⟨x₀, hx₀⟩)

end LinearMap

end
