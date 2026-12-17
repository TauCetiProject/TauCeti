/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Crossed cocycles on a free group

For an action `α : G →* MulAut H`, a crossed cocycle is a function `c` satisfying
`c (g * h) = c g * α g (c h)`. For a free group, arbitrary generator values extend uniquely
to a crossed cocycle through the semidirect product `H ⋊[α] G`. This extension lets callers
evaluate the cocycle on a word from its generator values.

## Main results

* `TauCeti.CrossedCocycle.ofFreeGroup`: extends a family of generator values to a crossed cocycle.
* `TauCeti.CrossedCocycle.ext_freeGroup`: generator values determine a free-group crossed cocycle.
* `TauCeti.CrossedCocycle.freeGroupEquiv`: evaluation at the generators gives an equivalence.

## References

* `Representation.freeCocycleEquiv` is the linear model for this construction.
-/

public section

open SemidirectProduct

namespace TauCeti.CrossedCocycle

variable {H : Type*} [Group H] {I : Type*} {α : FreeGroup I →* MulAut H}

/-- The crossed cocycle for `α` with value `x i` on the generator indexed by `i`. -/
def ofFreeGroup (x : I → H) : CrossedCocycle α :=
  ofSemidirectHom (β := α) (η := MonoidHom.id _)
    (FreeGroup.lift fun i ↦ ⟨x i, FreeGroup.of i⟩)
    (FreeGroup.ext_hom _ _ fun i ↦ by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of,
        SemidirectProduct.rightHom_eq_right, MonoidHom.coe_id]
      rfl)

/-- The extension takes the prescribed value on each generator. -/
@[simp]
theorem ofFreeGroup_of (x : I → H) (i : I) :
    ofFreeGroup (α := α) x (FreeGroup.of i) = x i := by
  rw [ofFreeGroup, ofSemidirectHom_apply (β := α) (η := MonoidHom.id (FreeGroup I)),
    FreeGroup.lift_apply_of]

/-- Two crossed cocycles on a free group are equal if they agree on the generators. -/
theorem ext_freeGroup {c c' : CrossedCocycle α}
    (h : ∀ i, c (FreeGroup.of i) = c' (FreeGroup.of i)) : c = c' := by
  refine ext_of_closure_eq_top (FreeGroup.closure_range_of I) ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- Evaluation at the generators identifies crossed cocycles for `α` with families `I → H`. -/
def freeGroupEquiv : CrossedCocycle α ≃ (I → H) where
  toFun c i := c (FreeGroup.of i)
  invFun := ofFreeGroup
  left_inv c := ext_freeGroup (ofFreeGroup_of (α := α) fun i ↦ c (FreeGroup.of i))
  right_inv x := funext (ofFreeGroup_of (α := α) x)

/-- The forward equivalence evaluates the cocycle on a generator. -/
@[simp]
theorem freeGroupEquiv_apply (c : CrossedCocycle α) (i : I) :
    freeGroupEquiv c i = c (FreeGroup.of i) :=
  (rfl)

/-- The inverse equivalence extends the prescribed generator values. -/
@[simp]
theorem freeGroupEquiv_symm_apply (x : I → H) :
    (freeGroupEquiv (α := α)).symm x = ofFreeGroup x :=
  (rfl)

/-- Evaluating the extension on the generators recovers the original family. -/
@[simp]
theorem freeGroupEquiv_ofFreeGroup (x : I → H) :
    freeGroupEquiv (ofFreeGroup (α := α) x) = x := by
  rw [← freeGroupEquiv_symm_apply]
  exact Equiv.apply_symm_apply (freeGroupEquiv (α := α)) x

/-- Extending the generator values of a crossed cocycle recovers that cocycle. -/
@[simp]
theorem ofFreeGroup_freeGroupEquiv (c : CrossedCocycle α) :
    ofFreeGroup (freeGroupEquiv c) = c := by
  rw [← freeGroupEquiv_symm_apply]
  exact Equiv.symm_apply_apply freeGroupEquiv c

end TauCeti.CrossedCocycle
