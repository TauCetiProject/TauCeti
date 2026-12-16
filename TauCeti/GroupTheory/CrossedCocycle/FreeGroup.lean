/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Crossed cocycles on a free group

For an action `α : FreeGroup I →* MulAut H`, a crossed cocycle is a function `c` satisfying
`c (g * h) = c g * α g (c h)`. Every family of generator values extends uniquely to such
a cocycle by lifting the assignments to the semidirect product `H ⋊[α] FreeGroup I`.
This identifies the generator coordinates used to evaluate a crossed cocycle on a word.

## Main results

* `TauCeti.CrossedCocycle.ofFreeGroup`: extends a family of generator values to a crossed cocycle.
* `TauCeti.CrossedCocycle.ext_freeGroup`: generator values determine a crossed cocycle.
* `TauCeti.CrossedCocycle.freeGroupEquiv`: evaluation at the generators gives an equivalence.

## References

* `Representation.freeCocycleEquiv` is the linear model for this construction.
-/

public section

open SemidirectProduct

namespace TauCeti.CrossedCocycle

variable {I H : Type*} [Group H] {α : FreeGroup I →* MulAut H}

/-- The crossed cocycle for `α` with value `x i` on the generator indexed by `i`. -/
def ofFreeGroup (x : I → H) : CrossedCocycle α :=
  ofSemidirectHom (β := α) (η := MonoidHom.id _)
    (FreeGroup.lift fun i ↦ ⟨x i, FreeGroup.of i⟩)
    (FreeGroup.ext_hom _ _ fun i ↦ by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of,
        SemidirectProduct.rightHom_eq_right, MonoidHom.coe_id]; rfl)

/-- The extension takes the prescribed value on each generator. -/
@[simp]
theorem ofFreeGroup_of (x : I → H) (i : I) :
    ofFreeGroup (α := α) x (FreeGroup.of i) = x i := by
  rw [ofFreeGroup, ofSemidirectHom_apply (β := α) (η := MonoidHom.id (FreeGroup I)),
    FreeGroup.lift_apply_of]

/-- Two crossed cocycles on a free group are equal if they agree on the generators. -/
theorem ext_freeGroup {c c' : CrossedCocycle α}
    (h : ∀ i, c (FreeGroup.of i) = c' (FreeGroup.of i)) : c = c' := by
  apply toSemidirectHom_injective (β := α) (η := MonoidHom.id _)
  refine FreeGroup.ext_hom _ _ fun i ↦ SemidirectProduct.ext ?_ ?_
  · simpa only [left_toSemidirectHom] using h i
  · simp only [right_toSemidirectHom]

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
  funext i
  rw [freeGroupEquiv_apply, ofFreeGroup_of]

/-- Extending the generator values of a crossed cocycle recovers that cocycle. -/
@[simp]
theorem ofFreeGroup_freeGroupEquiv (c : CrossedCocycle α) :
    ofFreeGroup (freeGroupEquiv c) = c := by
  apply ext_freeGroup
  intro i
  rw [ofFreeGroup_of, freeGroupEquiv_apply]

end TauCeti.CrossedCocycle
