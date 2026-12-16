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

Let `η : FreeGroup I →* Q` and `β : Q →* MulAut H`. A crossed cocycle for `β ∘ η` is
freely determined by its values on the generators: evaluation at the generators is an
equivalence between the crossed cocycles for `β ∘ η` and the families `I → H`. By
`TauCeti.CrossedCocycle.semidirectHomEquiv` this is the universal property of the free group
for the homomorphisms `FreeGroup I →* H ⋊[β] Q` lifting `η`. So the crossed cocycles on a free
group of rank `n`, with values in the points of a group scheme `Ĥ`, are the points of `Ĥ ^ n`.

## Main definitions

* `TauCeti.CrossedCocycle.ofFreeGroup`: the crossed cocycle with prescribed values on the
  generators.
* `TauCeti.CrossedCocycle.freeGroupEquiv`: crossed cocycles for `β ∘ η` on `FreeGroup I` are
  equivalent to families `I → H`, by evaluation at the generators.
-/

public section

open SemidirectProduct

namespace TauCeti.CrossedCocycle

variable {I H Q : Type*} [Group H] [Group Q] {β : Q →* MulAut H} {η : FreeGroup I →* Q}

/-- The crossed cocycle for `β ∘ η` on `FreeGroup I` with value `x i` on the generator `i`. -/
def ofFreeGroup (x : I → H) : CrossedCocycle (β.comp η) :=
  ofSemidirectHom (FreeGroup.lift fun i ↦ ⟨x i, η (FreeGroup.of i)⟩)
    (FreeGroup.ext_hom _ _ fun i ↦ by simp)

@[simp]
theorem ofFreeGroup_of (x : I → H) (i : I) :
    ofFreeGroup (β := β) (η := η) x (FreeGroup.of i) = x i := by
  simp [ofFreeGroup]

/-- **Crossed cocycles on a free group are free.** For `η : FreeGroup I →* Q` and
`β : Q →* MulAut H`, evaluation at the generators is an equivalence between the crossed cocycles
for `β ∘ η` and the families `I → H`. -/
def freeGroupEquiv : CrossedCocycle (β.comp η) ≃ (I → H) where
  toFun c i := c (FreeGroup.of i)
  invFun := ofFreeGroup
  left_inv c := toSemidirectHom_injective <| FreeGroup.ext_hom _ _ fun i ↦ by ext <;> simp
  right_inv x := funext (ofFreeGroup_of x)

@[simp]
theorem freeGroupEquiv_apply (c : CrossedCocycle (β.comp η)) (i : I) :
    freeGroupEquiv c i = c (FreeGroup.of i) :=
  (rfl)

@[simp]
theorem freeGroupEquiv_symm_apply (x : I → H) :
    (freeGroupEquiv (β := β) (η := η)).symm x = ofFreeGroup x :=
  (rfl)

/-- Two crossed cocycles on a free group agree if they agree on the generators. -/
theorem ext_freeGroup {c c' : CrossedCocycle (β.comp η)}
    (h : ∀ i, c (FreeGroup.of i) = c' (FreeGroup.of i)) : c = c' :=
  freeGroupEquiv.injective (funext h)

end TauCeti.CrossedCocycle
