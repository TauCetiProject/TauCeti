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
evaluate the cocycle on a word from its generator values. The generator values also describe
the pullback along a homomorphism from a free group, the gauge action and the change of
coefficients.

## Main results

* `TauCeti.CrossedCocycle.ofFreeGroup`: extends a family of generator values to a crossed cocycle.
* `TauCeti.CrossedCocycle.ext_freeGroup`: generator values determine a free-group crossed cocycle.
* `TauCeti.CrossedCocycle.apply_eq_apply_of_freeGroup`: the same for cocycles for two actions that
  are equal but not syntactically equal.
* `TauCeti.CrossedCocycle.toSemidirectHom_ofFreeGroup`: the lift of the extension to a semidirect
  product is the homomorphism with the given values on the generators.
* `TauCeti.CrossedCocycle.freeGroupEquiv`: evaluation at the generators gives an equivalence.
* `TauCeti.CrossedCocycle.comap_eq_ofFreeGroup`: the pullback along a homomorphism from a free group
  is the extension of its generator values.
* `TauCeti.CrossedCocycle.smul_ofFreeGroup`: gauge acts on the extension by acting on the
  generator values.
* `TauCeti.CrossedCocycle.ofFreeGroup_comp`: the extension commutes with a change of
  coefficients.

## References

* `Representation.freeCocycleEquiv` is the linear model for this construction.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3.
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

/-- Let `x` be a tuple in `H ⋊[β] Q` whose components in `Q` are the values of `η` on the
generators. The lift to `H ⋊[β] Q` of the crossed cocycle with the components of `x` in `H` as
generator values is the homomorphism with the values `x`. -/
theorem toSemidirectHom_ofFreeGroup {Q : Type*} [Group Q] {β : Q →* MulAut H} {η : FreeGroup I →* Q}
    (x : I → H ⋊[β] Q) (hx : ∀ i, (x i).right = η (FreeGroup.of i)) :
    (ofFreeGroup (α := β.comp η) fun i ↦ (x i).left).toSemidirectHom = FreeGroup.lift x :=
  FreeGroup.ext_hom _ _ fun i ↦ SemidirectProduct.ext (by simp) (by simp [hx])

/-- Two crossed cocycles on a free group are equal if they agree on the generators. -/
theorem ext_freeGroup {c c' : CrossedCocycle α}
    (h : ∀ i, c (FreeGroup.of i) = c' (FreeGroup.of i)) : c = c' := by
  refine ext_of_closure_eq_top (FreeGroup.closure_range_of I) ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- Two crossed cocycles of a free group for equal actions take the same values if they agree on the
generators. The actions need not be syntactically equal, as for the actions of two free groups
through their homomorphisms to a group related by a homomorphism of free groups. -/
theorem apply_eq_apply_of_freeGroup {α' : FreeGroup I →* MulAut H} (h : α = α')
    {c : CrossedCocycle α} {c' : CrossedCocycle α'}
    (hc : ∀ i, c (FreeGroup.of i) = c' (FreeGroup.of i)) (w : FreeGroup I) : c w = c' w := by
  subst h
  rw [ext_freeGroup hc]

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

/-! ### Pullback along a homomorphism from a free group -/

section Comap

variable {G J : Type*} [Group G] {β : G →* MulAut H}

/-- The pullback of a crossed cocycle along a homomorphism `v` from a free group is the extension of
the values of the cocycle on the images of the generators. -/
theorem comap_eq_ofFreeGroup (c : CrossedCocycle β) (v : FreeGroup J →* G) :
    c.comap v = ofFreeGroup fun j ↦ c (v (FreeGroup.of j)) :=
  ext_freeGroup fun j ↦ by simp

/-- Two crossed cocycles have the same pullback to the free group of a family of elements if and
only if they agree on this family. -/
theorem comap_lift_eq_comap_lift_iff {c c' : CrossedCocycle β} {s : J → G} :
    c.comap (FreeGroup.lift s) = c'.comap (FreeGroup.lift s) ↔ ∀ j, c (s j) = c' (s j) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ext_freeGroup fun j ↦ by simpa using h j⟩
  simpa using DFunLike.congr_fun h (FreeGroup.of j)

end Comap

/-! ### Gauge -/

/-- Gauge by `h` sends the extension of the generator values `x` to the extension of the
generator values `i ↦ h * x i * (α (of i) h)⁻¹`. -/
theorem smul_ofFreeGroup (h : H) (x : I → H) :
    h • ofFreeGroup (α := α) x = ofFreeGroup fun i ↦ h * x i * (α (FreeGroup.of i) h)⁻¹ :=
  ext_freeGroup fun i ↦ by simp

/-! ### Change of coefficients -/

section Map

variable {H' : Type*} [Group H'] {α' : FreeGroup I →* MulAut H'}
  (f : H →* H') (hf : ∀ g x, f (α g x) = α' g (f x))

/-- Extending the images under `f` of generator values is the change of coefficients of the
extension. -/
theorem ofFreeGroup_comp (x : I → H) :
    ofFreeGroup (α := α') (f ∘ x) = (ofFreeGroup (α := α) x).map f hf :=
  ext_freeGroup fun i ↦ by simp

end Map

end TauCeti.CrossedCocycle
