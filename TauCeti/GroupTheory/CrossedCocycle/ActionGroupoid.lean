/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import Mathlib.Algebra.Group.Action.TransferInstance

/-!
# Action groupoids of crossed cocycles and lifts

Let `η : Γ →* Q` be a homomorphism from a monoid to a group, and let the group `Q`
act on a group `H` via `β : Q →* MulAut H`. A lift of `η` is a homomorphism
`Γ →* H ⋊[β] Q` whose projection is `η`. Conjugation by the image of `h : H` identifies
lifts, and gauge by `h` identifies crossed cocycles for the pulled-back action `β.comp η`.
The equivalence between lifts and crossed cocycles induces an equivalence of these action
groupoids, carrying each arrow to the arrow with the same label. In particular this retains the
stabilizer groups of the points, as needed for the classical framed parameter presentation.
When `H` is the group of points of an affine group over a classical algebra, this describes the
groupoid of framed lifts and changes of frame over that algebra.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.1, p. 281.
* X. Zhu, *Coherent sheaves on the stack of Langlands parameters*, Section 3.1.
-/

public section

open CategoryTheory CategoryTheory.ActionCategory SemidirectProduct

namespace TauCeti.CrossedCocycle

variable {Γ Q H : Type*} [Monoid Γ] [Group Q] [Group H]
  {β : Q →* MulAut H} {η : Γ →* Q}

/-- Conjugation by `H` on homomorphisms lifting the fixed projection, transported from the
crossed-cocycle action. -/
instance instMulActionSemidirectLift :
    MulAction H {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} :=
  (semidirectHomEquiv (β := β) (η := η)).symm.mulAction H

/-- The gauge action on crossed cocycles is equivariant for the action on lifts. -/
@[simp]
theorem semidirectHomEquiv_smul (h : H) (c : CrossedCocycle (β.comp η)) :
    semidirectHomEquiv (h • c) = h • semidirectHomEquiv c := by
  simp [Equiv.smul_def]

/-- The action on a lift by a point of `H` is conjugation by its left inclusion. -/
@[simp]
theorem semidirectLift_smul_apply (h : H)
    (s : {s : Γ →* H ⋊[β] Q // rightHom.comp s = η}) (γ : Γ) :
    (h • s).val γ = inl h * s.val γ * (inl h)⁻¹ := by
  obtain ⟨c, rfl⟩ := semidirectHomEquiv.surjective s
  rw [← semidirectHomEquiv_smul]
  simpa only [coe_semidirectHomEquiv_apply] using toSemidirectHom_smul h c γ

/-- The existing equivalence from crossed cocycles to lifts as an equivariant map. -/
def semidirectHomEquivariant :
    CrossedCocycle (β.comp η) →[H] {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} where
  toFun := semidirectHomEquiv
  map_smul' := semidirectHomEquiv_smul

/-- The equivariant map has the same value as the underlying equivalence. -/
@[simp]
theorem semidirectHomEquivariant_apply (c : CrossedCocycle (β.comp η)) :
    semidirectHomEquivariant c = semidirectHomEquiv c := (rfl)

/-- Taking the first coordinate of the lift is the inverse equivariant map. -/
def semidirectHomEquivariantInv :
    {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} →[H] CrossedCocycle (β.comp η) where
  toFun := semidirectHomEquiv.symm
  map_smul' h s := by
    apply semidirectHomEquiv.injective
    rw [Equiv.apply_symm_apply, semidirectHomEquiv_smul, Equiv.apply_symm_apply]
    rfl

/-- The inverse equivariant map has the same value as the inverse equivalence. -/
@[simp]
theorem semidirectHomEquivariantInv_apply
    (s : {s : Γ →* H ⋊[β] Q // rightHom.comp s = η}) :
    semidirectHomEquivariantInv s = semidirectHomEquiv.symm s := (rfl)

/-- Crossed cocycles with gauge arrows and lifts with conjugation arrows form equivalent
action groupoids. -/
def semidirectHomActionEquivalence :
    ActionCategory H (CrossedCocycle (β.comp η)) ≌
      ActionCategory H {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} :=
  mapEquivalence semidirectHomEquivariant semidirectHomEquivariantInv
    (fun c ↦ semidirectHomEquiv.symm_apply_apply c)
    (fun s ↦ semidirectHomEquiv.apply_symm_apply s)

/-- The equivalence sends objects to lifts, keeping their gauge labels. -/
@[simp]
theorem semidirectHomActionEquivalence_functor :
    (semidirectHomActionEquivalence (β := β) (η := η)).functor =
      ActionCategory.map (MonoidHom.id H) semidirectHomEquivariant := by
  unfold semidirectHomActionEquivalence
  exact ActionCategory.mapEquivalence_functor _ _ _ _

/-- The inverse functor takes the first coordinate and also keeps arrow labels. -/
@[simp]
theorem semidirectHomActionEquivalence_inverse :
    (semidirectHomActionEquivalence (β := β) (η := η)).inverse =
      ActionCategory.map (MonoidHom.id H) semidirectHomEquivariantInv := by
  unfold semidirectHomActionEquivalence
  exact ActionCategory.mapEquivalence_inverse _ _ _ _

/-- On objects the forward functor is the lift corresponding to the crossed cocycle. -/
theorem semidirectHomActionEquivalence_obj (c : CrossedCocycle (β.comp η)) :
    (semidirectHomActionEquivalence.functor.obj (objEquiv H _ c)).back =
      semidirectHomEquiv c := by
  rw [semidirectHomActionEquivalence_functor, ActionCategory.back_map_obj]
  rfl

/-- On objects the inverse functor is the crossed cocycle of the lift. -/
theorem semidirectHomActionEquivalence_inverse_obj
    (s : {s : Γ →* H ⋊[β] Q // rightHom.comp s = η}) :
    (semidirectHomActionEquivalence.inverse.obj (objEquiv H _ s)).back =
      semidirectHomEquiv.symm s := by
  rw [semidirectHomActionEquivalence_inverse, ActionCategory.back_map_obj]
  rfl

/-- An arrow labelled `h` is sent to the arrow labelled by the same `h`. -/
@[simp]
theorem semidirectHomActionEquivalence_map_hom
    {a b : ActionCategory H (CrossedCocycle (β.comp η))} (f : a ⟶ b) :
    (semidirectHomActionEquivalence.functor.map f).hom = f.hom := by
  rw [semidirectHomActionEquivalence_functor, ActionCategory.map_map_hom]
  rfl

/-- The inverse functor also preserves labels. -/
@[simp]
theorem semidirectHomActionEquivalence_inverse_map_hom
    {a b : ActionCategory H {s : Γ →* H ⋊[β] Q // rightHom.comp s = η}} (f : a ⟶ b) :
    (semidirectHomActionEquivalence.inverse.map f).hom = f.hom := by
  rw [semidirectHomActionEquivalence_inverse, ActionCategory.map_map_hom]
  rfl

/-- The lift construction commutes with equivariant change of coefficient groups. In particular,
this applies to a homomorphism of groups of points induced by a change of value algebra. -/
theorem toSemidirectHom_map {H' : Type*} [Group H'] {β' : Q →* MulAut H'}
    (f : H →* H') (hf : ∀ q h, f (β q h) = β' q (f h))
    (c : CrossedCocycle (β.comp η)) :
    (c.map f (fun γ h ↦ hf (η γ) h)).toSemidirectHom =
      (SemidirectProduct.map f (MonoidHom.id Q)
        (fun q ↦ MonoidHom.ext (hf q))).comp c.toSemidirectHom := by
  ext γ <;> simp
end TauCeti.CrossedCocycle
