/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Action groupoids of crossed cocycles and lifts

Let `η : Γ →* Q` be a homomorphism from a monoid to a group, and let the group `Q`
act on a group `H` via `β : Q →* MulAut H`. A lift of `η` is a homomorphism
`Γ →* H ⋊[β] Q` whose projection is `η`. Conjugation by the image of `h : H` identifies
lifts, and gauge by `h` identifies crossed cocycles for the pulled-back action `β.comp η`.
The equivalence between lifts and crossed cocycles induces an equivalence of these action
groupoids, carrying each arrow to the arrow with the same label. In particular this retains the
stabilizer groups of the points.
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

/-- Crossed cocycles with gauge arrows and lifts with conjugation arrows form equivalent
action groupoids. -/
def semidirectHomActionEquivalence :
    ActionCategory H (CrossedCocycle (β.comp η)) ≌
      ActionCategory H {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} :=
  mapEquivalence semidirectHomEquivariant semidirectHomEquiv.symm
    (fun c ↦ by rw [semidirectHomEquivariant_apply, Equiv.symm_apply_apply])
    (fun s ↦ by rw [semidirectHomEquivariant_apply, Equiv.apply_symm_apply])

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
  rw [ActionCategory.mapEquivalence_inverse]
  apply congrArg (ActionCategory.map (MonoidHom.id H))
  exact MulActionHom.ext fun s ↦ (semidirectHomEquivariantInv_apply s).symm

@[simp]
theorem semidirectHomActionEquivalence_unit_app_hom
    (a : ActionCategory H (CrossedCocycle (β.comp η))) :
    ((semidirectHomActionEquivalence (β := β) (η := η)).unit.app a).hom = (1 : H) := by
  unfold semidirectHomActionEquivalence
  exact ActionCategory.mapEquivalence_unit_app_hom _ _ _ _ a

@[simp]
theorem semidirectHomActionEquivalence_unitInv_app_hom
    (a : ActionCategory H (CrossedCocycle (β.comp η))) :
    ((semidirectHomActionEquivalence (β := β) (η := η)).unitInv.app a).hom = (1 : H) := by
  unfold semidirectHomActionEquivalence
  exact ActionCategory.mapEquivalence_unitInv_app_hom _ _ _ _ a

@[simp]
theorem semidirectHomActionEquivalence_counit_app_hom
    (a : ActionCategory H ({s : Γ →* H ⋊[β] Q // rightHom.comp s = η})) :
    ((semidirectHomActionEquivalence (β := β) (η := η)).counit.app a).hom = (1 : H) := by
  unfold semidirectHomActionEquivalence
  exact ActionCategory.mapEquivalence_counit_app_hom _ _ _ _ a

@[simp]
theorem semidirectHomActionEquivalence_counitInv_app_hom
    (a : ActionCategory H ({s : Γ →* H ⋊[β] Q // rightHom.comp s = η})) :
    ((semidirectHomActionEquivalence (β := β) (η := η)).counitInv.app a).hom = (1 : H) := by
  unfold semidirectHomActionEquivalence
  exact ActionCategory.mapEquivalence_counitInv_app_hom _ _ _ _ a

end TauCeti.CrossedCocycle
