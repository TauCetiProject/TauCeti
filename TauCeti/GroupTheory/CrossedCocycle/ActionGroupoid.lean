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

/-- The equivalence `semidirectHomEquiv` from crossed cocycles to lifts of `η`, as an
`H`-equivariant map. -/
def semidirectHomEquivariant :
    CrossedCocycle (β.comp η) →[H] {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} where
  toFun := semidirectHomEquiv
  map_smul' := semidirectHomEquiv_smul

/-- The equivariant map has the same value as the underlying equivalence. -/
@[simp]
theorem semidirectHomEquivariant_apply (c : CrossedCocycle (β.comp η)) :
    semidirectHomEquivariant c = semidirectHomEquiv c := (rfl)

/-- Crossed cocycles with gauge arrows and lifts with conjugation arrows form equivalent
action groupoids. -/
abbrev semidirectHomActionEquivalence :
    ActionCategory H (CrossedCocycle (β.comp η)) ≌
      ActionCategory H {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} :=
  mapEquivalence (.refl H) semidirectHomEquivariant semidirectHomEquiv.symm
    (fun c ↦ (congrArg _ (semidirectHomEquivariant_apply c)).trans (Equiv.symm_apply_apply _ c))
    (fun s ↦ (semidirectHomEquivariant_apply _).trans (Equiv.apply_symm_apply _ s))

end TauCeti.CrossedCocycle
