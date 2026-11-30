/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.Automorphism.NonDescent

/-!
# Non-descent for the free group on two generators and `S₃`

The homomorphism `F₂ → S₃` sending the two generators to the transpositions `(1 2)` and `(2 3)`
has noncommuting values. Conjugation by the first generator sends the image of the second to
`(1 2)(2 3)(1 2) = (1 3)`, so the based action of `MulAut F₂` on `F₂ →* S₃` does not descend to
the outer automorphism group.

## Main results

* `TauCeti.conj_smul_freeGroupSymThree_apply_eq_swap`: conjugation by the first generator moves
  the image of the second generator from `(2 3)` to `(1 3)`.
* `TauCeti.not_exists_outerAut_hom_perm_freeGroupSymThree`: the based action of `MulAut F₂` on
  `F₂ →* S₃` does not factor through `TauCeti.OuterAut F₂`.
-/

public section

namespace TauCeti

/-- The homomorphism `F₂ → S₃` sending the two generators to `(1 2)` and `(2 3)`, written as
`Equiv.swap 0 1` and `Equiv.swap 1 2` on `Fin 3`. -/
def freeGroupSymThree : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2]

/-- Conjugation by the first generator sends the image `(2 3)` of the second generator to
`(1 2)(2 3)(1 2) = (1 3)`. -/
theorem conj_smul_freeGroupSymThree_apply_eq_swap :
    (MulAut.conj (FreeGroup.of (0 : Fin 2)) • freeGroupSymThree) (FreeGroup.of 1) =
      Equiv.swap 0 2 := by
  simp only [MonoidHom.conj_smul, freeGroupSymThree, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_comp, MonoidHom.coe_ofClass, Function.comp_apply, FreeGroup.lift_apply_of,
    MulAut.conj_apply, inv_inv]
  decide

/-- The based action of `MulAut F₂` on `F₂ →* S₃` does not descend to the outer automorphism
group. -/
theorem not_exists_outerAut_hom_perm_freeGroupSymThree :
    ¬∃ f : OuterAut (FreeGroup (Fin 2)) →* Equiv.Perm
        (FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)), ∀ φ σ,
        f (OuterAut.mk φ) σ = σ.comp φ⁻¹.toMonoidHom :=
  not_exists_outerAut_hom_perm_of_not_commute (ρ := freeGroupSymThree)
    (a := FreeGroup.of (0 : Fin 2)) (b := FreeGroup.of 1) <| by
    simp only [freeGroupSymThree, FreeGroup.lift_apply_of, commute_iff_eq]
    decide

end TauCeti
