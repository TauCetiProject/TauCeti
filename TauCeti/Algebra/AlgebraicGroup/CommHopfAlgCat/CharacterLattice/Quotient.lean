/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.Map

/-!
# The geometric characters of corresponding closed subgroups

Let `G` and `G'` be affine groups over a field `k`, and `T` and `T'` closed subgroups of `G` and
`G'` over `k`. Let `ψ : G ≃ G'` be an isomorphism over the algebraic closure which carries `T` to
`T'`. This file constructs the isomorphism between the characters of `T` and `T'` over the algebraic
closure and computes it by restriction of functions. It does not commute with the actions of the
absolute Galois group in general, because `ψ` is not defined over `k`.

Here `ψ` is given by its coordinate map `e`, from the coordinate algebra of `G'` to that of `G`.

## Main definitions

* `TauCeti.HopfIdeal.characterEquivOfComapEq`: the isomorphism of characters.

## Main results

* `TauCeti.HopfIdeal.baseChangeMap_mkQuotient_eq_val_characterEquivOfComapEq`: its computation by
  restriction of functions.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H H' : _root_.CommHopfAlgCat.{u} k}
  {T : HopfIdeal k H} {T' : HopfIdeal k H'}
  (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H' ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)
  (h : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T' =
    (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T).comapOfSurjective
      e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2)

/-- **The isomorphism of characters for closed subgroups which correspond under `ψ`.** If `ψ`
carries `T` to `T'` over the algebraic closure, this is the isomorphism between their characters
along `ψ`. -/
noncomputable def characterEquivOfComapEq :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H T) ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H' T') :=
  (CommHopfAlgCat.ofIso (CommHopfAlgCat.baseChangeQuotientIsoOfComapEq e h).symm).mapGroupLike

/-- The function underlying the image of a character is its image under the isomorphism between the
coordinate algebras of the closed subgroups. -/
@[simp]
theorem val_characterEquivOfComapEq
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H T)) :
    (characterEquivOfComapEq e h χ).val =
      (CommHopfAlgCat.baseChangeQuotientIsoOfComapEq e h).inv.hom χ.val := by
  rw [characterEquivOfComapEq, BialgEquiv.val_mapGroupLike, CommHopfAlgCat.ofIso_apply,
    Iso.symm_hom]

/-- If a function `f` on `G'` corresponds to a function on `G` which restricts to the character `χ`
of `T`, then `f` restricts to the character of `T'` which corresponds to `χ`. -/
theorem baseChangeMap_mkQuotient_eq_val_characterEquivOfComapEq
    {χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H T)}
    {f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'}
    (hf : (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H T)).hom (e.hom.hom f) =
      χ.val) :
    (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H' T')).hom f =
      (characterEquivOfComapEq e h χ).val := by
  have hi : CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H' T') =
      e.hom ≫ CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H T) ≫
        (CommHopfAlgCat.baseChangeQuotientIsoOfComapEq e h).inv := by simp
  rw [val_characterEquivOfComapEq, ← hf, hi]
  simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

end TauCeti.HopfIdeal
