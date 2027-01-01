/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic

/-!
# Characters of a closed subgroup of multiplicative type under extension of the ground field

Let `T` be a closed subgroup of multiplicative type of an affine group `G` of finite type over a
field `k`, and let `K / k` be a field extension. An embedding `φ` over `k` of the algebraic closure
of `k` in that of `K` identifies the characters of `T` with those of the closed subgroup `T_K` of
`G_K` (`TauCeti.HopfIdeal.characterBaseChangeEquiv`). This file shows that the identification is
Galois equivariant, and how it depends on `φ`.

## Main definitions

* `TauCeti.HopfIdeal.characterBaseChangeEquiv`: the isomorphism between the characters of `T` and of
  `T_K` given by `φ`.

## Main results

* `TauCeti.HopfIdeal.characterBaseChangeEquiv_smul`: it is Galois equivariant.
* `TauCeti.HopfIdeal.characterBaseChangeEquiv_comp_toAlgEquiv`: its dependence on `φ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  (T : HopfIdeal k H.obj)
  (hT : multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
  (φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K)

/-- **The characters of `T` and of `T_K` are the same**, for a closed subgroup `T` of multiplicative
type, through extension of coefficients along an embedding `φ` of the algebraic closures. -/
noncomputable def characterBaseChangeEquiv :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
      CommHopfAlgCat.geometricCharacterGroup
        (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := K) H.obj)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)) :=
  (CommHopfAlgCat.geometricCharacterBaseChangeEquiv φ
    hT.span_groupLike_algebraicClosure_eq_top).trans
    (CommHopfAlgCat.ofIso (CommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure K) |>.mapIso
      (CommHopfAlgCat.quotientBaseChangeIso (K := K) T).symm)).mapGroupLike

/-- The isomorphism between the characters of `T` and of `T_K` is extension of characters from `T`
to the base change of `T`, up to the identification of the base change of `T` with the closed
subgroup `T_K` of `G_K`. -/
theorem characterBaseChangeEquiv_apply
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    T.characterBaseChangeEquiv hT φ χ =
      CommHopfAlgCat.geometricCharacterMap (CommHopfAlgCat.quotientBaseChangeIso (K := K) T).inv
        (CommHopfAlgCat.geometricCharacterBaseChange φ χ) := by
  apply GroupLike.val_injective
  rw [characterBaseChangeEquiv, MulEquiv.trans_apply, BialgEquiv.val_mapGroupLike,
    CommHopfAlgCat.ofIso_apply, Functor.mapIso_hom, CommHopfAlgCat.baseChangeFunctor_map,
    Iso.symm_hom, CommHopfAlgCat.geometricCharacterBaseChangeEquiv_apply,
    CommHopfAlgCat.val_geometricCharacterMap]

/-- **The identification of the characters of `T` and of `T_K` is Galois equivariant**: an element
`σ` of the absolute Galois group of `K` acts on the characters of `T_K` as its restriction along `φ`
acts on those of `T`. -/
theorem characterBaseChangeEquiv_smul (σ : Field.absoluteGaloisGroup K)
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    T.characterBaseChangeEquiv hT φ
        (Field.absoluteGaloisGroup.toAlgEquiv.symm (φ.restrictAbsoluteGaloisGroup σ) • χ) =
      σ • T.characterBaseChangeEquiv hT φ χ := by
  rw [characterBaseChangeEquiv_apply, characterBaseChangeEquiv_apply,
    CommHopfAlgCat.geometricCharacterBaseChange_smul,
    CommHopfAlgCat.geometricCharacterMap_smul]

/-- **Dependence on the embedding of algebraic closures**: precomposing `φ` with an element `γ` of
the absolute Galois group of `k` amounts to acting by `γ` first. -/
theorem characterBaseChangeEquiv_comp_toAlgEquiv (γ : Field.absoluteGaloisGroup k)
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    T.characterBaseChangeEquiv (K := K) hT
        (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom) χ =
      T.characterBaseChangeEquiv hT φ (γ • χ) := by
  rw [characterBaseChangeEquiv_apply, characterBaseChangeEquiv_apply,
    CommHopfAlgCat.geometricCharacterBaseChange_comp_toAlgEquiv]

end TauCeti.HopfIdeal
