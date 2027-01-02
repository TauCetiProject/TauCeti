/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Conjugation

/-!
# The twist of a maximal torus

Let `G` be an affine group of finite type over a perfect field `k`, and let `G₁` be a form of `G`,
given by an isomorphism `ψ : G ≃ G₁` over the algebraic closure. Let `T` be a closed subgroup of `G`
which is a maximal torus over the algebraic closure, and suppose that the values of the cocycle of
`G₁` map it into itself. Then the closed subgroup `T₁` of `G₁` over `k` which corresponds to `T`
(`TauCeti.HopfIdeal.twist`) is a maximal torus over the algebraic closure as well. This file
constructs the isomorphism between the characters of `T` and of `T₁` which is given by `ψ`.

Affine groups are represented by their coordinate Hopf algebras, closed subgroups by Hopf ideals,
and `ψ` by its coordinate map `e`.

## Main definitions

* `TauCeti.HopfIdeal.twistCharacterEquiv`: the isomorphism between the characters of `T` and of `T₁`
  over the algebraic closure.

## Main results

* `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_twist`: `T₁` is a maximal torus over the
  algebraic closure.
* `TauCeti.HopfIdeal.baseChangeMap_mkQuotient_eq_val_twistCharacterEquiv`: the isomorphism between
  the characters, in terms of restrictions of functions.

## References

* T. A. Springer, *Reductive groups*, §3.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [PerfectField k] {H H₁ : FiniteTypeCommHopfAlgCat.{u, u} k}
  {T : HopfIdeal k H.obj}
  (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
  (hc : ∀ (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k),
    ∀ x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T,
      (e.formCocycle σ).asIso.hom.hom x ∈
        CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T)
  (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
    (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
    (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T))

include hT in
/-- The twist of a maximal torus over the algebraic closure is a maximal torus over the algebraic
closure. -/
theorem isMaximalTorus_baseChangeHopfIdeal_twist :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) (T.twist e hc)) := by
  let ε : FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁ ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H := ObjectProperty.isoMk _ e
  exact T.baseChangeHopfIdeal_twist e hc ▸ hT.comapOfIso ε

private theorem exists_twistCharacterEquiv :
    ∃ u, IsCharacterConjugation e hT.of_baseChange_of_isAlgebraic.torus
        (isMaximalTorus_baseChangeHopfIdeal_twist e hc hT).of_baseChange_of_isAlgebraic.torus
        u ∧ ∀ χ f,
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T)).hom (e.hom.hom f) = χ.val →
        (CommHopfAlgCat.baseChangeMap
          (CommHopfAlgCat.mkQuotient H₁.obj (T.twist e hc))).hom f = (u χ).val :=
  exists_isCharacterConjugation_forall_val_eq hT.of_baseChange_of_isAlgebraic.torus
    (isMaximalTorus_baseChangeHopfIdeal_twist e hc hT).of_baseChange_of_isAlgebraic.torus
    (T.baseChangeHopfIdeal_twist e hc)

/-- **The characters of the twist of a maximal torus**: the isomorphism between the characters of
`T` and of its twist over the algebraic closure, along the isomorphism of the form with `G`. -/
def twistCharacterEquiv :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
      CommHopfAlgCat.geometricCharacterGroup
        (CommHopfAlgCat.quotient H₁.obj (T.twist e hc)) :=
  (exists_twistCharacterEquiv e hc hT).choose

/-- The isomorphism between the characters of `T` and of its twist is induced by conjugation. -/
theorem isCharacterConjugation_twistCharacterEquiv :
    IsCharacterConjugation e hT.of_baseChange_of_isAlgebraic.torus
      (isMaximalTorus_baseChangeHopfIdeal_twist e hc hT).of_baseChange_of_isAlgebraic.torus
      (twistCharacterEquiv e hc hT) :=
  (exists_twistCharacterEquiv e hc hT).choose_spec.1

/-- If a function `f` on the form corresponds to a function on `G` which restricts to the character
`χ` of `T`, then `f` restricts to the character of the twist which corresponds to `χ`. -/
theorem baseChangeMap_mkQuotient_eq_val_twistCharacterEquiv
    {χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)}
    {f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj}
    (hf : (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T)).hom
      (e.hom.hom f) = χ.val) :
    (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H₁.obj (T.twist e hc))).hom f =
      (twistCharacterEquiv e hc hT χ).val :=
  (exists_twistCharacterEquiv e hc hT).choose_spec.2 χ f hf

end TauCeti.HopfIdeal
