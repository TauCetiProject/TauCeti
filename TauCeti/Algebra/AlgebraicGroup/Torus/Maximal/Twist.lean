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

Let `k` be a perfect field, and let the absolute Galois group of `k` act on an affine group `G` of
finite type by automorphisms `ρ σ` over `k`. Let `G₁` be a form of `G` with cocycle `ρ`, given by an
isomorphism `ψ : G ≃ G₁` over the algebraic closure. If the `ρ σ` map a closed subgroup `T` of `G`
into itself, then `ψ(T)` is defined over `k`. This file constructs the closed subgroup `T₁` of `G₁`
over `k` with this base change. If `T` is a maximal torus over the algebraic closure, then so is
`T₁`, and `ψ` gives an isomorphism between the characters of `T` and of `T₁`.

Affine groups are represented by their coordinate Hopf algebras, closed subgroups by Hopf ideals,
and `ψ` by its coordinate map `e`.

## Main definitions

* `TauCeti.HopfIdeal.twist`: the closed subgroup `T₁`.
* `TauCeti.HopfIdeal.twistCharacterEquiv`: the isomorphism between the characters of `T` and of `T₁`
  over the algebraic closure, if `T` is a maximal torus.

## Main results

* `TauCeti.HopfIdeal.baseChangeHopfIdeal_twist`: over the algebraic closure, `T₁` is `ψ(T)`.
* `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_twist`: if `T` is a maximal torus over the
  algebraic closure, then so is `T₁`.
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
  (T : HopfIdeal k H.obj)
  (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
  (ρ : Field.absoluteGaloisGroup k →* Aut H.obj)
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
    CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ)
  (hρ : ∀ σ, ∀ x ∈ T, (ρ σ).asIso.hom.hom x ∈ T)

include he hρ in
private theorem exists_baseChangeHopfIdeal_eq :
    ∃ T₁ : HopfIdeal k H₁.obj, CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁ =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  refine (e.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective T fun σ x hx ↦ ?_).exists
  obtain ⟨σ, rfl⟩ := (Field.absoluteGaloisGroup.toAlgEquiv (k := k)).surjective σ
  rw [he, CommHopfAlgCat.baseChangeAction_asIso_hom]
  exact CommHopfAlgCat.baseChangeMap_hom_mem_baseChangeHopfIdeal (hρ σ) hx

/-- **The twist of a closed subgroup.** Let `G₁` be a form of `G` whose cocycle is an action `ρ` of
the Galois group on `G` which maps the closed subgroup `T` into itself. This is the closed subgroup
of `G₁` over `k` which corresponds to `T` over the algebraic closure
(`TauCeti.HopfIdeal.baseChangeHopfIdeal_twist`). -/
def twist : HopfIdeal k H₁.obj :=
  (T.exists_baseChangeHopfIdeal_eq e ρ he hρ).choose

/-- Over the algebraic closure, the twist of `T` corresponds to `T` under the isomorphism of the
form with `G`. -/
theorem baseChangeHopfIdeal_twist :
    CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) (T.twist e ρ he hρ) =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 :=
  (T.exists_baseChangeHopfIdeal_eq e ρ he hρ).choose_spec

variable {T}
variable (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
  (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
  (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T))

include hT in
/-- The twist of a maximal torus over the algebraic closure is a maximal torus over the algebraic
closure. -/
theorem isMaximalTorus_baseChangeHopfIdeal_twist :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) (T.twist e ρ he hρ)) := by
  let ε : FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁ ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H := ObjectProperty.isoMk _ e
  exact T.baseChangeHopfIdeal_twist e ρ he hρ ▸ hT.comapOfIso ε

private theorem exists_twistCharacterEquiv :
    ∃ u, IsCharacterConjugation e hT.of_baseChange_of_isAlgebraic.torus
        (isMaximalTorus_baseChangeHopfIdeal_twist e ρ he hρ hT).of_baseChange_of_isAlgebraic.torus
        u ∧ ∀ χ f,
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T)).hom (e.hom.hom f) = χ.val →
        (CommHopfAlgCat.baseChangeMap
          (CommHopfAlgCat.mkQuotient H₁.obj (T.twist e ρ he hρ))).hom f = (u χ).val :=
  exists_isCharacterConjugation_forall_val_eq hT.of_baseChange_of_isAlgebraic.torus
    (isMaximalTorus_baseChangeHopfIdeal_twist e ρ he hρ hT).of_baseChange_of_isAlgebraic.torus
    (T.baseChangeHopfIdeal_twist e ρ he hρ)

/-- **The characters of the twist of a maximal torus**: the isomorphism between the characters of
`T` and of its twist over the algebraic closure, along the isomorphism of the form with `G`. -/
def twistCharacterEquiv :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
      CommHopfAlgCat.geometricCharacterGroup
        (CommHopfAlgCat.quotient H₁.obj (T.twist e ρ he hρ)) :=
  (exists_twistCharacterEquiv e ρ he hρ hT).choose

/-- The isomorphism between the characters of `T` and of its twist is induced by conjugation. -/
theorem isCharacterConjugation_twistCharacterEquiv :
    IsCharacterConjugation e hT.of_baseChange_of_isAlgebraic.torus
      (isMaximalTorus_baseChangeHopfIdeal_twist e ρ he hρ hT).of_baseChange_of_isAlgebraic.torus
      (twistCharacterEquiv e ρ he hρ hT) :=
  (exists_twistCharacterEquiv e ρ he hρ hT).choose_spec.1

/-- If a function `f` on the form corresponds to a function on `G` which restricts to the character
`χ` of `T`, then `f` restricts to the character of the twist which corresponds to `χ`. -/
theorem baseChangeMap_mkQuotient_eq_val_twistCharacterEquiv
    {χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)}
    {f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj}
    (hf : (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T)).hom
      (e.hom.hom f) = χ.val) :
    (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H₁.obj (T.twist e ρ he hρ))).hom f =
      (twistCharacterEquiv e ρ he hρ hT χ).val :=
  (exists_twistCharacterEquiv e ρ he hρ hT).choose_spec.2 χ f hf

end TauCeti.HopfIdeal
