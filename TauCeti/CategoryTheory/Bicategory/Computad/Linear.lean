/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Computad.Basic
public import TauCeti.CategoryTheory.Bicategory.Linear.Free

/-!
# The free strict linear 2-category on a 2-computad

For a commutative ring `R` and a `2`-computad `S`, the free strict `R`-linear `2`-category
`S.LinearFree R` has the objects of `S`, the paths of generating `1`-morphisms as `1`-morphisms, and
as `2`-morphisms the formal `R`-linear combinations of composites of whiskered generating
`2`-morphisms, modulo the axioms of a strict `2`-category. It is the linearization of the free
strict `2`-category `S.Free`. Interpretations of `S` in a strict locally `R`-linear bicategory are
the same as locally `R`-linear strict pseudofunctors out of `S.LinearFree R`. An interpretation in
any locally `R`-linear bicategory, strict or not, induces a locally `R`-linear pseudofunctor.

This is the starting point for presentations of linear `2`-categories by generators and relations,
such as the Kac–Moody `2`-categories, which are quotients of such free `2`-categories.

## Main definitions

* `TauCeti.TwoComputad.LinearFree`: the free strict `R`-linear `2`-category.
* `TauCeti.TwoComputad.Interpretation.linearLift`,
  `TauCeti.TwoComputad.Interpretation.strictLinearLift`: the locally linear pseudofunctor, and for
  strict targets the locally linear strict pseudofunctor, induced by an interpretation.
* `TauCeti.TwoComputad.linearInterpretationEquiv`: the universal property.

## Main results

* `TauCeti.TwoComputad.LinearFree.bijective_smul_id`,
  `TauCeti.TwoComputad.LinearFree.subsingleton_hom₂_of_ne`: without generating `2`-morphisms, the
  endomorphisms of a path are the scalars, and there are no nonzero `2`-morphisms between distinct
  paths.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §2: linear `2`-categories defined by
  generators and relations.
-/

public noncomputable section

universe w' w w₂ v v₂ u u₂

namespace TauCeti.TwoComputad

open CategoryTheory Bicategory Quiver TauCeti.Bicategory

variable (R : Type w') [CommRing R] (S : TwoComputad.{w, v, u})

/-- The free strict `R`-linear `2`-category on a `2`-computad: the linearization of the free strict
`2`-category. -/
abbrev LinearFree : Type u :=
  Linearization R S.Free

variable {S}

namespace LinearFree

/-- A path of generating `1`-morphisms, as a `1`-morphism of the free linear `2`-category. -/
abbrev ofPath {a b : S.Obj} (p : Path a b) : (⟨⟨a⟩⟩ : S.LinearFree R) ⟶ ⟨⟨b⟩⟩ :=
  (Linearization.embedding R).map (Free.ofPath p)

/-- A generating `2`-morphism, as a `2`-morphism of the free linear `2`-category. -/
abbrev cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) : ofPath R p ⟶ ofPath R q :=
  (Linearization.embedding R).map₂ (Free.cell α)

private theorem bijective_smul_basis_default {ι M : Type*} [Unique ι] [AddCommMonoid M]
    [Module R M] (b : Module.Basis ι R M) : Function.Bijective fun r : R ↦ r • b default := by
  refine ⟨fun r s h ↦ ?_, fun f ↦ ⟨b.repr f default, ?_⟩⟩
  · simpa using congrArg (b.repr · default) h
  · simpa using b.sum_repr f

variable [∀ (a b : S.Obj) (p q : Path a b), IsEmpty (S.Cell p q)]

/-- Without generating `2`-morphisms, each endomorphism of a path is a unique scalar multiple of the
identity. -/
theorem bijective_smul_id {a b : S.Obj} (p : Path a b) :
    Function.Bijective fun r : R ↦ r • 𝟙 (ofPath R p) := by
  let : Unique (Free.ofPath p ⟶ Free.ofPath p) := uniqueOfSubsingleton (𝟙 _)
  let b := Linearization.basis R (Free.ofPath p) (Free.ofPath p)
  have hb : b default = 𝟙 (ofPath R p) :=
    (Linearization.basis_apply _).trans ((Linearization.embedding R).map₂_id _)
  exact hb ▸ bijective_smul_basis_default R b

/-- Without generating `2`-morphisms, there are no nonzero `2`-morphisms between distinct paths. -/
theorem subsingleton_hom₂_of_ne {a b : S.Obj} {p q : Path a b} (h : p ≠ q) :
    Subsingleton (ofPath R p ⟶ ofPath R q) :=
  have : IsEmpty (Free.ofPath p ⟶ Free.ofPath q) := ⟨fun η ↦ h (Free.eq_of_hom₂ η)⟩
  (Linearization.basis R (Free.ofPath p) (Free.ofPath q)).repr.toEquiv.subsingleton

end LinearFree

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C]

namespace Interpretation

variable (I : S.Interpretation C)

/-- The locally `R`-linear pseudofunctor from the free linear `2`-category induced by an
interpretation in a locally `R`-linear bicategory. -/
abbrev linearLift : S.LinearFree R ⥤ᵖ C :=
  Linearization.lift R I.lift

/-- The locally `R`-linear strict pseudofunctor from the free linear `2`-category induced by an
interpretation in a strict locally `R`-linear bicategory. -/
abbrev strictLinearLift [Bicategory.Strict C] : StrictPseudofunctor (S.LinearFree R) C :=
  Linearization.strictLift R I.strictLift

end Interpretation

variable (S C) in
/-- **Universal property of the free strict linear `2`-category.** Interpretations of `S` in a
strict locally `R`-linear bicategory `C` are the same as locally `R`-linear strict pseudofunctors
to `C` from the free strict `R`-linear `2`-category on `S`. -/
def linearInterpretationEquiv [Bicategory.Strict C] : S.Interpretation C ≃
    {F : StrictPseudofunctor (S.LinearFree R) C // F.toPrelaxFunctor.LocallyLinear R} :=
  (interpretationEquiv S C).trans (Linearization.strictLiftEquiv R S.Free C)

@[simp]
theorem linearInterpretationEquiv_apply_val [Bicategory.Strict C] (I : S.Interpretation C) :
    (linearInterpretationEquiv R S C I).val = I.strictLinearLift R := by
  rw [linearInterpretationEquiv, Equiv.trans_apply, interpretationEquiv_apply,
    Linearization.strictLiftEquiv_apply_val]

@[simp]
theorem linearInterpretationEquiv_symm_apply [Bicategory.Strict C]
    (F : {F : StrictPseudofunctor (S.LinearFree R) C // F.toPrelaxFunctor.LocallyLinear R}) :
    (linearInterpretationEquiv R S C).symm F =
      .ofStrictPseudofunctor ((Linearization.embedding R).comp F.val) := by
  rw [linearInterpretationEquiv, Equiv.symm_trans_apply, Linearization.strictLiftEquiv_symm_apply,
    interpretationEquiv_symm_apply]

end TauCeti.TwoComputad
