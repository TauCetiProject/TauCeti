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
* `TauCeti.TwoComputad.LinearFree.inclusion`: the locally linear strict pseudofunctor between free
  linear `2`-categories induced by adding generating `2`-morphisms.

## Main results

* `TauCeti.TwoComputad.LinearFree.bijective_smul_id`,
  `TauCeti.TwoComputad.LinearFree.subsingleton_hom₂_of_ne`: without generating `2`-morphisms, the
  endomorphisms of a path are the scalars, and there are no nonzero `2`-morphisms between distinct
  paths.
* `TauCeti.TwoComputad.Interpretation.linearLift_map₂_inclusion_map₂`,
  `TauCeti.TwoComputad.Interpretation.inclusion_comp_strictLinearLift`: the linear pseudofunctor
  induced by an interpretation restricts along `LinearFree.inclusion` to the one induced by the
  restricted interpretation.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §2: linear `2`-categories defined by
  generators and relations.
-/

public noncomputable section

universe w' w w₁ w₂ v v₂ u u₂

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

variable [∀ (a b : S.Obj) (p q : Path a b), IsEmpty (S.Cell p q)]

/-- Without generating `2`-morphisms, each endomorphism of a path is a unique scalar multiple of the
identity. -/
theorem bijective_smul_id {a b : S.Obj} (p : Path a b) :
    Function.Bijective fun r : R ↦ r • 𝟙 (ofPath R p) := by
  -- The 2-hom module is the hom module of the linearized path hom-category.
  change Function.Bijective fun r : R ↦
    r • 𝟙 ((CategoryTheory.Free.embedding R ((⟨a⟩ : S.Free) ⟶ ⟨b⟩)).obj (Free.ofPath p))
  simpa only [Function.comp_def, End.homEquiv_apply, End.algebraMap_asHom] using
    End.homEquiv.bijective.comp (CategoryTheory.Free.bijective_algebraMap R
      (C := (⟨a⟩ : S.Free) ⟶ ⟨b⟩) (Free.ofPath p))

/-- Without generating `2`-morphisms, there are no nonzero `2`-morphisms between distinct paths. -/
theorem subsingleton_hom₂_of_ne {a b : S.Obj} {p q : Path a b} (h : p ≠ q) :
    Subsingleton (ofPath R p ⟶ ofPath R q) :=
  have : IsEmpty (Free.ofPath p ⟶ Free.ofPath q) := ⟨fun η ↦ h (Free.eq_of_hom₂ η)⟩
  CategoryTheory.Free.subsingleton_hom_of_isEmpty R
    (C := (⟨a⟩ : S.Free) ⟶ ⟨b⟩) (X := Free.ofPath p) (Y := Free.ofPath q)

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

/-! ### Adding generating 2-morphisms -/

section AddCells

variable (T : ∀ ⦃a b : S.Obj⦄, Path a b → Path a b → Type w₁)

/-- The locally `R`-linear strict pseudofunctor between free strict linear `2`-categories induced by
adding generating `2`-morphisms. It is the identity on objects and `1`-morphisms. -/
abbrev LinearFree.inclusion : StrictPseudofunctor (S.LinearFree R) ((S.addCells T).LinearFree R) :=
  Linearization.strictLift R ((Free.inclusion T).comp (Linearization.embedding R))

theorem LinearFree.inclusion_map₂_cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (inclusion R T).map₂ (cell R α) = cell (S := S.addCells T) R (.inl α) :=
  (Linearization.lift_map₂_embedding_map₂ _ _).trans
    (congrArg (Linearization.embedding R).map₂ (Free.inclusion_map₂_cell T α))

variable {T}

private theorem Interpretation.inclusion_comp_linearLift_toPrelaxFunctor
    (I : (S.addCells T).Interpretation C) :
    (LinearFree.inclusion R T).toPrelaxFunctor.comp (I.linearLift R).toPrelaxFunctor =
      (I.restrict.linearLift R).toPrelaxFunctor := by
  refine Linearization.prelaxFunctor_ext (R := R) <|
    PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun η ↦ heq_of_eq ?_
  refine (congrArg (I.linearLift R).map₂ (Linearization.lift_map₂_embedding_map₂ _ η)).trans ?_
  exact (Linearization.lift_map₂_embedding_map₂ _ _).trans <|
    (I.lift_map₂_inclusion_map₂ η).trans (Linearization.lift_map₂_embedding_map₂ _ η).symm

/-- The locally linear pseudofunctors induced by an interpretation of `S.addCells T` and by its
restriction to `S` agree on the `2`-morphisms of the free strict linear `2`-category on `S`. -/
theorem Interpretation.linearLift_map₂_inclusion_map₂ (I : (S.addCells T).Interpretation C)
    {x y : S.LinearFree R} {f g : x ⟶ y} (η : f ⟶ g) :
    (I.linearLift R).map₂ ((LinearFree.inclusion R T).map₂ η) =
      (I.restrict.linearLift R).map₂ η :=
  eq_of_heq (congr_arg_heq (fun K : PrelaxFunctor (S.LinearFree R) C ↦ K.map₂ η)
    (I.inclusion_comp_linearLift_toPrelaxFunctor R))

/-- The strict linear pseudofunctor induced by an interpretation of `S.addCells T` in a strict
bicategory restricts along the inclusion to the one induced by the restricted interpretation. -/
theorem Interpretation.inclusion_comp_strictLinearLift [Bicategory.Strict C]
    (I : (S.addCells T).Interpretation C) :
    (LinearFree.inclusion R T).comp (I.strictLinearLift R) = I.restrict.strictLinearLift R :=
  StrictPseudofunctor.ext (I.inclusion_comp_linearLift_toPrelaxFunctor R)

/-- The action on matrices of the linear pseudofunctor induced by an interpretation of
`S.addCells T` restricts along the inclusion to that of the restricted interpretation. -/
theorem Interpretation.mapMat_map_inclusion (I : (S.addCells T).Interpretation C)
    {x y : S.LinearFree R} {M N : Mat_ (x ⟶ y)} (η : M ⟶ N) :
    ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map
        (((LinearFree.inclusion R T).toPrelaxFunctor.mapMat_ x y).map η) =
      ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ x y).map η := by
  funext i j
  exact I.linearLift_map₂_inclusion_map₂ R (η i j)

end AddCells

end TauCeti.TwoComputad
