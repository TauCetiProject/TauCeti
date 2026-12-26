/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Computad.Presentation

/-!
# Adjoining inverses to matrices of 2-morphisms

Let `R` be a commutative ring and `S` a `2`-computad. A *matrix of `2`-morphisms* of the free strict
`R`-linear `2`-category `S.LinearFree R` is a morphism `ρ : M ⟶ N` of the additive envelope
`Mat_ (x ⟶ y)` of a hom-category: a matrix of `2`-morphisms from the paths of a finite family `M`
to those of a finite family `N`, all parallel. Thinking of `M` and `N` as formal direct sums of
paths, one *adjoins an inverse* to `ρ` by adding a generating `2`-morphism for each entry of a
matrix `ρ'` in the opposite direction, together with the relations `ρ ≫ ρ' = 𝟙` and `ρ' ≫ ρ = 𝟙`,
imposed entrywise.

Given relations `rels` and a family `D` of such matrices (`TauCeti.TwoComputad.MatrixFamily`), this
file constructs the `2`-computad `S.adjoinInverses D` and the relations
`adjoinInversesRelations rels D`. Interpretations of `S.adjoinInverses D` satisfying these relations
are the same as interpretations of `S` satisfying `rels` whose induced linear pseudofunctor sends
each matrix of `D` to an isomorphism, since the images of the adjoined generators are then forced to
be the entries of the inverse matrices. For a strict target this identifies locally linear strict
pseudofunctors out of the presented `2`-category with adjoined inverses with those out of the
`2`-category presented by `S` and `rels` which invert `D`.

Rouquier's Kac–Moody `2`-category is defined in this way: it is presented by generators and the
quiver Hecke relations, with inverses adjoined to the matrices of `2`-morphisms
`E_i F_j ⟶ F_j E_i` and `E_i F_i ⟶ F_i E_i ⊕ 𝟙^(⊕ n)`.

The construction first adds generating `2`-morphisms to a `2`-computad (`TwoComputad.addCells`),
with the inclusion of free `2`-categories and the restriction of interpretations along it.

## Main definitions

* `TauCeti.TwoComputad.addCells`: the `2`-computad with additional generating `2`-morphisms, and
  `TauCeti.TwoComputad.addCells.linearInclusion`: the inclusion of free linear `2`-categories.
* `TauCeti.TwoComputad.Interpretation.restrict`, `TauCeti.TwoComputad.Interpretation.extend`:
  restriction and extension of interpretations.
* `TauCeti.TwoComputad.MatrixFamily`: a family of matrices of `2`-morphisms of the free linear
  `2`-category.
* `TauCeti.TwoComputad.adjoinInverses`, `TauCeti.TwoComputad.adjoinInversesRelations`: the
  generators and relations with adjoined inverses.
* `TauCeti.TwoComputad.adjoinInversesInterpretationEquiv`: the universal property, for
  interpretations in any locally linear bicategory.
* `TauCeti.TwoComputad.adjoinInversesEquiv`, `TauCeti.TwoComputad.adjoinInversesPresentedEquiv`:
  the universal property of the presented `2`-category with adjoined inverses, for strict targets.

## Main results

* `TauCeti.TwoComputad.Interpretation.satisfies_adjoinInversesRelations_iff`: an interpretation
  satisfies the relations with adjoined inverses exactly when its restriction satisfies `rels` and
  the images of the adjoined generators are inverse to the images of the matrices.
* `TauCeti.TwoComputad.Presented.isIso_mapMat_map_adjoinInverses`: the matrices of `D` become
  isomorphisms in the presented `2`-category.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §4.1.3: the Kac–Moody `2`-category
  is obtained by adjoining inverses to a family of maps.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, Math. Ann. **364** (2016), §2.
-/

public noncomputable section

universe w' w w₂ v v₂ u u₂

namespace TauCeti.TwoComputad

open CategoryTheory Bicategory Quiver TauCeti.Bicategory

variable (S : TwoComputad.{w, v, u})

/-! ### Adding generating 2-morphisms -/

/-- The `2`-computad obtained from `S` by adding the generating `2`-morphisms `New p q`, keeping the
objects and the generating `1`-morphisms. -/
abbrev addCells (New : ∀ {a b : S.Obj}, Path a b → Path a b → Type w) : TwoComputad.{w, v, u} where
  Obj := S.Obj
  quiver := S.quiver
  Cell p q := S.Cell p q ⊕ New p q

namespace addCells

variable {S} (New : ∀ {a b : S.Obj}, Path a b → Path a b → Type w)

/-- A formal expression over `S`, read as a formal expression over `S.addCells New`. -/
@[expose]
def exprInl : ∀ {a b : S.Obj} {p q : Path a b}, S.Expr p q → (S.addCells New).Expr p q
  | _, _, _, _, .eqToHom h => .eqToHom h
  | _, _, _, _, .of α => .of (.inl α)
  | _, _, _, _, .vcomp η θ => .vcomp (exprInl η) (exprInl θ)
  | _, _, _, _, .whiskerLeft p η => .whiskerLeft (S := S.addCells New) p (exprInl η)
  | _, _, _, _, .whiskerRight η r => .whiskerRight (S := S.addCells New) (exprInl η) r

/-- Reading formal expressions over `S.addCells New` preserves the axioms of a strict
`2`-category. -/
theorem rel_exprInl {a b : S.Obj} {p q : Path a b} {η θ : S.Expr p q} (h : Rel η θ) :
    Rel (exprInl New η) (exprInl New θ) := by
  induction h with
  | vcomp_right η _ ih => exact Rel.vcomp_right (S := S.addCells New) _ ih
  | vcomp_left θ _ ih => exact Rel.vcomp_left (S := S.addCells New) _ ih
  | whiskerLeft p _ ih => exact Rel.whiskerLeft (S := S.addCells New) p ih
  | whiskerRight r _ ih => exact Rel.whiskerRight (S := S.addCells New) r ih
  | id_comp η => exact Rel.id_comp (S := S.addCells New) _
  | comp_id η => exact Rel.comp_id (S := S.addCells New) _
  | assoc η θ ι => exact Rel.assoc (S := S.addCells New) _ _ _
  | whiskerLeft_id p q => exact Rel.whiskerLeft_id (S := S.addCells New) p q
  | whiskerLeft_comp p η θ => exact Rel.whiskerLeft_comp (S := S.addCells New) p _ _
  | id_whiskerLeft η => exact Rel.id_whiskerLeft (S := S.addCells New) _
  | comp_whiskerLeft p q η => exact Rel.comp_whiskerLeft (S := S.addCells New) p q _
  | id_whiskerRight p q => exact Rel.id_whiskerRight (S := S.addCells New) p q
  | comp_whiskerRight η θ s => exact Rel.comp_whiskerRight (S := S.addCells New) _ _ s
  | whiskerRight_id η => exact Rel.whiskerRight_id (S := S.addCells New) _
  | whiskerRight_comp η r s => exact Rel.whiskerRight_comp (S := S.addCells New) _ r s
  | whisker_assoc p η s => exact Rel.whisker_assoc (S := S.addCells New) p _ s
  | whisker_exchange η θ => exact Rel.whisker_exchange (S := S.addCells New) _ _

/-- The inclusion of the free strict `2`-category on `S` into the free strict `2`-category on
`S.addCells New`: the identity on objects and paths. -/
@[expose, implicit_reducible]
def inclusion : StrictPseudofunctor S.Free (S.addCells New).Free :=
  StrictPseudofunctor.mk'' {
    obj x := ⟨x.as⟩
    map p := p
    map₂ := Quot.map (exprInl New) fun _ _ h ↦ rel_exprInl New h
    map₂_id _ := rfl
    map₂_comp := by rintro _ _ _ _ _ ⟨_⟩ ⟨_⟩; rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by
      rintro _ _ _ _ _ _ ⟨_⟩
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      rintro _ _ _ _ _ ⟨_⟩ _
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl }

/-- The inclusion sends a generating `2`-morphism of `S` to the same generator of
`S.addCells New`. -/
@[simp]
theorem inclusion_map₂_cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (inclusion New).map₂ (Free.cell α) = Free.cell (S := S.addCells New) (.inl α) := by
  rw [Free.cell_def, Free.cell_def]
  rfl

variable (R : Type w') [CommRing R]

/-- The inclusion of the free strict `R`-linear `2`-category on `S` into the free strict `R`-linear
`2`-category on `S.addCells New`. -/
@[expose, implicit_reducible]
def linearInclusion : StrictPseudofunctor (S.LinearFree R) ((S.addCells New).LinearFree R) :=
  Linearization.strictLift R ((inclusion New).comp (Linearization.embedding R))

instance : (linearInclusion New R).toPrelaxFunctor.LocallyLinear R :=
  Linearization.strictLift_locallyLinear _

/-- On the `2`-morphisms of the free `2`-category, the linear inclusion is the inclusion. -/
@[simp]
theorem linearInclusion_map₂_embedding_map₂ {x y : S.Free} {f g : x ⟶ y} (θ : f ⟶ g) :
    (linearInclusion New R).map₂ ((Linearization.embedding R).map₂ θ) =
      (Linearization.embedding R).map₂ ((inclusion New).map₂ θ) :=
  Linearization.lift_map₂_embedding_map₂ _ θ

end addCells

namespace Interpretation

variable {S} {New : ∀ {a b : S.Obj}, Path a b → Path a b → Type w}
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The restriction of an interpretation of `S.addCells New` to the generators of `S`. -/
@[expose, implicit_reducible]
def restrict (I : (S.addCells New).Interpretation C) : S.Interpretation C where
  toPrefunctor := I.toPrefunctor
  cell α := I.cell (.inl α)

/-- The extension of an interpretation of `S` to `S.addCells New`, given the images of the added
generating `2`-morphisms. -/
@[expose, implicit_reducible]
def extend (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval)) :
    (S.addCells New).Interpretation C where
  toPrefunctor := I.toPrefunctor
  cell c := Sum.elim I.cell cell c

@[simp]
theorem restrict_cell (I : (S.addCells New).Interpretation C) {a b : S.Obj} {p q : Path a b}
    (α : S.Cell p q) : I.restrict.cell α = I.cell (.inl α) :=
  rfl

@[simp]
theorem restrict_extend (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval)) :
    (I.extend cell).restrict = I :=
  rfl

@[simp]
theorem extend_cell_inl (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval))
    {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (I.extend cell).cell (.inl α) = I.cell α :=
  rfl

@[simp]
theorem extend_cell_inr (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval))
    {a b : S.Obj} {p q : Path a b} (β : New p q) :
    (I.extend cell).cell (.inr β) = cell β :=
  rfl

/-- An interpretation of `S.addCells New` is the extension of its restriction by its values on the
added generators. -/
theorem extend_restrict (I : (S.addCells New).Interpretation C) :
    I.restrict.extend (fun β ↦ I.cell (.inr β)) = I := by
  cases I with
  | mk F cell =>
    refine congrArg (Interpretation.mk F) ?_
    funext a b p q c
    cases c <;> rfl

/-- The pseudofunctor induced by an interpretation of `S.addCells New` restricts along the inclusion
to the pseudofunctor induced by the restricted interpretation. -/
theorem lift_map₂_inclusion (I : (S.addCells New).Interpretation C) {x y : S.Free} {f g : x ⟶ y}
    (η : f ⟶ g) : I.lift.map₂ ((addCells.inclusion New).map₂ η) = I.restrict.lift.map₂ η := by
  have h : (addCells.inclusion New).comp I.pathLift = I.restrict.pathLift :=
    Free.strictPseudofunctor_ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun α ↦ by
      simp only [StrictPseudofunctor.comp_map₂, addCells.inclusion_map₂_cell]
      exact heq_of_eq
        ((pathLift_map₂_cell I (.inl α)).trans (pathLift_map₂_cell I.restrict α).symm)
  exact eq_of_heq
    (congr_arg_heq (fun K : StrictPseudofunctor S.Free (Bicategory.Paths C) ↦ K.map₂ η) h)

variable {R : Type w'} [CommRing R] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C]

/-- The linear pseudofunctor induced by an interpretation of `S.addCells New` restricts along the
inclusion to the linear pseudofunctor induced by the restricted interpretation. -/
theorem linearLift_map₂_linearInclusion (I : (S.addCells New).Interpretation C)
    {x y : S.LinearFree R} {f g : x ⟶ y} (η : f ⟶ g) :
    (I.linearLift R).map₂ ((addCells.linearInclusion New R).map₂ η) =
      (I.restrict.linearLift R).map₂ η := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  -- Restate over the 1-morphisms of the free 2-category, where linear induction applies.
  suffices H : ∀ (f g : x ⟶ y) (η : (Linearization.embedding R).map f ⟶
      (Linearization.embedding R).map g), (I.linearLift R).map₂
        ((addCells.linearInclusion New R).map₂ η) = (I.restrict.linearLift R).map₂ η from H f g η
  intro f g η
  induction η using Linearization.hom₂_induction_on with
  | zero =>
    simp only [PrelaxFunctor.LocallyAdditive.map₂_zero]
    exact PrelaxFunctor.LocallyAdditive.map₂_zero (I.linearLift R).toPrelaxFunctor _ _
  | embedding_map₂ θ =>
    rw [addCells.linearInclusion_map₂_embedding_map₂, Linearization.lift_map₂_embedding_map₂]
    exact (Linearization.lift_map₂_embedding_map₂ (R := R) I.lift _).trans
      (lift_map₂_inclusion I θ)
  | add η θ h h' =>
    simp only [PrelaxFunctor.LocallyAdditive.map₂_add, h, h']
    rfl
  | smul r η h =>
    simp only [PrelaxFunctor.LocallyLinear.map₂_smul, h]
    rfl

/-- The action on matrices of the linear pseudofunctor induced by an interpretation of
`S.addCells New` restricts along the inclusion to that of the restricted interpretation. -/
theorem mapMat_map_linearInclusion (I : (S.addCells New).Interpretation C) {x y : S.LinearFree R}
    {M N : Mat_ (x ⟶ y)} (η : M ⟶ N) :
    ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map
        (((addCells.linearInclusion New R).toPrelaxFunctor.mapMat_ x y).map η) =
      ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ x y).map η := by
  ext i j
  exact linearLift_map₂_linearInclusion I (η i j)

end Interpretation

/-! ### Adjoining inverses -/

variable (R : Type w') [CommRing R]

/-- A family of matrices of `2`-morphisms of the free strict `R`-linear `2`-category on `S`, indexed
by `Index`. The matrix `mat t` goes from the finite family of parallel paths `dom t` to the finite
family `cod t`, all from `src t` to `tgt t`; it is a morphism of the additive envelope `Mat_` of the
hom-category. -/
structure MatrixFamily where
  /-- The index type of the family. -/
  Index : Type w
  /-- The common source of the paths of each matrix. -/
  src : Index → S.Obj
  /-- The common target of the paths of each matrix. -/
  tgt : Index → S.Obj
  /-- The family of paths indexing the rows of each matrix. -/
  dom : ∀ t, Mat_ ((⟨⟨src t⟩⟩ : S.LinearFree R) ⟶ ⟨⟨tgt t⟩⟩)
  /-- The family of paths indexing the columns of each matrix. -/
  cod : ∀ t, Mat_ ((⟨⟨src t⟩⟩ : S.LinearFree R) ⟶ ⟨⟨tgt t⟩⟩)
  /-- The matrices of `2`-morphisms. -/
  mat : ∀ t, dom t ⟶ cod t

variable {R S}

namespace MatrixFamily

variable (D : S.MatrixFamily R)

/-- The generating `2`-morphisms adjoined to invert the matrices of `D`: one for each entry of each
inverse matrix, from the `j`-th path of `cod t` to the `i`-th path of `dom t`. -/
inductive InverseCell : ∀ {a b : S.Obj}, Path a b → Path a b → Type w
  /-- The entry of the inverse of `D.mat t` in position `(j, i)`. -/
  | mk (t : D.Index) (j : (D.cod t).ι) (i : (D.dom t).ι) :
      InverseCell (a := D.src t) (b := D.tgt t) ((D.cod t).X j) ((D.dom t).X i)

end MatrixFamily

/-- The `2`-computad obtained from `S` by adjoining a generating `2`-morphism for each entry of an
inverse of each matrix of `D`. -/
abbrev adjoinInverses (D : S.MatrixFamily R) : TwoComputad.{w, v, u} :=
  S.addCells D.InverseCell

namespace MatrixFamily

variable (D : S.MatrixFamily R)

/-- The matrix of adjoined generating `2`-morphisms, which is to be the inverse of the matrix
`D.mat t` in the free linear `2`-category on `S.adjoinInverses D`. -/
def inverse (t : D.Index) :
    ((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).obj (D.cod t) ⟶
      ((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).obj (D.dom t) :=
  fun j i ↦ LinearFree.cell R (S := S.adjoinInverses D) (.inr (.mk t j i))

@[simp]
theorem inverse_apply (t : D.Index) (j : (D.cod t).ι) (i : (D.dom t).ι) :
    D.inverse t j i = LinearFree.cell R (S := S.adjoinInverses D) (.inr (.mk t j i)) :=
  (rfl)

end MatrixFamily

/-- The `2`-morphisms which are relations of the presentation with adjoined inverses: the given
relations `rels`, read in the larger free linear `2`-category, and the entries of `ρ ≫ ρ' - 𝟙` and
of `ρ' ≫ ρ - 𝟙` for each matrix `ρ` of `D` and the matrix `ρ'` of adjoined generators. -/
inductive IsAdjoinInversesRelation (rels : S.LinearRelations R) (D : S.MatrixFamily R) :
    ∀ ⦃x y : (S.adjoinInverses D).LinearFree R⦄ (f g : x ⟶ y), (f ⟶ g) → Prop
  /-- A given relation. -/
  | of {x y : S.LinearFree R} {f g : x ⟶ y} {η : f ⟶ g} (h : η ∈ rels f g) :
      IsAdjoinInversesRelation rels D _ _ ((addCells.linearInclusion D.InverseCell R).map₂ η)
  /-- An entry of `ρ ≫ ρ' - 𝟙`. -/
  | hom_inv (t : D.Index) (i i' : (D.dom t).ι) :
      IsAdjoinInversesRelation rels D _ _
        ((((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) ≫
          D.inverse t -
            𝟙 (((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).obj
              (D.dom t))) i i')
  /-- An entry of `ρ' ≫ ρ - 𝟙`. -/
  | inv_hom (t : D.Index) (j j' : (D.cod t).ι) :
      IsAdjoinInversesRelation rels D _ _
        ((D.inverse t ≫
          ((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) -
            𝟙 (((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).obj
              (D.cod t))) j j')

/-- The relations of the presentation with adjoined inverses (`IsAdjoinInversesRelation`). -/
def adjoinInversesRelations (rels : S.LinearRelations R) (D : S.MatrixFamily R) :
    (S.adjoinInverses D).LinearRelations R :=
  fun _ _ f g ↦ {η | IsAdjoinInversesRelation rels D f g η}

@[simp]
theorem mem_adjoinInversesRelations_iff {rels : S.LinearRelations R} {D : S.MatrixFamily R}
    {x y : (S.adjoinInverses D).LinearFree R} {f g : x ⟶ y} {η : f ⟶ g} :
    η ∈ adjoinInversesRelations rels D f g ↔ IsAdjoinInversesRelation rels D f g η :=
  Iff.rfl

namespace Interpretation

variable {D : S.MatrixFamily R} {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C]
  [LocallyLinear R C]

/-- The matrix of the images of the adjoined generating `2`-morphisms under an interpretation of
`S.adjoinInverses D`. -/
def inverseMatrix (I : (S.adjoinInverses D).Interpretation C) (t : D.Index) :
    ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).obj (D.cod t) ⟶
      ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).obj (D.dom t) :=
  fun j i ↦ I.cell (.inr (.mk t j i))

@[simp]
theorem inverseMatrix_apply (I : (S.adjoinInverses D).Interpretation C) (t : D.Index)
    (j : (D.cod t).ι) (i : (D.dom t).ι) :
    I.inverseMatrix t j i = I.cell (.inr (.mk t j i)) :=
  (rfl)

/-- The linear pseudofunctor induced by an interpretation of `S.adjoinInverses D` sends the matrix
of adjoined generators to the matrix of their images. -/
theorem mapMat_map_inverse (I : (S.adjoinInverses D).Interpretation C) (t : D.Index) :
    ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.inverse t) = I.inverseMatrix t := by
  ext j i
  exact (Linearization.lift_map₂_embedding_map₂ I.lift _).trans (lift_map₂_cell I _)

/-- An interpretation of `S.adjoinInverses D` satisfies the relations
`adjoinInversesRelations rels D` exactly when its restriction to `S` satisfies `rels` and the
images of the adjoined generators form a two-sided inverse of the image of each matrix of `D`. -/
theorem satisfies_adjoinInversesRelations_iff {rels : S.LinearRelations R}
    (I : (S.adjoinInverses D).Interpretation C) :
    I.Satisfies (adjoinInversesRelations rels D) ↔ I.restrict.Satisfies rels ∧ ∀ t,
      ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) ≫
          I.inverseMatrix t = 𝟙 _ ∧
        I.inverseMatrix t ≫
          ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) = 𝟙 _ := by
  -- The images of the matrices whose entries are the inverse relations.
  have hom_inv (t : D.Index) : ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map
      (((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) ≫
        D.inverse t - 𝟙 _) =
      ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) ≫
        I.inverseMatrix t - 𝟙 _ := by
    rw [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id, mapMat_map_linearInclusion,
      mapMat_map_inverse]
    -- The two identity matrices are over the same family of 1-morphisms of `C`, up to unfolding
    -- the inclusion.
    rfl
  have inv_hom (t : D.Index) : ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map
      (D.inverse t ≫
        ((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) -
          𝟙 _) =
      I.inverseMatrix t ≫
        ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) - 𝟙 _ := by
    rw [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id, mapMat_map_linearInclusion,
      mapMat_map_inverse]
    -- The two identity matrices are over the same family of 1-morphisms of `C`, up to unfolding
    -- the inclusion.
    rfl
  rw [satisfies_iff, satisfies_iff]
  constructor
  · intro h
    refine ⟨fun x y f g η hη ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
    · rw [← linearLift_map₂_linearInclusion]
      exact h _ (mem_adjoinInversesRelations_iff.2 (.of hη))
    · refine sub_eq_zero.1 ((hom_inv t).symm.trans ?_)
      ext i i'
      exact h _ (mem_adjoinInversesRelations_iff.2 (.hom_inv t i i'))
    · refine sub_eq_zero.1 ((inv_hom t).symm.trans ?_)
      ext j j'
      exact h _ (mem_adjoinInversesRelations_iff.2 (.inv_hom t j j'))
  · rintro ⟨h, h'⟩ x y f g η hη
    rcases mem_adjoinInversesRelations_iff.1 hη with ⟨hrel⟩ | ⟨t, i, i'⟩ | ⟨t, j, j'⟩
    · rw [linearLift_map₂_linearInclusion]
      exact h _ hrel
    · exact Mat_.hom_ext_iff.1 ((hom_inv t).trans (sub_eq_zero.2 (h' t).1)) i i'
    · exact Mat_.hom_ext_iff.1 ((inv_hom t).trans (sub_eq_zero.2 (h' t).2)) j j'

/-- The images of the adjoined generating `2`-morphisms determined by an interpretation of `S` which
sends each matrix of `D` to an isomorphism: the entries of the inverse matrices. -/
def inverseCells (I : S.Interpretation C)
    (h : ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))) :
    ∀ {a b : S.Obj} {p q : Path a b}, D.InverseCell p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval)
  | _, _, _, _, .mk t j i =>
    haveI := h t
    inv (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t)) j i

@[simp]
theorem inverseCells_mk (I : S.Interpretation C)
    (h : ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))) (t : D.Index)
    (j : (D.cod t).ι) (i : (D.dom t).ι) :
    inverseCells I h (.mk t j i) =
      haveI := h t
      inv (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t)) j i :=
  (rfl)

/-- Extending by the entries of the inverse matrices makes the matrices of adjoined generators the
inverse matrices. -/
theorem inverseMatrix_extend_inverseCells (I : S.Interpretation C)
    (h : ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))) (t : D.Index) :
    (I.extend (inverseCells I h)).inverseMatrix t =
      inv (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t)) := by
  ext j i
  rfl

/-- An interpretation of `S.adjoinInverses D` satisfying the relations is the extension of its
restriction by the entries of the inverse matrices. -/
theorem extend_inverseCells_restrict {rels : S.LinearRelations R}
    (I : (S.adjoinInverses D).Interpretation C) (hI : I.Satisfies (adjoinInversesRelations rels D))
    (h : ∀ t, IsIso (((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))) :
    I.restrict.extend (inverseCells I.restrict h) = I := by
  refine Eq.trans ?_ I.extend_restrict
  congr
  funext a b p q c
  obtain ⟨t, j, i⟩ := c
  have h' := ((satisfies_adjoinInversesRelations_iff I).1 hI).2 t
  exact Mat_.hom_ext_iff.1 (IsIso.inv_eq_of_hom_inv_id h'.1) j i

end Interpretation

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C]

variable (C) in
/-- **Universal property of adjoining inverses.** Interpretations of `S.adjoinInverses D` in a
locally `R`-linear bicategory `C` satisfying `adjoinInversesRelations rels D` are the same as
interpretations of `S` satisfying `rels` whose induced linear pseudofunctor sends each matrix of `D`
to an isomorphism: the images of the adjoined generators are then the entries of the inverse
matrices, which are unique. -/
def adjoinInversesInterpretationEquiv (rels : S.LinearRelations R) (D : S.MatrixFamily R) :
    {I : (S.adjoinInverses D).Interpretation C // I.Satisfies (adjoinInversesRelations rels D)} ≃
      {I : S.Interpretation C // I.Satisfies rels ∧
        ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))} where
  toFun I := ⟨I.val.restrict, (I.val.satisfies_adjoinInversesRelations_iff.1 I.property).1,
    fun t ↦ ⟨I.val.inverseMatrix t, (I.val.satisfies_adjoinInversesRelations_iff.1 I.property).2 t⟩⟩
  invFun I := ⟨I.val.extend (Interpretation.inverseCells I.val I.property.2),
    (Interpretation.satisfies_adjoinInversesRelations_iff _).2 ⟨I.property.1, fun t ↦ by
      rw [Interpretation.inverseMatrix_extend_inverseCells]
      exact ⟨@IsIso.hom_inv_id _ _ _ _ _ (I.property.2 t),
        @IsIso.inv_hom_id _ _ _ _ _ (I.property.2 t)⟩⟩⟩
  left_inv I := Subtype.ext (Interpretation.extend_inverseCells_restrict I.val I.property _)
  right_inv _ := rfl

@[simp]
theorem adjoinInversesInterpretationEquiv_apply_val (rels : S.LinearRelations R)
    (D : S.MatrixFamily R)
    (I : {I : (S.adjoinInverses D).Interpretation C //
      I.Satisfies (adjoinInversesRelations rels D)}) :
    (adjoinInversesInterpretationEquiv C rels D I).val = I.val.restrict :=
  (rfl)

@[simp]
theorem adjoinInversesInterpretationEquiv_symm_apply_val (rels : S.LinearRelations R)
    (D : S.MatrixFamily R)
    (I : {I : S.Interpretation C // I.Satisfies rels ∧
      ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))}) :
    ((adjoinInversesInterpretationEquiv C rels D).symm I).val =
      I.val.extend (Interpretation.inverseCells I.val I.property.2) :=
  (rfl)

/-! ### The presented `2`-category with adjoined inverses -/

namespace Presented

variable (rels : S.LinearRelations R) (D : S.MatrixFamily R)

/-- In the `2`-category presented by `S.adjoinInverses D` and `adjoinInversesRelations rels D`, each
matrix of `D` becomes an isomorphism. -/
theorem isIso_mapMat_map_adjoinInverses (t : D.Index) :
    IsIso ((((addCells.linearInclusion D.InverseCell R).comp
      (quotientFunctor (adjoinInversesRelations rels D))).toPrelaxFunctor.mapMat_ _ _).map
        (D.mat t)) := by
  -- The composite acts on matrices as the quotient functor `Q` after the inclusion `ι`.
  let Q := (quotientFunctor (adjoinInversesRelations rels D)).toPrelaxFunctor.mapMat_
    ((addCells.linearInclusion D.InverseCell R).obj ⟨⟨D.src t⟩⟩)
    ((addCells.linearInclusion D.InverseCell R).obj ⟨⟨D.tgt t⟩⟩)
  let ι := (addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_
    ⟨⟨D.src t⟩⟩ ⟨⟨D.tgt t⟩⟩
  have hom_inv : Q.map (ι.map (D.mat t) ≫ D.inverse t) = Q.map (𝟙 _) := by
    ext i i'
    exact map₂_eq (mem_adjoinInversesRelations_iff.2 (.hom_inv t i i'))
  have inv_hom : Q.map (D.inverse t ≫ ι.map (D.mat t)) = Q.map (𝟙 _) := by
    ext j j'
    exact map₂_eq (mem_adjoinInversesRelations_iff.2 (.inv_hom t j j'))
  exact ⟨Q.map (D.inverse t),
    (Q.map_comp _ _).symm.trans (hom_inv.trans (Q.map_id _)),
    (Q.map_comp _ _).symm.trans (inv_hom.trans (Q.map_id _))⟩

end Presented

variable (C) in
/-- **Universal property of the presented `2`-category with adjoined inverses**, in terms of
generators. Locally `R`-linear strict pseudofunctors to a strict locally `R`-linear bicategory `C`
out of the `2`-category presented by `S.adjoinInverses D` and `adjoinInversesRelations rels D` are
the same as interpretations of `S` in `C` satisfying `rels` whose induced linear pseudofunctor sends
each matrix of `D` to an isomorphism. -/
def adjoinInversesEquiv [Bicategory.Strict C] (rels : S.LinearRelations R)
    (D : S.MatrixFamily R) :
    {F : StrictPseudofunctor ((S.adjoinInverses D).Presented (adjoinInversesRelations rels D)) C //
        F.toPrelaxFunctor.LocallyLinear R} ≃
      {I : S.Interpretation C // I.Satisfies rels ∧
        ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))} :=
  (presentedInterpretationEquiv C _).symm.trans (adjoinInversesInterpretationEquiv C rels D)

variable (C) in
/-- **Universal property of the presented `2`-category with adjoined inverses.** Locally
`R`-linear strict pseudofunctors to a strict locally `R`-linear bicategory `C` out of the
`2`-category presented by `S.adjoinInverses D` and `adjoinInversesRelations rels D` are the same as
locally `R`-linear strict pseudofunctors out of the `2`-category presented by `S` and `rels` which
send each matrix of `D` to an isomorphism. -/
def adjoinInversesPresentedEquiv [Bicategory.Strict C] (rels : S.LinearRelations R)
    (D : S.MatrixFamily R) :
    {F : StrictPseudofunctor ((S.adjoinInverses D).Presented (adjoinInversesRelations rels D)) C //
        F.toPrelaxFunctor.LocallyLinear R} ≃
      {F : {F : StrictPseudofunctor (S.Presented rels) C // F.toPrelaxFunctor.LocallyLinear R} //
        ∀ t, have := F.property
          IsIso ((((Presented.quotientFunctor rels).comp F.val).toPrelaxFunctor.mapMat_ _ _).map
            (D.mat t))} :=
  (adjoinInversesEquiv C rels D).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
      (presentedInterpretationEquiv C rels).subtypeEquiv fun I ↦ by
        -- The linear pseudofunctor out of the presented 2-category induced by `I` agrees with
        -- the one induced on the free linear 2-category, on classes of 2-morphisms.
        have e := presentedInterpretationEquiv_apply_val rels I
        generalize presentedInterpretationEquiv C rels I = F at e ⊢
        obtain ⟨F, hF⟩ := F
        subst e
        exact Iff.rfl

@[simp]
theorem adjoinInversesEquiv_apply_val [Bicategory.Strict C] (rels : S.LinearRelations R)
    (D : S.MatrixFamily R)
    (F : {F : StrictPseudofunctor ((S.adjoinInverses D).Presented (adjoinInversesRelations rels D))
      C // F.toPrelaxFunctor.LocallyLinear R}) :
    (adjoinInversesEquiv C rels D F).val = (Interpretation.ofStrictPseudofunctor
      ((Linearization.embedding R).comp ((Presented.quotientFunctor _).comp F.val))).restrict := by
  simp [adjoinInversesEquiv]

end TauCeti.TwoComputad
