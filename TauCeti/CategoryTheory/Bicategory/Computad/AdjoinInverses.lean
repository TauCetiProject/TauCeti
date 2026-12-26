/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Computad.AddCells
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

Rouquier's Kac–Moody `2`-category is defined in this way. It is presented by the quiver Hecke
relations and the relations making `F_i` right adjoint to `E_i`, with inverses adjoined to
`E_i F_j ⟶ F_j E_i` for `i ≠ j`, and to `E_i F_i ⟶ F_i E_i ⊕ 𝟙^(⊕ n)` for `n ≥ 0` or
`E_i F_i ⊕ 𝟙^(⊕ -n) ⟶ F_i E_i` for `n ≤ 0`, where `n` is the pairing of the weight with the `i`-th
simple coroot.

The generators are adjoined with `TauCeti.TwoComputad.addCells`, and interpretations are compared by
restriction along the inclusion of free `2`-categories.

## Main definitions

* `TauCeti.TwoComputad.MatrixFamily`: a family of matrices of `2`-morphisms of the free linear
  `2`-category.
* `TauCeti.TwoComputad.adjoinInverses`, `TauCeti.TwoComputad.adjoinInversesRelations`: the
  generators and relations with adjoined inverses.
* `TauCeti.TwoComputad.Presented.adjoinInversesFunctor`: the canonical strict pseudofunctor from the
  presented `2`-category to the one with adjoined inverses.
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
* `TauCeti.TwoComputad.adjoinInversesPresentedEquiv_apply_val`,
  `TauCeti.TwoComputad.adjoinInversesPresentedEquiv_symm_map₂_cell_heq`: the universal property is
  restriction along `Presented.adjoinInversesFunctor`, and its inverse sends the adjoined generators
  to the entries of the inverse matrices.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §4.1.3: the Kac–Moody `2`-category
  is obtained by adjoining inverses to a family of maps.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, Math. Ann. **364** (2016),
  Definition 1.1 and (1.7)–(1.9): the inversion relations in Rouquier's definition.
-/

public noncomputable section

universe w' w w₂ v v₂ u u₂

namespace TauCeti.TwoComputad

open CategoryTheory Bicategory Quiver TauCeti.Bicategory

variable (S : TwoComputad.{w, v, u})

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
@[simp]
theorem mapMat_map_inverse (I : (S.adjoinInverses D).Interpretation C) (t : D.Index) :
    ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.inverse t) = I.inverseMatrix t := by
  ext j i
  -- The entries of the image are the images of the entries (`Functor.mapMatOfUniverse_map`).
  exact (congrArg (I.linearLift R).map₂ (D.inverse_apply t j i)).trans <|
    (Linearization.lift_map₂_embedding_map₂ I.lift _).trans <|
      (lift_map₂_cell I _).trans (I.inverseMatrix_apply t j i).symm

/-- An additive functor sends the difference of a composite and the identity to the difference of
the composite of the images and the identity. -/
private theorem map_comp_sub_id {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (F : A ⥤ B) [F.Additive] {X Y : A} (f : X ⟶ Y) (g : Y ⟶ X) :
    F.map (f ≫ g - 𝟙 X) = F.map f ≫ F.map g - 𝟙 (F.obj X) := by
  rw [F.map_sub, F.map_comp, F.map_id]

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
  -- The images of the matrices whose entries are the inverse relations. The families of
  -- `1`-morphisms on the two sides agree by `mapMat_obj_linearInclusion`. That lemma cannot be used
  -- to rewrite, since the types of the matrices mention the families, so the two sides are matched
  -- up to this definitional equality.
  have hom_inv (t : D.Index) : ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map
      (((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) ≫
        D.inverse t - 𝟙 _) =
      ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) ≫
        I.inverseMatrix t - 𝟙 _ :=
    (map_comp_sub_id _ _ _).trans <|
      congrArg₂ (· ≫ · - 𝟙 _) (mapMat_map_linearInclusion I _) (mapMat_map_inverse I t)
  have inv_hom (t : D.Index) : ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map
      (D.inverse t ≫
        ((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) -
          𝟙 _) =
      I.inverseMatrix t ≫
        ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t) - 𝟙 _ :=
    (map_comp_sub_id _ _ _).trans <|
      congrArg₂ (· ≫ · - 𝟙 _) (mapMat_map_inverse I t) (mapMat_map_linearInclusion I _)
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
@[simp]
theorem inverseMatrix_extend_inverseCells (I : S.Interpretation C)
    (h : ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))) (t : D.Index) :
    (I.extend (inverseCells I h)).inverseMatrix t =
      inv (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t)) := by
  ext j i
  -- The restriction of the extension is `I` (`restrict_extend`), so both matrices have entries in
  -- the same types; the entry on the left is the value of the extension on an adjoined generator.
  exact (inverseMatrix_apply _ t j i).trans
    ((extend_cell_inr I (inverseCells I h) _).trans (inverseCells_mk I h t j i))

/-- The extension by the entries of the inverse matrices of an interpretation of `S` which satisfies
`rels` satisfies the relations with adjoined inverses. -/
theorem satisfies_extend_inverseCells {rels : S.LinearRelations R} (I : S.Interpretation C)
    (hI : I.Satisfies rels)
    (h : ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))) :
    (I.extend (inverseCells I h)).Satisfies (adjoinInversesRelations rels D) :=
  (satisfies_adjoinInversesRelations_iff _).2 ⟨by rwa [restrict_extend], fun t ↦ by
    have := h t
    rw [inverseMatrix_extend_inverseCells]
    -- The goal is about the restriction of the extension, which is `I` (`restrict_extend`).
    exact ⟨IsIso.hom_inv_id (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t)),
      IsIso.inv_hom_id (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))⟩⟩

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
  exact (inverseCells_mk _ h t j i).trans
    ((Mat_.hom_ext_iff.1 (IsIso.inv_eq_of_hom_inv_id h'.1) j i).trans (inverseMatrix_apply I t j i))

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
    Interpretation.satisfies_extend_inverseCells I.val I.property.1 I.property.2⟩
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

/-- In the `2`-category presented by `S.adjoinInverses D` and `adjoinInversesRelations rels D`, the
matrix of adjoined generators is a right inverse of the image of the matrix of `D`. -/
@[reassoc (attr := simp)]
theorem mapMat_map_adjoinInverses_comp_inverse (t : D.Index) :
    ((quotientFunctor (adjoinInversesRelations rels D)).toPrelaxFunctor.mapMat_ _ _).map
        (((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t)) ≫
      ((quotientFunctor (adjoinInversesRelations rels D)).toPrelaxFunctor.mapMat_ _ _).map
        (D.inverse t) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
  exact mapMat_map_eq fun i i' ↦ mem_adjoinInversesRelations_iff.2 (.hom_inv t i i')

/-- In the `2`-category presented by `S.adjoinInverses D` and `adjoinInversesRelations rels D`, the
matrix of adjoined generators is a left inverse of the image of the matrix of `D`. -/
@[reassoc (attr := simp)]
theorem mapMat_map_inverse_comp_adjoinInverses (t : D.Index) :
    ((quotientFunctor (adjoinInversesRelations rels D)).toPrelaxFunctor.mapMat_ _ _).map
        (D.inverse t) ≫
      ((quotientFunctor (adjoinInversesRelations rels D)).toPrelaxFunctor.mapMat_ _ _).map
        (((addCells.linearInclusion D.InverseCell R).toPrelaxFunctor.mapMat_ _ _).map
          (D.mat t)) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
  exact mapMat_map_eq fun j j' ↦ mem_adjoinInversesRelations_iff.2 (.inv_hom t j j')

/-- In the `2`-category presented by `S.adjoinInverses D` and `adjoinInversesRelations rels D`, each
matrix of `D` becomes an isomorphism. -/
instance isIso_mapMat_map_adjoinInverses (t : D.Index) :
    IsIso ((((addCells.linearInclusion D.InverseCell R).comp
      (quotientFunctor (adjoinInversesRelations rels D))).toPrelaxFunctor.mapMat_ _ _).map
        (D.mat t)) := by
  have h := PrelaxFunctor.mapMat_comp_map (addCells.linearInclusion D.InverseCell R).toPrelaxFunctor
    (quotientFunctor (adjoinInversesRelations rels D)).toPrelaxFunctor (D.mat t)
  exact h ▸ ⟨_, mapMat_map_adjoinInverses_comp_inverse rels D t,
    mapMat_map_inverse_comp_adjoinInverses rels D t⟩

/-- The canonical strict pseudofunctor from the `2`-category presented by `S` and `rels` to the one
obtained by adjoining inverses to the matrices of `D`, induced by the inclusion of generators. -/
@[expose, implicit_reducible]
def adjoinInversesFunctor : StrictPseudofunctor (S.Presented rels)
    ((S.adjoinInverses D).Presented (adjoinInversesRelations rels D)) :=
  (TwoIdeal.span rels).strictLift
    ((addCells.linearInclusion D.InverseCell R).comp
      (quotientFunctor (adjoinInversesRelations rels D)))
    ((Pseudofunctor.span_le_kerTwoIdeal_iff _).2 fun _ _ _ _ _ hη ↦
      map₂_eq_zero (mem_adjoinInversesRelations_iff.2 (.of hη)))

instance : (adjoinInversesFunctor rels D).toPrelaxFunctor.LocallyLinear R :=
  (TwoIdeal.span rels).strictLift_locallyLinear R _ _

/-- The canonical strict pseudofunctor restricts to the inclusion of free linear `2`-categories. -/
@[simp]
theorem quotientFunctor_comp_adjoinInversesFunctor :
    (quotientFunctor rels).comp (adjoinInversesFunctor rels D) =
      (addCells.linearInclusion D.InverseCell R).comp
        (quotientFunctor (adjoinInversesRelations rels D)) :=
  (TwoIdeal.span rels).quotientFunctor_comp_strictLift _ _

@[simp]
theorem adjoinInversesFunctor_obj (x : S.LinearFree R) :
    (adjoinInversesFunctor rels D).obj ((quotientFunctor rels).obj x) =
      (quotientFunctor (adjoinInversesRelations rels D)).obj
        ((addCells.linearInclusion D.InverseCell R).obj x) :=
  rfl

@[simp]
theorem adjoinInversesFunctor_map {x y : S.LinearFree R} (f : x ⟶ y) :
    (adjoinInversesFunctor rels D).map ((quotientFunctor rels).map f) =
      (quotientFunctor (adjoinInversesRelations rels D)).map
        ((addCells.linearInclusion D.InverseCell R).map f) :=
  rfl

/-- On classes of `2`-morphisms, the canonical strict pseudofunctor is the inclusion of free linear
`2`-categories. -/
@[simp]
theorem adjoinInversesFunctor_map₂ {x y : S.LinearFree R} {f g : x ⟶ y} (η : f ⟶ g) :
    (adjoinInversesFunctor rels D).map₂ ((quotientFunctor rels).map₂ η) =
      (quotientFunctor (adjoinInversesRelations rels D)).map₂
        ((addCells.linearInclusion D.InverseCell R).map₂ η) :=
  rfl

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

@[simp]
theorem adjoinInversesEquiv_symm_apply_val [Bicategory.Strict C] (rels : S.LinearRelations R)
    (D : S.MatrixFamily R)
    (I : {I : S.Interpretation C // I.Satisfies rels ∧
      ∀ t, IsIso (((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t))}) :
    ((adjoinInversesEquiv C rels D).symm I).val = Interpretation.strictPresentedLift
      (I.val.satisfies_extend_inverseCells I.property.1 I.property.2) := by
  rw [adjoinInversesEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    presentedInterpretationEquiv_apply_val]
  -- Both sides lift the same interpretation (`adjoinInversesInterpretationEquiv_symm_apply_val`),
  -- with two proofs that it satisfies the relations.
  rfl

private theorem strictLinearLift_adjoinInversesEquiv_apply [Bicategory.Strict C]
    (rels : S.LinearRelations R) (D : S.MatrixFamily R)
    (F : {F : StrictPseudofunctor ((S.adjoinInverses D).Presented (adjoinInversesRelations rels D))
      C // F.toPrelaxFunctor.LocallyLinear R}) :
    (adjoinInversesEquiv C rels D F).val.strictLinearLift R =
      (addCells.linearInclusion D.InverseCell R).comp
        ((Presented.quotientFunctor (adjoinInversesRelations rels D)).comp F.val) := by
  have := F.property
  rw [adjoinInversesEquiv_apply_val, ← Interpretation.linearInclusion_comp_strictLinearLift,
    Interpretation.strictLinearLift, Interpretation.strictLift_ofStrictPseudofunctor,
    Linearization.strictLift_embedding_comp]

/-- The strict pseudofunctor out of `S.Presented rels` corresponding to `F` is the restriction of
`F` along the canonical strict pseudofunctor `Presented.adjoinInversesFunctor rels D`. -/
@[simp]
theorem adjoinInversesPresentedEquiv_apply_val [Bicategory.Strict C]
    (rels : S.LinearRelations R) (D : S.MatrixFamily R)
    (F : {F : StrictPseudofunctor ((S.adjoinInverses D).Presented (adjoinInversesRelations rels D))
      C // F.toPrelaxFunctor.LocallyLinear R}) :
    (adjoinInversesPresentedEquiv C rels D F).val.val =
      (Presented.adjoinInversesFunctor rels D).comp F.val := by
  have h : (adjoinInversesPresentedEquiv C rels D F).val.val =
      Interpretation.strictPresentedLift (adjoinInversesEquiv C rels D F).property.1 :=
    presentedInterpretationEquiv_apply_val rels _
  apply TwoIdeal.strictPseudofunctor_ext
  rw [h, TwoIdeal.quotientFunctor_comp_strictLift, strictLinearLift_adjoinInversesEquiv_apply,
    ← StrictPseudofunctor.comp_assoc, ← StrictPseudofunctor.comp_assoc,
    Presented.quotientFunctor_comp_adjoinInversesFunctor]

/-- The strict pseudofunctor out of the presentation with adjoined inverses corresponding to `G`
restricts to `G` along the canonical strict pseudofunctor
`Presented.adjoinInversesFunctor rels D`. -/
@[simp]
theorem adjoinInversesFunctor_comp_adjoinInversesPresentedEquiv_symm_apply [Bicategory.Strict C]
    (rels : S.LinearRelations R) (D : S.MatrixFamily R)
    (G : {F : {F : StrictPseudofunctor (S.Presented rels) C // F.toPrelaxFunctor.LocallyLinear R} //
      ∀ t, have := F.property
        IsIso ((((Presented.quotientFunctor rels).comp F.val).toPrelaxFunctor.mapMat_ _ _).map
          (D.mat t))}) :
    (Presented.adjoinInversesFunctor rels D).comp
        ((adjoinInversesPresentedEquiv C rels D).symm G).val = G.val.val := by
  rw [← adjoinInversesPresentedEquiv_apply_val, Equiv.apply_symm_apply]

omit [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C] in
private theorem inv_mapMat_map_apply_heq {F G : StrictPseudofunctor (S.LinearFree R) C}
    [F.toPrelaxFunctor.LocallyAdditive] [G.toPrelaxFunctor.LocallyAdditive] (h : F = G)
    {x y : S.LinearFree R} {M N : Mat_ (x ⟶ y)} (η : M ⟶ N)
    [IsIso ((F.toPrelaxFunctor.mapMat_ x y).map η)] [IsIso ((G.toPrelaxFunctor.mapMat_ x y).map η)]
    (j : N.ι) (i : M.ι) :
    HEq (inv ((F.toPrelaxFunctor.mapMat_ x y).map η) j i)
      (inv ((G.toPrelaxFunctor.mapMat_ x y).map η) j i) := by
  subst h
  rfl

/-- The strict pseudofunctor out of the presentation with adjoined inverses corresponding to `G`
sends the adjoined generators to the entries of the inverses of the images under `G` of the matrices
of `D`, up to the equalities of their boundaries. -/
theorem adjoinInversesPresentedEquiv_symm_map₂_cell_heq [Bicategory.Strict C]
    (rels : S.LinearRelations R) (D : S.MatrixFamily R)
    (G : {F : {F : StrictPseudofunctor (S.Presented rels) C // F.toPrelaxFunctor.LocallyLinear R} //
      ∀ t, have := F.property
        IsIso ((((Presented.quotientFunctor rels).comp F.val).toPrelaxFunctor.mapMat_ _ _).map
          (D.mat t))}) (t : D.Index) (j : (D.cod t).ι) (i : (D.dom t).ι) :
    have := G.val.property
    have := G.property t
    HEq (((adjoinInversesPresentedEquiv C rels D).symm G).val.map₂
        (Presented.cell (S := S.adjoinInverses D) (adjoinInversesRelations rels D)
          (.inr (.mk t j i))))
      (inv ((((Presented.quotientFunctor rels).comp G.val.val).toPrelaxFunctor.mapMat_ _ _).map
        (D.mat t)) j i) := by
  have := G.val.property
  have := G.property t
  -- `F` is the extension of its restriction `I` to `S` by the entries of the inverse matrices.
  let F := (adjoinInversesPresentedEquiv C rels D).symm G
  let I := adjoinInversesEquiv C rels D F
  have : IsIso (((I.val.strictLinearLift R).toPrelaxFunctor.mapMat_ _ _).map (D.mat t)) :=
    I.property.2 t
  have hF : F.val = Interpretation.strictPresentedLift
      (I.val.satisfies_extend_inverseCells I.property.1 I.property.2) := by
    rw [← adjoinInversesEquiv_symm_apply_val, Equiv.symm_apply_apply]
  have hI : I.val.strictLinearLift R = (Presented.quotientFunctor rels).comp G.val.val := by
    rw [strictLinearLift_adjoinInversesEquiv_apply, ← StrictPseudofunctor.comp_assoc,
      ← Presented.quotientFunctor_comp_adjoinInversesFunctor, StrictPseudofunctor.comp_assoc,
      adjoinInversesFunctor_comp_adjoinInversesPresentedEquiv_symm_apply]
  refine (congr_arg_heq (fun K : StrictPseudofunctor _ C ↦ K.map₂ (Presented.cell
    (S := S.adjoinInverses D) (adjoinInversesRelations rels D) (.inr (.mk t j i)))) hF).trans ?_
  refine HEq.trans (heq_of_eq ?_) (inv_mapMat_map_apply_heq hI (D.mat t) j i)
  -- The lift to the presented `2`-category takes the value of the extension on the generator.
  exact (Linearization.lift_map₂_embedding_map₂ (R := R) (Interpretation.lift _) _).trans
    ((Interpretation.lift_map₂_cell _ _).trans
      (Interpretation.inverseCells_mk I.val I.property.2 t j i))

end TauCeti.TwoComputad
