/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Computad.Presentation
public import TauCeti.CategoryTheory.Preadditive.Mat

/-!
# Adjoining inverses of matrices of 2-morphisms to a linear 2-category

Let `S` be a `2`-computad and `R` a commutative ring. A matrix `M` of `2`-morphisms of the free
strict `R`-linear `2`-category on `S`, from a finite family of paths to another, stands for a
`2`-morphism between their formal direct sums. Given a presentation `rels` of a linear `2`-category
on the generators `S` and a family `M` of such matrices, this file constructs the presentation
of the linear `2`-category in which every `M j` has been made invertible: there is one new
generating `2`-morphism for each entry of a matrix in the opposite direction, and the new relations
say, entry by entry, that this matrix is a two-sided inverse of `M j`.

Linear `2`-functors out of the resulting `2`-category are the linear `2`-functors out of the
original one which send every `M j` to an invertible matrix. No structure has to be chosen for the
inverses, because inverses are unique. Direct sums need not exist in the target: a matrix of
`2`-morphisms is invertible when it is so in the category `CategoryTheory.Mat_` of matrices over the
hom-category, and if the hom-category has finite biproducts this means that the `2`-morphism between
biproducts with these components is invertible.

Rouquier's definition of the Kac–Moody `2`-category imposes the `sl₂` relations in this way, by
inverting matrices such as `E F 1_λ ⟶ F E 1_λ ⊕ 1_λ ⊕ ⋯ ⊕ 1_λ`.

## Main definitions

* `TauCeti.TwoComputad.CellMatrix`: matrices of `2`-morphisms of the free linear `2`-category, with
  their images `TauCeti.TwoComputad.CellMatrix.map` under a prelax functor.
* `TauCeti.TwoComputad.adjoinInverses`, `TauCeti.TwoComputad.adjoinInversesRelations`: the
  generators and the relations of the presentation with inverses adjoined.
* `TauCeti.TwoComputad.adjoinInversesInterpretationEquiv`,
  `TauCeti.TwoComputad.adjoinInversesEquiv`: the universal property, for interpretations in an
  arbitrary locally linear bicategory and for strict pseudofunctors.

## Main results

* `TauCeti.TwoComputad.CellMatrix.isIso_map_iff_isIso_biproductMatrix`: invertibility of a matrix
  in terms of biproducts.
* `TauCeti.TwoComputad.Presented.isIso_map_adjoinInverses`: the matrices are invertible in the
  presented `2`-category with inverses adjoined.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §2 and §4.1.3.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350, Definition 1.1.
-/

public noncomputable section

universe w' w w₂ w₃ v v₂ v₃ u u₂ u₃ t

namespace TauCeti.TwoComputad

open CategoryTheory Bicategory Quiver TauCeti.Bicategory

section Matrices

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  (F : PrelaxFunctor B C) [F.LocallyAdditive] {a b : B}

/-- The entrywise image of a matrix of `2`-morphisms. This is `(F.mapFunctor a b).mapMat_.map f`,
but `CategoryTheory.Functor.mapMat_` requires both categories to have morphisms in one universe. -/
private abbrev mapMat {X Y : Mat_ (a ⟶ b)} (f : X ⟶ Y) :
    (⟨X.ι, fun i ↦ F.map (X.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b)) ⟶ ⟨Y.ι, fun k ↦ F.map (Y.X k)⟩ :=
  fun i k ↦ F.map₂ (f i k)

private theorem map₂_mat_comp {X Y Z : Mat_ (a ⟶ b)} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    F.map₂ ((f ≫ g) i k) = ∑ j, F.map₂ (f i j) ≫ F.map₂ (g j k) :=
  ((F.mapFunctor a b).map_sum _ _).trans <|
    Finset.sum_congr rfl fun _ _ ↦ F.map₂_comp _ _

private theorem map₂_mat_id (X : Mat_ (a ⟶ b)) (i j : X.ι) :
    F.map₂ ((𝟙 X : X ⟶ X) i j) =
      (𝟙 (⟨X.ι, fun i ↦ F.map (X.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b)) : _ ⟶ _) i j := by
  by_cases h : i = j
  · subst h
    exact (congrArg F.map₂ (Mat_.id_apply_self X i)).trans <|
      (F.map₂_id _).trans (Mat_.id_apply_self (⟨X.ι, fun i ↦ F.map (X.X i)⟩ : Mat_ _) i).symm
  · exact (congrArg F.map₂ (Mat_.id_apply_of_ne X i j h)).trans <|
      (PrelaxFunctor.LocallyAdditive.map₂_zero F _ _).trans
        (Mat_.id_apply_of_ne (⟨X.ι, fun i ↦ F.map (X.X i)⟩ : Mat_ _) i j h).symm

/-- A locally additive functor kills the entries of `f ≫ g - 𝟙` exactly when the images of the
matrices `f` and `g` compose to the identity. -/
private theorem map₂_comp_sub_id_eq_zero_iff {X Y : Mat_ (a ⟶ b)} (f : X ⟶ Y) (g : Y ⟶ X) :
    (∀ i i', F.map₂ ((f ≫ g) i i' - (𝟙 X : X ⟶ X) i i') = 0) ↔
      mapMat F f ≫ mapMat F g = 𝟙 _ := by
  rw [Mat_.hom_ext_iff]
  refine forall₂_congr fun i i' ↦ ?_
  have h : F.map₂ ((f ≫ g) i i' - (𝟙 X : X ⟶ X) i i') =
      F.map₂ ((f ≫ g) i i') - F.map₂ ((𝟙 X : X ⟶ X) i i') := (F.mapFunctor a b).map_sub
  rw [h, sub_eq_zero, map₂_mat_comp, map₂_mat_id]
  rfl

private theorem mapMat_comp_eq_id {X Y : Mat_ (a ⟶ b)} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 X) : mapMat F f ≫ mapMat F g = 𝟙 _ :=
  (map₂_comp_sub_id_eq_zero_iff F f g).1 fun i i' ↦
    (congrArg F.map₂ (sub_eq_zero.2 congr($h i i'))).trans
      (PrelaxFunctor.LocallyAdditive.map₂_zero F _ _)

end Matrices

/-- A matrix of `2`-morphisms of the free strict `R`-linear `2`-category on `S`, from a finite
family of paths of generating `1`-morphisms to another, all with the same endpoints. It stands for a
`2`-morphism from the formal direct sum of the paths `source i` to that of the paths `target k`. -/
structure CellMatrix (R : Type w') [CommRing R] (S : TwoComputad.{w, v, u}) where
  /-- The common domain of the paths. -/
  {dom : S.Obj}
  /-- The common codomain of the paths. -/
  {cod : S.Obj}
  /-- The index type of the source paths. -/
  {ι : Type}
  /-- The index type of the target paths. -/
  {κ : Type}
  [fintypeι : Fintype ι]
  [fintypeκ : Fintype κ]
  /-- The source paths. -/
  source : ι → Path dom cod
  /-- The target paths. -/
  target : κ → Path dom cod
  /-- The entries of the matrix. -/
  entry : ∀ i k, LinearFree.ofPath R (source i) ⟶ LinearFree.ofPath R (target k)

namespace CellMatrix

attribute [instance] fintypeι fintypeκ

variable {R : Type w'} [CommRing R] {S : TwoComputad.{w, v, u}} (M : CellMatrix R S)
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]

/-- The image of a matrix of `2`-morphisms under a prelax functor, as a morphism in the category of
matrices over a hom-category of the target. -/
@[expose]
def map (F : PrelaxFunctor (S.LinearFree R) C) :
    (⟨M.ι, fun i ↦ F.map (LinearFree.ofPath R (M.source i))⟩ :
      Mat_ (F.obj ⟨⟨M.dom⟩⟩ ⟶ F.obj ⟨⟨M.cod⟩⟩)) ⟶
      ⟨M.κ, fun k ↦ F.map (LinearFree.ofPath R (M.target k))⟩ :=
  fun i k ↦ F.map₂ (M.entry i k)

@[simp]
theorem map_apply (F : PrelaxFunctor (S.LinearFree R) C) (i : M.ι) (k : M.κ) :
    M.map F i k = F.map₂ (M.entry i k) := rfl

/-- A locally additive functor preserves invertibility of the image of a matrix. -/
theorem isIso_map_comp {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, Preadditive (a ⟶ b)]
    (F : PrelaxFunctor (S.LinearFree R) C) (G : PrelaxFunctor C D) [G.LocallyAdditive]
    [IsIso (M.map F)] : IsIso (M.map (F.comp G)) :=
  ⟨mapMat G (inv (M.map F)), mapMat_comp_eq_id G (IsIso.hom_inv_id (M.map F)),
    mapMat_comp_eq_id G (IsIso.inv_hom_id (M.map F))⟩

open Limits in
/-- If the hom-category of the target has finite biproducts, a matrix of `2`-morphisms is sent to an
invertible matrix exactly when the `2`-morphism between biproducts with these components is
invertible. -/
theorem isIso_map_iff_isIso_biproductMatrix (F : PrelaxFunctor (S.LinearFree R) C)
    [HasFiniteBiproducts (F.obj ⟨⟨M.dom⟩⟩ ⟶ F.obj ⟨⟨M.cod⟩⟩)] :
    IsIso (M.map F) ↔ IsIso (biproduct.matrix fun i k ↦ F.map₂ (M.entry i k)) := by
  let L := 𝟭 (F.obj ⟨⟨M.dom⟩⟩ ⟶ F.obj ⟨⟨M.cod⟩⟩)
  have hL : L.liftToBiproducts.FullyFaithful := (Functor.FullyFaithful.id _).liftToBiproducts
  have := hL.full
  have := hL.faithful
  rw [← isIso_iff_of_reflects_iso _ L.liftToBiproducts]
  have h := L.liftToBiproducts_map (M.map F)
  rw [← isIso_comp_left_iff (L.liftToBiproductsObjIso _).inv,
    ← isIso_comp_right_iff _ (L.liftToBiproductsObjIso _).hom, Category.assoc, h]
  rfl

/-- The `1 × 1` matrix with a given `2`-morphism as its entry. -/
@[expose, simps]
def of {a b : S.Obj} {p q : Path a b} (η : LinearFree.ofPath R p ⟶ LinearFree.ofPath R q) :
    CellMatrix R S where
  ι := PUnit
  κ := PUnit
  source _ := p
  target _ := q
  entry _ _ := η

/-- A `1 × 1` matrix is sent to an invertible matrix exactly when its entry is sent to an invertible
`2`-morphism. -/
@[simp]
theorem isIso_map_of_iff {a b : S.Obj} {p q : Path a b}
    (η : LinearFree.ofPath R p ⟶ LinearFree.ofPath R q) (F : PrelaxFunctor (S.LinearFree R) C) :
    IsIso ((of η).map F) ↔ IsIso (F.map₂ η) :=
  isIso_iff_of_reflects_iso (F.map₂ η) (Mat_.embedding (F.obj ⟨⟨a⟩⟩ ⟶ F.obj ⟨⟨b⟩⟩))

end CellMatrix

/-! ### The presentation with inverses adjoined -/

section Presentation

variable {R : Type w'} [CommRing R] {S : TwoComputad.{w, v, u}}

namespace CellMatrix

/-- The formal direct sum of the source paths of a matrix. -/
abbrev sourceObj (M : CellMatrix R S) :
    Mat_ ((⟨⟨M.dom⟩⟩ : S.LinearFree R) ⟶ ⟨⟨M.cod⟩⟩) :=
  ⟨M.ι, fun i ↦ LinearFree.ofPath R (M.source i)⟩

/-- The formal direct sum of the target paths of a matrix. -/
abbrev targetObj (M : CellMatrix R S) :
    Mat_ ((⟨⟨M.dom⟩⟩ : S.LinearFree R) ⟶ ⟨⟨M.cod⟩⟩) :=
  ⟨M.κ, fun k ↦ LinearFree.ofPath R (M.target k)⟩

/-- A matrix of `2`-morphisms, as a morphism between formal direct sums of paths. -/
abbrev hom (M : CellMatrix R S) : M.sourceObj ⟶ M.targetObj :=
  M.entry

/-- A matrix of `2`-morphisms over `S`, as one over the `2`-computad with further generating
`2`-morphisms. -/
abbrev addCells (M : CellMatrix R S) (T : ∀ ⦃a b : S.Obj⦄, Path a b → Path a b → Type t) :
    CellMatrix R (S.addCells T) where
  dom := M.dom
  cod := M.cod
  ι := M.ι
  κ := M.κ
  source := M.source
  target := M.target
  entry i k := (LinearFree.inclusion R T).map₂ (M.entry i k)

end CellMatrix

variable {J : Type t} (M : J → CellMatrix R S)

/-- The generating `2`-morphisms of the formal inverses of a family of matrices: for each matrix
`M j`, one from each of its targets to each of its sources. -/
inductive InverseCell : ∀ ⦃a b : S.Obj⦄, Path a b → Path a b → Type t
  /-- The entry of the formal inverse of `M j` from the target `k` to the source `i`. -/
  | mk (j : J) (k : (M j).κ) (i : (M j).ι) : InverseCell ((M j).target k) ((M j).source i)

/-- The `2`-computad `S` together with generating `2`-morphisms for the entries of formal inverses
of the matrices `M j`. -/
abbrev adjoinInverses : TwoComputad.{max w t, v, u} :=
  S.addCells (InverseCell M)

/-- The matrix of new generating `2`-morphisms which becomes the inverse of `M j`. -/
abbrev formalInverse (j : J) : CellMatrix R (adjoinInverses M) where
  dom := (M j).dom
  cod := (M j).cod
  ι := (M j).κ
  κ := (M j).ι
  source := (M j).target
  target := (M j).source
  entry k i := LinearFree.cell (S := adjoinInverses M) R (.inr (.mk j k i))

/-- The relations of the presentation with inverses adjoined: those of the original presentation,
and the entries of the two equations saying that `formalInverse M j` is inverse to `M j`. -/
inductive AdjoinInversesRel (rels : S.LinearRelations R) :
    ∀ ⦃x y : (adjoinInverses M).LinearFree R⦄ ⦃f g : x ⟶ y⦄, (f ⟶ g) → Prop
  /-- The relations of the original presentation. -/
  | of {x y : S.LinearFree R} {f g : x ⟶ y} {η : f ⟶ g} (h : η ∈ rels f g) :
      AdjoinInversesRel rels ((LinearFree.inclusion R (InverseCell M)).map₂ η)
  /-- The formal inverse is a right inverse of `M j`. -/
  | hom_inv_id (j : J) (i i' : (M j).ι) :
      AdjoinInversesRel rels
        ((((M j).addCells (InverseCell M)).hom ≫ (formalInverse M j).hom) i i' -
          (𝟙 ((M j).addCells (InverseCell M)).sourceObj :
            ((M j).addCells (InverseCell M)).sourceObj ⟶ _) i i')
  /-- The formal inverse is a left inverse of `M j`. -/
  | inv_hom_id (j : J) (k k' : (M j).κ) :
      AdjoinInversesRel rels
        (((formalInverse M j).hom ≫ ((M j).addCells (InverseCell M)).hom) k k' -
          (𝟙 (formalInverse M j).sourceObj : (formalInverse M j).sourceObj ⟶ _) k k')

/-- The family of relations `AdjoinInversesRel` of the presentation with inverses adjoined. -/
@[expose]
def adjoinInversesRelations (rels : S.LinearRelations R) : (adjoinInverses M).LinearRelations R :=
  fun _ _ _ _ ↦ {η | AdjoinInversesRel M rels η}

@[simp]
theorem mem_adjoinInversesRelations {rels : S.LinearRelations R}
    {x y : (adjoinInverses M).LinearFree R} {f g : x ⟶ y} {η : f ⟶ g} :
    η ∈ adjoinInversesRelations M rels f g ↔ AdjoinInversesRel M rels η :=
  Iff.rfl

end Presentation

/-! ### The universal property for interpretations -/

variable {R : Type w'} [CommRing R] {S : TwoComputad.{w, v, u}} {J : Type t}
  (M : J → CellMatrix R S) {rels : S.LinearRelations R}
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C]

namespace Interpretation

variable {M}

/-- The matrix of values of an interpretation on the entries of the formal inverse of `M j`. -/
@[expose]
def inverseMatrix (I : (adjoinInverses M).Interpretation C) (j : J) :
    (⟨(M j).κ, fun k ↦ (I.toPrefunctor.mapPath ((M j).target k)).eval⟩ :
      Mat_ (I.obj (M j).dom ⟶ I.obj (M j).cod)) ⟶
      ⟨(M j).ι, fun i ↦ (I.toPrefunctor.mapPath ((M j).source i)).eval⟩ :=
  fun k i ↦ I.cell (.inr (.mk j k i))

omit [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C] in
@[simp]
theorem inverseMatrix_apply (I : (adjoinInverses M).Interpretation C) (j : J) (k : (M j).κ)
    (i : (M j).ι) : I.inverseMatrix j k i = I.cell (.inr (.mk j k i)) := rfl

/-- An interpretation satisfies the relations of the presentation with inverses adjoined exactly
when its restriction satisfies the original relations and sends each `M j` to a matrix whose
two-sided inverse is given by the values on the new generators. -/
theorem satisfies_adjoinInversesRelations_iff (I : (adjoinInverses M).Interpretation C) :
    I.Satisfies (adjoinInversesRelations M rels) ↔ I.restrict.Satisfies rels ∧
      ∀ j, (M j).map (I.restrict.linearLift R).toPrelaxFunctor ≫ I.inverseMatrix j = 𝟙 _ ∧
        I.inverseMatrix j ≫ (M j).map (I.restrict.linearLift R).toPrelaxFunctor = 𝟙 _ := by
  have hM (j : J) :
      mapMat (I.linearLift R).toPrelaxFunctor ((M j).addCells (InverseCell M)).hom =
      (M j).map (I.restrict.linearLift R).toPrelaxFunctor := by
    funext i k
    exact I.linearLift_map₂_inclusion_map₂ R ((M j).entry i k)
  have hN (j : J) : mapMat (I.linearLift R).toPrelaxFunctor (formalInverse M j).hom =
      I.inverseMatrix j := by
    funext k i
    exact (Linearization.lift_map₂_embedding_map₂ _ _).trans (I.lift_map₂_cell _)
  have h₁ (j : J) := (map₂_comp_sub_id_eq_zero_iff (I.linearLift R).toPrelaxFunctor
    ((M j).addCells (InverseCell M)).hom (formalInverse M j).hom).trans
      (Iff.of_eq (congrArg (· = 𝟙 _) (congrArg₂ (· ≫ ·) (hM j) (hN j))))
  have h₂ (j : J) := (map₂_comp_sub_id_eq_zero_iff (I.linearLift R).toPrelaxFunctor
    (formalInverse M j).hom ((M j).addCells (InverseCell M)).hom).trans
      (Iff.of_eq (congrArg (· = 𝟙 _) (congrArg₂ (· ≫ ·) (hN j) (hM j))))
  rw [satisfies_iff, satisfies_iff]
  constructor
  · refine fun h ↦ ⟨fun x y f g η hη ↦ ?_, fun j ↦ ⟨(h₁ j).1 fun i i' ↦ ?_, (h₂ j).1 fun k k' ↦ ?_⟩⟩
    · exact (I.linearLift_map₂_inclusion_map₂ R η).symm.trans (h _ (.of hη))
    · exact h _ (.hom_inv_id j i i')
    · exact h _ (.inv_hom_id j k k')
  · rintro ⟨h, h'⟩ _ _ _ _ _ (hη | ⟨j, i, i'⟩ | ⟨j, k, k'⟩)
    · exact (I.linearLift_map₂_inclusion_map₂ R _).trans (h _ hη)
    · exact (h₁ j).2 (h' j).1 i i'
    · exact (h₂ j).2 (h' j).2 k k'

variable (M) in
/-- The extension of an interpretation which sends each `M j` to an invertible matrix, by the
entries of the inverses. -/
-- The object and arrow maps must compute in the types of `2`-morphisms, as for `extend`.
@[expose, implicit_reducible]
def extendInverses (I : S.Interpretation C)
    [∀ j, IsIso ((M j).map (I.linearLift R).toPrelaxFunctor)] :
    (adjoinInverses M).Interpretation C :=
  I.extend fun _ _ _ _ τ ↦ match τ with
    | .mk j k i => inv ((M j).map (I.linearLift R).toPrelaxFunctor) k i

@[simp]
theorem restrict_extendInverses (I : S.Interpretation C)
    [∀ j, IsIso ((M j).map (I.linearLift R).toPrelaxFunctor)] :
    (I.extendInverses M).restrict = I := (rfl)

/-- The extension takes the entries of the inverse matrices as values on the new generators. -/
@[simp]
theorem extendInverses_cell_inr (I : S.Interpretation C)
    [∀ j, IsIso ((M j).map (I.linearLift R).toPrelaxFunctor)] (j : J) (k : (M j).κ)
    (i : (M j).ι) : (I.extendInverses M).cell (.inr (.mk j k i)) =
      inv ((M j).map (I.linearLift R).toPrelaxFunctor) k i := (rfl)

end Interpretation

variable (C) in
/-- **Universal property of adjoining inverses, for interpretations.** Restriction to the generators
`S` is a bijection from interpretations satisfying the relations of the presentation with inverses
adjoined to interpretations of `S` which satisfy the original relations and send each matrix `M j`
to an invertible matrix. The bicategory `C` need not be strict, and its hom-categories need not have
direct sums. -/
def adjoinInversesInterpretationEquiv (rels : S.LinearRelations R) :
    {I : (adjoinInverses M).Interpretation C // I.Satisfies (adjoinInversesRelations M rels)} ≃
      {I : S.Interpretation C // I.Satisfies rels ∧
        ∀ j, IsIso ((M j).map (I.linearLift R).toPrelaxFunctor)} where
  toFun I := ⟨I.val.restrict, by
    obtain ⟨h, h'⟩ := I.val.satisfies_adjoinInversesRelations_iff.1 I.property
    exact ⟨h, fun j ↦ ⟨I.val.inverseMatrix j, h' j⟩⟩⟩
  invFun I := have := I.property.2; ⟨I.val.extendInverses M, by
    exact (Interpretation.satisfies_adjoinInversesRelations_iff _).2 ⟨I.property.1,
      fun j ↦ ⟨IsIso.hom_inv_id ((M j).map (I.val.linearLift R).toPrelaxFunctor),
        IsIso.inv_hom_id ((M j).map (I.val.linearLift R).toPrelaxFunctor)⟩⟩⟩
  left_inv I := by
    obtain ⟨-, h'⟩ := I.val.satisfies_adjoinInversesRelations_iff.1 I.property
    have (j : J) : IsIso ((M j).map (I.val.restrict.linearLift R).toPrelaxFunctor) :=
      ⟨I.val.inverseMatrix j, h' j⟩
    refine Subtype.ext (Eq.trans ?_ I.val.extend_restrict)
    refine congrArg I.val.restrict.extend ?_
    funext _ _ _ _ τ
    obtain ⟨j, k, i⟩ := τ
    exact congr($(IsIso.inv_eq_of_hom_inv_id (h' j).1) k i)
  right_inv _ := rfl

@[simp]
theorem adjoinInversesInterpretationEquiv_apply_val
    (I : {I : (adjoinInverses M).Interpretation C //
      I.Satisfies (adjoinInversesRelations M rels)}) :
    (adjoinInversesInterpretationEquiv M C rels I).val = I.val.restrict := (rfl)

@[simp]
theorem adjoinInversesInterpretationEquiv_symm_apply_val
    (I : {I : S.Interpretation C // I.Satisfies rels ∧
      ∀ j, IsIso ((M j).map (I.linearLift R).toPrelaxFunctor)}) :
    ((adjoinInversesInterpretationEquiv M C rels).symm I).val =
      have := I.property.2
      I.val.extendInverses M := (rfl)

/-! ### The universal property for strict pseudofunctors -/

namespace Presented

variable (rels)

/-- The locally linear strict pseudofunctor from a presented linear `2`-category to the one with
inverses adjoined. It is the identity on objects and `1`-morphisms, and sends each generating
`2`-morphism to the generating `2`-morphism of the same name. -/
abbrev adjoinInversesFunctor : StrictPseudofunctor (S.Presented rels)
    ((adjoinInverses M).Presented (adjoinInversesRelations M rels)) :=
  (TwoIdeal.span rels).strictLift
    ((LinearFree.inclusion R (InverseCell M)).comp
      (quotientFunctor (adjoinInversesRelations M rels))) <|
    (Pseudofunctor.span_le_kerTwoIdeal_iff _).2 fun _ _ _ _ _ hη ↦
      map₂_eq_zero (rels := adjoinInversesRelations M rels) (.of hη)

theorem adjoinInversesFunctor_map₂_cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (adjoinInversesFunctor M rels).map₂ (cell rels α) =
      cell (S := adjoinInverses M) (adjoinInversesRelations M rels) (.inl α) :=
  congrArg (quotientFunctor (adjoinInversesRelations M rels)).map₂
    (LinearFree.inclusion_map₂_cell R (InverseCell M) α)

/-- The new generators, as a matrix of `2`-morphisms of the presented `2`-category in the direction
opposite to `M j`. -/
private abbrev newCells (j : J) := mapMat
  (quotientFunctor (adjoinInversesRelations M rels)).toPrelaxFunctor (formalInverse M j).hom

private theorem map_comp_newCells (j : J) :
    (M j).map ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).toPrelaxFunctor ≫
      newCells M rels j = 𝟙 _ :=
  (map₂_comp_sub_id_eq_zero_iff (quotientFunctor (adjoinInversesRelations M rels)).toPrelaxFunctor
    ((M j).addCells (InverseCell M)).hom (formalInverse M j).hom).1 fun i i' ↦
      map₂_eq_zero (rels := adjoinInversesRelations M rels) (.hom_inv_id j i i')

private theorem newCells_comp_map (j : J) :
    newCells M rels j ≫
      (M j).map ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).toPrelaxFunctor =
        𝟙 _ :=
  (map₂_comp_sub_id_eq_zero_iff (quotientFunctor (adjoinInversesRelations M rels)).toPrelaxFunctor
    (formalInverse M j).hom ((M j).addCells (InverseCell M)).hom).1 fun k k' ↦
      map₂_eq_zero (rels := adjoinInversesRelations M rels) (.inv_hom_id j k k')

/-- Each matrix `M j` is invertible in the presented `2`-category with inverses adjoined. -/
instance isIso_map_adjoinInverses (j : J) :
    IsIso ((M j).map ((quotientFunctor rels).comp
      (adjoinInversesFunctor M rels)).toPrelaxFunctor) :=
  ⟨newCells M rels j, map_comp_newCells M rels j, newCells_comp_map M rels j⟩

/-- In the presented `2`-category with inverses adjoined, the entries of the inverse of `M j` are
the new generating `2`-morphisms. -/
theorem inv_map_adjoinInverses_apply (j : J) (k : (M j).κ) (i : (M j).ι) :
    inv ((M j).map ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).toPrelaxFunctor)
      k i = cell (S := adjoinInverses M) (adjoinInversesRelations M rels) (.inr (.mk j k i)) :=
  congr($(IsIso.inv_eq_of_hom_inv_id (map_comp_newCells M rels j)) k i)

variable {M rels} in
/-- The strict pseudofunctor induced by an interpretation satisfying the relations with inverses
adjoined restricts to the one induced by the restricted interpretation. -/
theorem adjoinInversesFunctor_comp_strictPresentedLift [Bicategory.Strict C]
    {I : (adjoinInverses M).Interpretation C} (h : I.Satisfies (adjoinInversesRelations M rels)) :
    (adjoinInversesFunctor M rels).comp (Interpretation.strictPresentedLift h) =
      Interpretation.strictPresentedLift
        (I.satisfies_adjoinInversesRelations_iff.1 h).1 := by
  refine strictPseudofunctor_ext (R := R) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun α ↦ heq_of_eq ?_
  exact I.linearLift_map₂_inclusion_map₂ R (LinearFree.cell R α)

end Presented

/-- The strict pseudofunctor induced by the interpretation corresponding to `F` is `F`. -/
private theorem strictPresentedLift_symm [Bicategory.Strict C]
    (F : {F : StrictPseudofunctor (S.Presented rels) C // F.toPrelaxFunctor.LocallyLinear R}) :
    Interpretation.strictPresentedLift ((presentedInterpretationEquiv C rels).symm F).property =
      F.val := by
  rw [← presentedInterpretationEquiv_apply_val, Equiv.apply_symm_apply]

variable (C) in
/-- **Universal property of adjoining inverses.** Restriction along the strict pseudofunctor
`Presented.adjoinInversesFunctor` is a bijection from locally `R`-linear strict pseudofunctors on
the presented `2`-category with inverses adjoined to those locally `R`-linear strict pseudofunctors
on the original presented `2`-category which send each matrix `M j` to an invertible matrix. -/
def adjoinInversesEquiv [Bicategory.Strict C] (rels : S.LinearRelations R) :
    {G : StrictPseudofunctor ((adjoinInverses M).Presented (adjoinInversesRelations M rels)) C //
      G.toPrelaxFunctor.LocallyLinear R} ≃
    {F : StrictPseudofunctor (S.Presented rels) C // F.toPrelaxFunctor.LocallyLinear R ∧
      ∀ j, IsIso ((M j).map ((Presented.quotientFunctor rels).comp F).toPrelaxFunctor)} where
  toFun G := ⟨(Presented.adjoinInversesFunctor M rels).comp G.val, by
    have := G.property
    exact ⟨inferInstance, fun j ↦ (M j).isIso_map_comp ((Presented.quotientFunctor rels).comp
      (Presented.adjoinInversesFunctor M rels)).toPrelaxFunctor G.val.toPrelaxFunctor⟩⟩
  invFun F := presentedInterpretationEquiv C _ <|
    (adjoinInversesInterpretationEquiv M C rels).symm
      ⟨((presentedInterpretationEquiv C rels).symm ⟨F.val, F.property.1⟩).val,
        ((presentedInterpretationEquiv C rels).symm ⟨F.val, F.property.1⟩).property, by
          have h := F.property.2
          rw [← strictPresentedLift_symm ⟨F.val, F.property.1⟩] at h
          exact h⟩
  left_inv G := by
    obtain ⟨I, rfl⟩ := (presentedInterpretationEquiv C _).surjective G
    refine congrArg (presentedInterpretationEquiv C _) ?_
    rw [Equiv.symm_apply_eq]
    let I' : {I : S.Interpretation C // I.Satisfies rels} :=
      ⟨I.val.restrict, (I.val.satisfies_adjoinInversesRelations_iff.1 I.property).1⟩
    refine Subtype.ext (congrArg Subtype.val (a₂ := I') ((Equiv.symm_apply_eq _).2 ?_))
    refine Subtype.ext ?_
    simp only [presentedInterpretationEquiv_apply_val]
    exact Presented.adjoinInversesFunctor_comp_strictPresentedLift I.property
  right_inv F := by
    refine Subtype.ext ?_
    simp only [presentedInterpretationEquiv_apply_val]
    exact (Presented.adjoinInversesFunctor_comp_strictPresentedLift _).trans
      (strictPresentedLift_symm ⟨F.val, F.property.1⟩)

@[simp]
theorem adjoinInversesEquiv_apply_val [Bicategory.Strict C]
    (G : {G : StrictPseudofunctor
      ((adjoinInverses M).Presented (adjoinInversesRelations M rels)) C //
        G.toPrelaxFunctor.LocallyLinear R}) :
    (adjoinInversesEquiv M C rels G).val =
      (Presented.adjoinInversesFunctor M rels).comp G.val := (rfl)

end TauCeti.TwoComputad
