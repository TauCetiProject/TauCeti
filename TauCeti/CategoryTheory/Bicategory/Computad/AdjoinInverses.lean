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
* `TauCeti.TwoComputad.adjoinInversesFunctor_comp_adjoinInversesEquiv_symm`,
  `TauCeti.TwoComputad.adjoinInversesEquiv_symm_map₂_cell_inr_heq`: the extension of a strict
  pseudofunctor to the `2`-category with inverses adjoined restricts to it, and sends the new
  generators to the entries of the inverse matrices.

* `TauCeti.TwoComputad.Presented.quotientFunctor_comp_adjoinInversesFunctor_comp_presentedLift`:
  the analogous restriction statement for a target bicategory which need not be strict.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §2 and §4.1.3.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350, Definition 1.1.
-/

public noncomputable section

universe w' w w₂ w₃ v v₂ v₃ u u₂ u₃ t

namespace TauCeti.TwoComputad

open CategoryTheory Bicategory Quiver TauCeti.Bicategory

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
def map (F : PrelaxFunctor (S.LinearFree R) C) :
    (⟨M.ι, fun i ↦ F.map (LinearFree.ofPath R (M.source i))⟩ :
      Mat_ (F.obj ⟨⟨M.dom⟩⟩ ⟶ F.obj ⟨⟨M.cod⟩⟩)) ⟶
      ⟨M.κ, fun k ↦ F.map (LinearFree.ofPath R (M.target k))⟩ :=
  fun i k ↦ F.map₂ (M.entry i k)

@[simp]
theorem map_apply (F : PrelaxFunctor (S.LinearFree R) C) (i : M.ι) (k : M.κ) :
    M.map F i k = F.map₂ (M.entry i k) := (rfl)

/-- The image of a matrix under a composite is the entrywise image of its image. -/
theorem map_comp {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, Preadditive (a ⟶ b)]
    (F : PrelaxFunctor (S.LinearFree R) C) (G : PrelaxFunctor C D) [G.LocallyAdditive] :
    M.map (F.comp G) = (G.mapFunctor _ _).mapMatrix.map (M.map F) := by
  funext i k
  exact (M.map_apply (F.comp G) i k).trans (congrArg G.map₂ (M.map_apply F i k)).symm

/-- A locally additive functor preserves invertibility of the image of a matrix. -/
theorem isIso_map_comp {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, Preadditive (a ⟶ b)]
    (F : PrelaxFunctor (S.LinearFree R) C) (G : PrelaxFunctor C D) [G.LocallyAdditive]
    [IsIso (M.map F)] : IsIso (M.map (F.comp G)) :=
  (M.map_comp F G).symm ▸ inferInstanceAs (IsIso ((G.mapFunctor _ _).mapMatrix.map (M.map F)))

/-- The inverse of a matrix mapped by a composite is the entrywise image of the first inverse. -/
theorem inv_map_comp {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, Preadditive (a ⟶ b)]
    (F : PrelaxFunctor (S.LinearFree R) C) (G : PrelaxFunctor C D) [G.LocallyAdditive]
    [IsIso (M.map F)] :
    haveI := M.isIso_map_comp F G
    inv (M.map (F.comp G)) = (G.mapFunctor _ _).mapMatrix.map (inv (M.map F)) := by
  let H := (G.mapFunctor (F.obj ⟨⟨M.dom⟩⟩) (F.obj ⟨⟨M.cod⟩⟩)).mapMatrix
  have h := (@IsIso.inv_eq_inv _ _ _ _ _ _ (M.isIso_map_comp F G)
    (H.map_isIso (M.map F))).mpr (M.map_comp F G)
  exact h.trans (H.map_inv (M.map F)).symm

open Limits in
/-- If the hom-category of the target has finite biproducts, a matrix of `2`-morphisms is sent to an
invertible matrix exactly when the `2`-morphism between biproducts with these components is
invertible. -/
theorem isIso_map_iff_isIso_biproductMatrix (F : PrelaxFunctor (S.LinearFree R) C)
    [HasFiniteBiproducts (F.obj ⟨⟨M.dom⟩⟩ ⟶ F.obj ⟨⟨M.cod⟩⟩)] :
    IsIso (M.map F) ↔ IsIso (biproduct.matrix fun i k ↦ F.map₂ (M.entry i k)) := by
  rw [← (Functor.FullyFaithful.id _).isIso_biproductMatrix_iff (M.map F)]
  simp only [Functor.id_map, Functor.id_obj, map_apply]

/-- The `1 × 1` matrix with a given `2`-morphism as its entry. -/
@[expose, simps]
def of {a b : S.Obj} {p q : Path a b} (η : LinearFree.ofPath R p ⟶ LinearFree.ofPath R q) :
    CellMatrix R S where
  ι := PUnit
  κ := PUnit
  source _ := p
  target _ := q
  entry _ _ := η

/-- The image of a `1 × 1` matrix is the `1 × 1` matrix of the image of its entry. -/
theorem map_of {a b : S.Obj} {p q : Path a b} (η : LinearFree.ofPath R p ⟶ LinearFree.ofPath R q)
    (F : PrelaxFunctor (S.LinearFree R) C) :
    (of η).map F = (Mat_.embedding (F.obj ⟨⟨a⟩⟩ ⟶ F.obj ⟨⟨b⟩⟩)).map (F.map₂ η) := by
  funext i k
  exact (of η).map_apply F i k

/-- A `1 × 1` matrix is sent to an invertible matrix exactly when its entry is sent to an invertible
`2`-morphism. -/
@[simp]
theorem isIso_map_of_iff {a b : S.Obj} {p q : Path a b}
    (η : LinearFree.ofPath R p ⟶ LinearFree.ofPath R q) (F : PrelaxFunctor (S.LinearFree R) C) :
    IsIso ((of η).map F) ↔ IsIso (F.map₂ η) :=
  (Iff.of_eq (congrArg (fun f ↦ IsIso f) (map_of η F))).trans <|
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
def adjoinInversesRelations (rels : S.LinearRelations R) : (adjoinInverses M).LinearRelations R :=
  fun _ _ _ _ ↦ {η | AdjoinInversesRel M rels η}

@[simp]
theorem mem_adjoinInversesRelations {rels : S.LinearRelations R}
    {x y : (adjoinInverses M).LinearFree R} {f g : x ⟶ y} {η : f ⟶ g} :
    η ∈ adjoinInversesRelations M rels f g ↔ AdjoinInversesRel M rels η := by
  rfl

end Presentation

/-! ### The universal property for interpretations -/

variable {R : Type w'} [CommRing R] {S : TwoComputad.{w, v, u}} {J : Type t}
  (M : J → CellMatrix R S) {rels : S.LinearRelations R}
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C]

namespace Interpretation

variable {M}

/-- The matrix of values of an interpretation on the entries of the formal inverse of `M j`. -/
def inverseMatrix (I : (adjoinInverses M).Interpretation C) (j : J) :
    (⟨(M j).κ, fun k ↦ (I.toPrefunctor.mapPath ((M j).target k)).eval⟩ :
      Mat_ (I.obj (M j).dom ⟶ I.obj (M j).cod)) ⟶
      ⟨(M j).ι, fun i ↦ (I.toPrefunctor.mapPath ((M j).source i)).eval⟩ :=
  fun k i ↦ I.cell (.inr (.mk j k i))

omit [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C] in
@[simp]
theorem inverseMatrix_apply (I : (adjoinInverses M).Interpretation C) (j : J) (k : (M j).κ)
    (i : (M j).ι) : I.inverseMatrix j k i = I.cell (.inr (.mk j k i)) := (rfl)

/-- An interpretation satisfies the relations of the presentation with inverses adjoined exactly
when its restriction satisfies the original relations and sends each `M j` to a matrix whose
two-sided inverse is given by the values on the new generators. -/
theorem satisfies_adjoinInversesRelations_iff (I : (adjoinInverses M).Interpretation C) :
    I.Satisfies (adjoinInversesRelations M rels) ↔ I.restrict.Satisfies rels ∧
      ∀ j, (M j).map (I.restrict.linearLift R).toPrelaxFunctor ≫ I.inverseMatrix j = 𝟙 _ ∧
        I.inverseMatrix j ≫ (M j).map (I.restrict.linearLift R).toPrelaxFunctor = 𝟙 _ := by
  let L := (I.linearLift R).toPrelaxFunctor
  have hM (j : J) : (L.mapFunctor _ _).mapMatrix.map ((M j).addCells (InverseCell M)).hom =
      (M j).map (I.restrict.linearLift R).toPrelaxFunctor := by
    funext i k
    exact (I.linearLift_map₂_inclusion_map₂ R ((M j).entry i k)).trans ((M j).map_apply _ i k).symm
  have hN (j : J) : (L.mapFunctor _ _).mapMatrix.map (formalInverse M j).hom =
      I.inverseMatrix j := by
    funext k i
    exact (Linearization.lift_map₂_embedding_map₂ _ _).trans <|
      (I.lift_map₂_cell _).trans (I.inverseMatrix_apply j k i).symm
  have h₁ (j : J) := ((L.mapFunctor _ _).mapMatrix_map_comp_map_eq_id_iff
    ((M j).addCells (InverseCell M)).hom (formalInverse M j).hom).symm.trans
      (Iff.of_eq (congrArg (· = 𝟙 _) (congrArg₂ (· ≫ ·) (hM j) (hN j))))
  have h₂ (j : J) := ((L.mapFunctor _ _).mapMatrix_map_comp_map_eq_id_iff
    (formalInverse M j).hom ((M j).addCells (InverseCell M)).hom).symm.trans
      (Iff.of_eq (congrArg (· = 𝟙 _) (congrArg₂ (· ≫ ·) (hN j) (hM j))))
  simp only [satisfies_iff, mem_adjoinInversesRelations]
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
    -- Restricting the extension recovers I.val definitionally. Its inverse matrix reduces
    -- entrywise via inverseMatrix and the branch of extendInverses for each new cell.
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

/-- The composite of the inclusion of free linear `2`-categories and the quotient pseudofunctor
kills the `2`-ideal generated by the original relations. -/
theorem span_le_kerTwoIdeal_inclusion_comp_quotientFunctor :
    TwoIdeal.span rels ≤ ((LinearFree.inclusion R (InverseCell M)).comp
      (quotientFunctor (adjoinInversesRelations M rels))).toPseudofunctor.kerTwoIdeal :=
  (Pseudofunctor.span_le_kerTwoIdeal_iff _).2 fun _ _ _ _ _ hη ↦
    map₂_eq_zero (rels := adjoinInversesRelations M rels)
      ((mem_adjoinInversesRelations M).2 (.of hη))

/-- The locally linear strict pseudofunctor from a presented linear `2`-category to the one with
inverses adjoined. It is the identity on objects and `1`-morphisms, and sends each generating
`2`-morphism to the generating `2`-morphism of the same name. -/
abbrev adjoinInversesFunctor : StrictPseudofunctor (S.Presented rels)
    ((adjoinInverses M).Presented (adjoinInversesRelations M rels)) :=
  (TwoIdeal.span rels).strictLift
    ((LinearFree.inclusion R (InverseCell M)).comp
      (quotientFunctor (adjoinInversesRelations M rels)))
    (span_le_kerTwoIdeal_inclusion_comp_quotientFunctor M rels)

/-- The functor `adjoinInversesFunctor` sends the class of a `2`-morphism of the free linear
`2`-category on `S` to the class of its image under the inclusion of free linear `2`-categories. -/
theorem adjoinInversesFunctor_map₂_quotientFunctor_map₂ {x y : S.LinearFree R} {f g : x ⟶ y}
    (η : f ⟶ g) : (adjoinInversesFunctor M rels).map₂ ((quotientFunctor rels).map₂ η) =
      (quotientFunctor (adjoinInversesRelations M rels)).map₂
        ((LinearFree.inclusion R (InverseCell M)).map₂ η) :=
  TwoIdeal.lift_map₂ _ _ (span_le_kerTwoIdeal_inclusion_comp_quotientFunctor M rels) η

theorem adjoinInversesFunctor_map₂_cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (adjoinInversesFunctor M rels).map₂ (cell rels α) =
      cell (S := adjoinInverses M) (adjoinInversesRelations M rels) (.inl α) :=
  (adjoinInversesFunctor_map₂_quotientFunctor_map₂ M rels _).trans <|
    congrArg (quotientFunctor (adjoinInversesRelations M rels)).map₂
      (LinearFree.inclusion_map₂_cell R (InverseCell M) α)

/-- The image of `M j` in the presented `2`-category with inverses adjoined is the entrywise class
of `M j`, regarded as a matrix over the enlarged `2`-computad. -/
private theorem map_quotientFunctor_comp_adjoinInversesFunctor (j : J) :
    (M j).map ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).toPrelaxFunctor =
      ((quotientFunctor (adjoinInversesRelations M rels)).mapFunctor _ _).mapMatrix.map
        ((M j).addCells (InverseCell M)).hom := by
  funext i k
  exact ((M j).map_apply _ i k).trans
    (adjoinInversesFunctor_map₂_quotientFunctor_map₂ M rels ((M j).entry i k))

/-- The new generators, as a matrix of `2`-morphisms of the presented `2`-category in the direction
opposite to `M j`. -/
private abbrev newCells (j : J) :=
  ((quotientFunctor (adjoinInversesRelations M rels)).mapFunctor _ _).mapMatrix.map
    (formalInverse M j).hom

private theorem map_comp_newCells (j : J) :
    (M j).map ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).toPrelaxFunctor ≫
      newCells M rels j = 𝟙 _ :=
  (congrArg (· ≫ newCells M rels j)
    (map_quotientFunctor_comp_adjoinInversesFunctor M rels j)).trans <|
      (Functor.mapMatrix_map_comp_map_eq_id_iff _ _ _).2 fun i i' ↦
        map₂_eq_zero ((mem_adjoinInversesRelations M).2 (.hom_inv_id j i i'))

private theorem newCells_comp_map (j : J) :
    newCells M rels j ≫
      (M j).map ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).toPrelaxFunctor =
        𝟙 _ :=
  (congrArg (newCells M rels j ≫ ·)
    (map_quotientFunctor_comp_adjoinInversesFunctor M rels j)).trans <|
      (Functor.mapMatrix_map_comp_map_eq_id_iff _ _ _).2 fun k k' ↦
        map₂_eq_zero ((mem_adjoinInversesRelations M).2 (.inv_hom_id j k k'))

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

section Restriction

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  (G : StrictPseudofunctor ((adjoinInverses M).Presented (adjoinInversesRelations M rels)) C)
  [G.toPrelaxFunctor.LocallyAdditive]

/-- The restriction of a locally additive strict pseudofunctor on the presented `2`-category with
inverses adjoined sends each matrix `M j` to an invertible matrix. -/
instance isIso_map_adjoinInversesFunctor_comp (j : J) :
    IsIso ((M j).map ((quotientFunctor rels).comp
      ((adjoinInversesFunctor M rels).comp G)).toPrelaxFunctor) :=
  -- The underlying prelax composite is definitionally associative, and toPrelaxFunctor
  -- of a strict composite is definitionally the composite of the underlying prelax functors.
  (M j).isIso_map_comp ((quotientFunctor rels).comp
    (adjoinInversesFunctor M rels)).toPrelaxFunctor G.toPrelaxFunctor

/-- A locally additive strict pseudofunctor on the presented `2`-category with inverses adjoined
sends the new generators to the entries of the inverses of the images of the matrices `M j`. -/
theorem map₂_cell_inr (j : J) (k : (M j).κ) (i : (M j).ι) :
    G.map₂ (cell (S := adjoinInverses M) (adjoinInversesRelations M rels) (.inr (.mk j k i))) =
      inv ((M j).map ((quotientFunctor rels).comp
        ((adjoinInversesFunctor M rels).comp G)).toPrelaxFunctor) k i := by
  let F := ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).toPrelaxFunctor
  -- F.comp G.toPrelaxFunctor is the underlying prelax composite in the goal by the
  -- definitional associativity and projection used in isIso_map_adjoinInversesFunctor_comp.
  exact (congrArg G.map₂ (inv_map_adjoinInverses_apply M rels j k i)).symm.trans
    congr($((M j).inv_map_comp F G.toPrelaxFunctor) k i).symm

end Restriction

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)] in
/-- Locally linear strict pseudofunctors out of the presentation with inverses adjoined are
determined by their restrictions to the original free linear 2-category. -/
theorem strictPseudofunctor_ext_of_adjoinInversesFunctor_comp
    [∀ a b : C, Linear R (a ⟶ b)]
    {F G : StrictPseudofunctor ((adjoinInverses M).Presented (adjoinInversesRelations M rels)) C}
    [F.toPrelaxFunctor.LocallyLinear R] [G.toPrelaxFunctor.LocallyLinear R]
    (h : ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).comp F =
      ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).comp G) : F = G := by
  refine strictPseudofunctor_ext (R := R) (fun a ↦ congrArg (fun K ↦ K.obj ⟨⟨a⟩⟩) h)
    (fun e ↦ congr_arg_heq (fun K ↦ K.map (LinearFree.ofPath R e.toPath)) h) ?_
  intro a b p q α
  cases α with
  | inl α =>
    have hα := congr_arg_heq (fun K ↦ K.map₂ (LinearFree.cell R α)) h
    -- Reduce the composite on both sides of the dependent equality. The quotient sends the
    -- free generator to `cell rels α`, where the adjoin-inverses inclusion formula applies.
    change HEq
      (F.map₂ ((adjoinInversesFunctor M rels).map₂ (cell rels α)))
      (G.map₂ ((adjoinInversesFunctor M rels).map₂ (cell rels α))) at hα
    rwa [adjoinInversesFunctor_map₂_cell] at hα
  | inr α =>
    obtain ⟨j, k, i⟩ := α
    have := PrelaxFunctor.LocallyLinear.toLocallyAdditive (F := F.toPrelaxFunctor) R
    have := PrelaxFunctor.LocallyLinear.toLocallyAdditive (F := G.toPrelaxFunctor) R
    rw [map₂_cell_inr M rels F, map₂_cell_inr M rels G]
    let T := {K : StrictPseudofunctor (S.LinearFree R) C //
      IsIso ((M j).map K.toPrelaxFunctor)}
    have hT : (⟨_, isIso_map_adjoinInversesFunctor_comp M rels F j⟩ : T) =
        ⟨_, isIso_map_adjoinInversesFunctor_comp M rels G j⟩ :=
      Subtype.ext (by simpa only [StrictPseudofunctor.comp_assoc] using h)
    exact congr_arg_heq (fun K : T ↦
      letI := K.property
      inv ((M j).map K.val.toPrelaxFunctor) k i) hT

variable {M rels} in
/-- The strict pseudofunctor induced by an interpretation satisfying the relations with inverses
adjoined restricts to the one induced by the restricted interpretation. -/
theorem adjoinInversesFunctor_comp_strictPresentedLift [Bicategory.Strict C]
    {I : (adjoinInverses M).Interpretation C} (h : I.Satisfies (adjoinInversesRelations M rels)) :
    (adjoinInversesFunctor M rels).comp (Interpretation.strictPresentedLift h) =
      Interpretation.strictPresentedLift
        (I.satisfies_adjoinInversesRelations_iff.1 h).1 := by
  refine strictPseudofunctor_ext (R := R) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun α ↦ heq_of_eq ?_
  exact (congrArg (Interpretation.strictPresentedLift h).map₂
    (adjoinInversesFunctor_map₂_quotientFunctor_map₂ M rels (LinearFree.cell R α))).trans <|
      (Interpretation.strictPresentedLift_map₂_quotientFunctor_map₂ h _).trans <|
        (I.linearLift_map₂_inclusion_map₂ R (LinearFree.cell R α)).trans
          (Interpretation.strictPresentedLift_map₂_quotientFunctor_map₂ _ _).symm

variable {M rels} in
/-- The pseudofunctor to an arbitrary locally linear bicategory induced by an interpretation
satisfying the relations with inverses adjoined restricts to the one induced by the restricted
interpretation. -/
theorem quotientFunctor_comp_adjoinInversesFunctor_comp_presentedLift
    {I : (adjoinInverses M).Interpretation C} (h : I.Satisfies (adjoinInversesRelations M rels)) :
    ((quotientFunctor rels).comp (adjoinInversesFunctor M rels)).toPseudofunctor.comp
      (Interpretation.presentedLift h) = I.restrict.linearLift R := by
  refine Pseudofunctor.hext (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    fun η ↦ heq_of_eq ?_) (fun a ↦ ?_) fun f g ↦ ?_
  · exact (congrArg (Interpretation.presentedLift h).map₂
      (adjoinInversesFunctor_map₂_quotientFunctor_map₂ M rels η)).trans <|
        (TwoIdeal.lift_map₂ _ _ (I.satisfies_iff_span_le.1 h) _).trans
          (I.linearLift_map₂_inclusion_map₂ R η)
  · refine (StrictPseudofunctor.comp_mapId_heq _ _ a).trans (heq_of_eq ?_)
    refine (TwoIdeal.lift_mapId _ _ (I.satisfies_iff_span_le.1 h)
      ((LinearFree.inclusion R (InverseCell M)).obj a)).trans ?_
    exact (Linearization.lift_mapId (R := R) I.lift ⟨a.as.as⟩).trans <|
      (I.lift_mapId a.as.as).trans <|
        (I.restrict.lift_mapId a.as.as).symm.trans
          (Linearization.lift_mapId (R := R) I.restrict.lift a.as).symm
  · refine (StrictPseudofunctor.comp_mapComp_heq _ _ f g).trans (heq_of_eq ?_)
    let inclusion := LinearFree.inclusion R (InverseCell M)
    refine (TwoIdeal.lift_mapComp _ _ (I.satisfies_iff_span_le.1 h)
      (inclusion.map f) (inclusion.map g)).trans ?_
    refine (Linearization.lift_mapComp (R := R) I.lift _ _).trans ?_
    refine Eq.trans ?_ (Linearization.lift_mapComp (R := R) I.restrict.lift _ _).symm
    -- Restriction keeps the prefunctor on generating arrows, so both lifts evaluate
    -- the same paths and use the same path-composition comparison.
    exact (I.lift_mapComp f g).trans (I.restrict.lift_mapComp f g).symm

end Presented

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
    exact ⟨inferInstance, fun j ↦ inferInstance⟩⟩
  invFun F := presentedInterpretationEquiv C _ <|
    (adjoinInversesInterpretationEquiv M C rels).symm <|
      have := F.property.1
      ⟨.ofStrictPseudofunctor
          ((Linearization.embedding R).comp ((Presented.quotientFunctor rels).comp F.val)),
        Interpretation.satisfies_ofStrictPseudofunctor F.val, by
          have h := F.property.2
          rw [← Interpretation.strictPresentedLift_ofStrictPseudofunctor (R := R) F.val,
            Interpretation.quotientFunctor_comp_strictPresentedLift] at h
          -- The strict linear lift has the linear lift as its underlying pseudofunctor, by
          -- `Linearization.strictLift_toPseudofunctor`; the types of the matrices depend on it.
          exact h⟩
  left_inv G := by
    obtain ⟨I, rfl⟩ := (presentedInterpretationEquiv C _).surjective G
    refine congrArg (presentedInterpretationEquiv C _) ?_
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp only [presentedInterpretationEquiv_apply_val,
      adjoinInversesInterpretationEquiv_apply_val]
    rw [Presented.adjoinInversesFunctor_comp_strictPresentedLift,
      Interpretation.quotientFunctor_comp_strictPresentedLift,
      Linearization.embedding_comp_strictLift, Interpretation.ofStrictPseudofunctor_strictLift]
  right_inv F := by
    have := F.property.1
    refine Subtype.ext ?_
    simp only [presentedInterpretationEquiv_apply_val]
    exact (Presented.adjoinInversesFunctor_comp_strictPresentedLift _).trans
      (Interpretation.strictPresentedLift_ofStrictPseudofunctor F.val)

@[simp]
theorem adjoinInversesEquiv_apply_val [Bicategory.Strict C]
    (G : {G : StrictPseudofunctor
      ((adjoinInverses M).Presented (adjoinInversesRelations M rels)) C //
        G.toPrelaxFunctor.LocallyLinear R}) :
    (adjoinInversesEquiv M C rels G).val =
      (Presented.adjoinInversesFunctor M rels).comp G.val := (rfl)

/-- The extension of `F` to the presented `2`-category with inverses adjoined restricts to `F`. -/
@[simp]
theorem adjoinInversesFunctor_comp_adjoinInversesEquiv_symm [Bicategory.Strict C]
    (F : {F : StrictPseudofunctor (S.Presented rels) C // F.toPrelaxFunctor.LocallyLinear R ∧
      ∀ j, IsIso ((M j).map ((Presented.quotientFunctor rels).comp F).toPrelaxFunctor)}) :
    (Presented.adjoinInversesFunctor M rels).comp ((adjoinInversesEquiv M C rels).symm F).val =
      F.val := by
  rw [← adjoinInversesEquiv_apply_val, Equiv.apply_symm_apply]

/-- The extension of `F` to the presented `2`-category with inverses adjoined sends the new
generators to the entries of the inverses of the images of the matrices `M j` under `F`. The two
sides have equal but not definitionally equal boundaries. -/
theorem adjoinInversesEquiv_symm_map₂_cell_inr_heq [Bicategory.Strict C]
    (F : {F : StrictPseudofunctor (S.Presented rels) C // F.toPrelaxFunctor.LocallyLinear R ∧
      ∀ j, IsIso ((M j).map ((Presented.quotientFunctor rels).comp F).toPrelaxFunctor)})
    (j : J) (k : (M j).κ) (i : (M j).ι) :
    HEq (((adjoinInversesEquiv M C rels).symm F).val.map₂ (Presented.cell (S := adjoinInverses M)
        (adjoinInversesRelations M rels) (.inr (.mk j k i))))
      (haveI := F.property.2 j;
        inv ((M j).map ((Presented.quotientFunctor rels).comp F.val).toPrelaxFunctor) k i) := by
  obtain ⟨G, rfl⟩ := (adjoinInversesEquiv M C rels).surjective F
  have := G.property
  rw [Equiv.symm_apply_apply]
  exact heq_of_eq (Presented.map₂_cell_inr M rels G.val j k i)

end TauCeti.TwoComputad
