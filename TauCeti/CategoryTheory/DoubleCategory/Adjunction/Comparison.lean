/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Strict
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Square
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Ordinary
public import TauCeti.CategoryTheory.DoubleCategory.Extraction.Functor

/-!
# Comparing extracted and ordinary adjoint squares

For a strict bicategory, extraction of the represented left- and right-adjoint
path double categories recovers the ordinary adjoint-square double categories.
The comparisons fix objects and both kinds of edges, including the full specified
adjunctions. On left squares they evaluate singleton paths; on right squares they
retain the ambient 2-cell. Both comparisons are strict double isomorphisms, so
they identify identities and pastings as well as square carriers. The comparison
square for the extracted mates isomorphism commutes as an equality of full double
isomorphisms, including their inverse functors.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category
  Seminar, Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Vertical
  edges here point along left adjoints, rather than their displayed right adjoints.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Example 3.10 and Proposition 3.13.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B] [Bicategory.Strict B]

namespace leftAdjointDoubleCategory

/-- Extracting singleton left-adjoint squares recovers the ordinary left-adjoint
double category, preserving both identities and pastings. Its exposed boundary maps
let the forward and inverse cell maps be composed on a fixed boundary. -/
@[expose, simps! -isSimp]
def extractOrdinaryIso :
    StrictDoubleIso (representation B).extract (ordinaryLeftAdjointDoubleCategory B) :=
  StrictDoubleIso.ofCellEquiv
    (fun {_ _ _ _ p q l r} ↦
      (cellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)).trans
          (ordinaryLeftAdjointDoubleCategory.cellEquiv p q l r).symm)
    (fun l ↦ by
      apply (ordinaryLeftAdjointDoubleCategory.cellEquiv _ _ l l).injective
      erw [Equiv.trans_apply, Equiv.apply_symm_apply,
        ImplicitDoubleCategory.Representation.extract_hId,
        cellEquiv_representation_hId, ordinaryLeftAdjointDoubleCategory.cellEquiv_hId])
    (fun p ↦ by
      apply (ordinaryLeftAdjointDoubleCategory.cellEquiv p p _ _).injective
      erw [Equiv.trans_apply, Equiv.apply_symm_apply,
        ImplicitDoubleCategory.Representation.extract_vId,
        cellEquiv_representation_vId, ordinaryLeftAdjointDoubleCategory.cellEquiv_vId])
    (fun α β ↦ by
      apply (ordinaryLeftAdjointDoubleCategory.cellEquiv _ _ _ _).injective
      erw [Equiv.trans_apply, Equiv.apply_symm_apply,
        ImplicitDoubleCategory.Representation.extract_hComp,
        cellEquiv_representation_hComp, ordinaryLeftAdjointDoubleCategory.cellEquiv_hComp]
      erw [Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl)
    (fun α β ↦ by
      apply (ordinaryLeftAdjointDoubleCategory.cellEquiv _ _ _ _).injective
      erw [Equiv.trans_apply, Equiv.apply_symm_apply,
        ImplicitDoubleCategory.Representation.extract_vComp,
        cellEquiv_representation_vComp, ordinaryLeftAdjointDoubleCategory.cellEquiv_vComp]
      erw [Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl)

attribute [simp] extractOrdinaryIso_hom_obj extractOrdinaryIso_hom_hMap
  extractOrdinaryIso_hom_vMap extractOrdinaryIso_inv_obj extractOrdinaryIso_inv_hMap
  extractOrdinaryIso_inv_vMap

variable {B} {a b c d : B} {p : a ⟶ b} {q : c ⟶ d}
  {l : Adj.Hom a c} {r : Adj.Hom b d}

/-- Evaluating the ordinary image gives the original singleton-boundary 2-cell. -/
@[simp]
theorem cellEquiv_extractOrdinaryIso_hom_map
    (α : (representation B).extract.Cell p q l r) :
    ordinaryLeftAdjointDoubleCategory.cellEquiv p q l r
      ((extractOrdinaryIso B).hom.map α) =
        (cellEquiv p.toPath q.toPath
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r) :
            _ ≃ (p ≫ r.l ⟶ l.l ≫ q)) α := by
  rw [extractOrdinaryIso_hom_map]
  exact (ordinaryLeftAdjointDoubleCategory.cellEquiv p q l r).apply_symm_apply _

/-- The inverse comparison restores singleton boundaries without changing the 2-cell. -/
@[simp]
theorem cellEquiv_extractOrdinaryIso_inv_map
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p q l r) :
    @DFunLike.coe (_ ≃ (p ≫ r.l ⟶ l.l ≫ q))
      ((leftAdjointDoubleCategory B).Square p q l r) _ _
      (cellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r))
      ((extractOrdinaryIso B).inv.map α) =
      ordinaryLeftAdjointDoubleCategory.cellEquiv p q l r α := by
  rw [extractOrdinaryIso_inv_map]
  exact (cellEquiv p.toPath q.toPath _ _).apply_symm_apply _

/-- Applying the inverse ordinary comparison after the forward one fixes each extracted
left-adjoint square. -/
@[simp]
theorem extractOrdinaryIso_inv_map_hom_map
    (α : (representation B).extract.Cell p q l r) :
    (extractOrdinaryIso B).inv.map ((extractOrdinaryIso B).hom.map α) = α := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_inv_map_hom_map _ _ _ _ _ α

/-- Applying the forward ordinary comparison after its inverse fixes each ordinary
left-adjoint square. -/
@[simp]
theorem extractOrdinaryIso_hom_map_inv_map
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p q l r) :
    (extractOrdinaryIso B).hom.map ((extractOrdinaryIso B).inv.map α) = α := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_hom_map_inv_map _ _ _ _ _ α

/-- The forward ordinary comparison preserves horizontal identity squares without casts. -/
@[simp↓]
theorem extractOrdinaryIso_hom_map_hId (l : Adj.Hom a b) :
    (extractOrdinaryIso B).hom.map ((representation B).extract.hId l) =
      (ordinaryLeftAdjointDoubleCategory B).hId l :=
  eq_of_heq ((heq_of_eq ((extractOrdinaryIso B).hom.map_hId l)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- The forward ordinary comparison preserves vertical identity squares without casts. -/
@[simp↓]
theorem extractOrdinaryIso_hom_map_vId (p : a ⟶ b) :
    (extractOrdinaryIso B).hom.map ((representation B).extract.vId p) =
      (ordinaryLeftAdjointDoubleCategory B).vId p := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_hom_map_vId _ _ _ _ _ p

/-- The forward ordinary comparison preserves horizontal pasting without casts. -/
@[simp↓]
theorem extractOrdinaryIso_hom_map_hComp {e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (representation B).extract.Cell p r l m)
    (β : (representation B).extract.Cell q t m n) :
    (extractOrdinaryIso B).hom.map ((representation B).extract.hComp α β) =
      (ordinaryLeftAdjointDoubleCategory B).hComp
        ((extractOrdinaryIso B).hom.map α) ((extractOrdinaryIso B).hom.map β) := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_hom_map_hComp _ _ _ _ _ α β

/-- The forward ordinary comparison preserves vertical pasting without casts. -/
@[simp↓]
theorem extractOrdinaryIso_hom_map_vComp {e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (representation B).extract.Cell p q l m)
    (β : (representation B).extract.Cell q r n t) :
    (extractOrdinaryIso B).hom.map ((representation B).extract.vComp α β) =
      (ordinaryLeftAdjointDoubleCategory B).vComp
        ((extractOrdinaryIso B).hom.map α) ((extractOrdinaryIso B).hom.map β) := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_hom_map_vComp _ _ _ _ _ α β

/-- The inverse ordinary comparison preserves horizontal identity squares without casts. -/
@[simp↓]
theorem extractOrdinaryIso_inv_map_hId (l : Adj.Hom a b) :
    (extractOrdinaryIso B).inv.map ((ordinaryLeftAdjointDoubleCategory B).hId l) =
      (representation B).extract.hId l :=
  eq_of_heq ((heq_of_eq ((extractOrdinaryIso B).inv.map_hId l)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- The inverse ordinary comparison preserves vertical identity squares without casts. -/
@[simp↓]
theorem extractOrdinaryIso_inv_map_vId (p : a ⟶ b) :
    (extractOrdinaryIso B).inv.map ((ordinaryLeftAdjointDoubleCategory B).vId p) =
      (representation B).extract.vId p := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_inv_map_vId _ _ _ _ _ p

/-- The inverse ordinary comparison preserves horizontal pasting without casts. -/
@[simp↓]
theorem extractOrdinaryIso_inv_map_hComp {e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p r l m)
    (β : (ordinaryLeftAdjointDoubleCategory B).Cell q t m n) :
    (extractOrdinaryIso B).inv.map ((ordinaryLeftAdjointDoubleCategory B).hComp α β) =
      (representation B).extract.hComp
        ((extractOrdinaryIso B).inv.map α) ((extractOrdinaryIso B).inv.map β) := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_inv_map_hComp _ _ _ _ _ α β

/-- The inverse ordinary comparison preserves vertical pasting without casts. -/
@[simp↓]
theorem extractOrdinaryIso_inv_map_vComp {e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p q l m)
    (β : (ordinaryLeftAdjointDoubleCategory B).Cell q r n t) :
    (extractOrdinaryIso B).inv.map ((ordinaryLeftAdjointDoubleCategory B).vComp α β) =
      (representation B).extract.vComp
        ((extractOrdinaryIso B).inv.map α) ((extractOrdinaryIso B).inv.map β) := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_inv_map_vComp _ _ _ _ _ α β

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

/-- Extracting right-adjoint squares recovers their ordinary double category.
The square map is the identity on genuine ambient 2-cells. Its boundary maps are
exposed so forward and inverse maps compose on the original boundary. -/
@[expose, simps! -isSimp]
def extractOrdinaryIso :
    StrictDoubleIso (representation B).extract (ordinaryRightAdjointDoubleCategory B) :=
  StrictDoubleIso.ofCellEquiv (fun {_ _ _ _ _ _ _ _} ↦ Equiv.refl _)
    (fun l ↦ by
      erw [Equiv.refl_apply, ImplicitDoubleCategory.Representation.extract_hId,
        representation_hId, ordinaryRightAdjointDoubleCategory.hId])
    (fun p ↦ by
      erw [Equiv.refl_apply, ImplicitDoubleCategory.Representation.extract_vId,
        representation_vId, ordinaryRightAdjointDoubleCategory.vId])
    (fun α β ↦ by
      erw [Equiv.refl_apply, ImplicitDoubleCategory.Representation.extract_hComp,
        representation_hComp, ordinaryRightAdjointDoubleCategory.hComp_def]
      rfl)
    (fun α β ↦ by
      erw [Equiv.refl_apply, ImplicitDoubleCategory.Representation.extract_vComp,
        representation_vComp, ordinaryRightAdjointDoubleCategory.vComp_def]
      rfl)

attribute [simp] extractOrdinaryIso_hom_obj extractOrdinaryIso_hom_hMap
  extractOrdinaryIso_hom_vMap extractOrdinaryIso_inv_obj extractOrdinaryIso_inv_hMap
  extractOrdinaryIso_inv_vMap

variable {B} {a b c d : B} {p : a ⟶ b} {q : c ⟶ d}
  {l : Adj.Hom a c} {r : Adj.Hom b d}

/-- Applying the inverse ordinary comparison after the forward one fixes each extracted
right-adjoint square. -/
@[simp]
theorem extractOrdinaryIso_inv_map_hom_map
    (β : (representation B).extract.Cell p q l r) :
    (extractOrdinaryIso B).inv.map ((extractOrdinaryIso B).hom.map β) = β := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_inv_map_hom_map _ _ _ _ _ β

/-- Applying the forward ordinary comparison after its inverse fixes each ordinary
right-adjoint square. -/
@[simp]
theorem extractOrdinaryIso_hom_map_inv_map
    (β : (ordinaryRightAdjointDoubleCategory B).Cell p q l r) :
    (extractOrdinaryIso B).hom.map ((extractOrdinaryIso B).inv.map β) = β := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_hom_map_inv_map _ _ _ _ _ β

/-- The forward ordinary comparison preserves horizontal identity squares without casts. -/
@[simp↓]
theorem extractOrdinaryIso_hom_map_hId (l : Adj.Hom a b) :
    (extractOrdinaryIso B).hom.map ((representation B).extract.hId l) =
      (ordinaryRightAdjointDoubleCategory B).hId l :=
  eq_of_heq ((heq_of_eq ((extractOrdinaryIso B).hom.map_hId l)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- The forward ordinary comparison preserves vertical identity squares without casts. -/
@[simp↓]
theorem extractOrdinaryIso_hom_map_vId (p : a ⟶ b) :
    (extractOrdinaryIso B).hom.map ((representation B).extract.vId p) =
      (ordinaryRightAdjointDoubleCategory B).vId p := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_hom_map_vId _ _ _ _ _ p

/-- The forward ordinary comparison preserves horizontal pasting without casts. -/
@[simp↓]
theorem extractOrdinaryIso_hom_map_hComp {e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (representation B).extract.Cell p r l m)
    (β : (representation B).extract.Cell q t m n) :
    (extractOrdinaryIso B).hom.map ((representation B).extract.hComp α β) =
      (ordinaryRightAdjointDoubleCategory B).hComp
        ((extractOrdinaryIso B).hom.map α) ((extractOrdinaryIso B).hom.map β) := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_hom_map_hComp _ _ _ _ _ α β

/-- The forward ordinary comparison preserves vertical pasting without casts. -/
@[simp↓]
theorem extractOrdinaryIso_hom_map_vComp {e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (representation B).extract.Cell p q l m)
    (β : (representation B).extract.Cell q r n t) :
    (extractOrdinaryIso B).hom.map ((representation B).extract.vComp α β) =
      (ordinaryRightAdjointDoubleCategory B).vComp
        ((extractOrdinaryIso B).hom.map α) ((extractOrdinaryIso B).hom.map β) := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_hom_map_vComp _ _ _ _ _ α β

/-- The inverse ordinary comparison preserves horizontal identity squares without casts. -/
@[simp↓]
theorem extractOrdinaryIso_inv_map_hId (l : Adj.Hom a b) :
    (extractOrdinaryIso B).inv.map ((ordinaryRightAdjointDoubleCategory B).hId l) =
      (representation B).extract.hId l :=
  eq_of_heq ((heq_of_eq ((extractOrdinaryIso B).inv.map_hId l)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- The inverse ordinary comparison preserves vertical identity squares without casts. -/
@[simp↓]
theorem extractOrdinaryIso_inv_map_vId (p : a ⟶ b) :
    (extractOrdinaryIso B).inv.map ((ordinaryRightAdjointDoubleCategory B).vId p) =
      (representation B).extract.vId p := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_inv_map_vId _ _ _ _ _ p

/-- The inverse ordinary comparison preserves horizontal pasting without casts. -/
@[simp↓]
theorem extractOrdinaryIso_inv_map_hComp {e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryRightAdjointDoubleCategory B).Cell p r l m)
    (β : (ordinaryRightAdjointDoubleCategory B).Cell q t m n) :
    (extractOrdinaryIso B).inv.map ((ordinaryRightAdjointDoubleCategory B).hComp α β) =
      (representation B).extract.hComp
        ((extractOrdinaryIso B).inv.map α) ((extractOrdinaryIso B).inv.map β) := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_inv_map_hComp _ _ _ _ _ α β

/-- The inverse ordinary comparison preserves vertical pasting without casts. -/
@[simp↓]
theorem extractOrdinaryIso_inv_map_vComp {e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryRightAdjointDoubleCategory B).Cell p q l m)
    (β : (ordinaryRightAdjointDoubleCategory B).Cell q r n t) :
    (extractOrdinaryIso B).inv.map ((ordinaryRightAdjointDoubleCategory B).vComp α β) =
      (representation B).extract.vComp
        ((extractOrdinaryIso B).inv.map α) ((extractOrdinaryIso B).inv.map β) := by
  dsimp only [extractOrdinaryIso]
  exact StrictDoubleIso.ofCellEquiv_inv_map_vComp _ _ _ _ _ α β

end rightAdjointDoubleCategory

/-- The extracted represented mates isomorphism and ordinary mates agree through
the two comparisons, as an equality of full strict double isomorphisms. -/
theorem extract_mates_trans_extractOrdinaryIso :
    (representedMatesDoubleIso B).extract.trans (rightAdjointDoubleCategory.extractOrdinaryIso B) =
      (leftAdjointDoubleCategory.extractOrdinaryIso B).trans (ordinaryMatesDoubleIso B) := by
  apply StrictDoubleIso.ext
  simp only [StrictDoubleIso.trans_hom, RepresentedImplicitDoubleIso.extract_hom]
  refine StrictDoubleFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) ?_
  intro a b c d p q l r α
  apply heq_of_eq
  erw [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.comp_map,
    rightAdjointDoubleCategory.extractOrdinaryIso_hom_map,
    ordinaryRightAdjointDoubleCategory.mates_map,
    leftAdjointDoubleCategory.cellEquiv_extractOrdinaryIso_hom_map]
  -- The represented functor equality also identifies its generator maps.
  -- Use heterogeneous congruence to retain these dependent boundary indices.
  have h := congr_arg_heq
    (fun F : ImplicitDoubleFunctor (leftAdjointDoubleCategory B)
      (rightAdjointDoubleCategory B) ↦ F.mapSquare α)
    (representedMatesDoubleIso_hom_toImplicitDoubleFunctor B)
  apply eq_of_heq
  refine HEq.trans ?_ (h.trans ?_)
  · erw [Equiv.refl_apply, RepresentedImplicitDoubleFunctor.extract_map]
    rfl
  · apply heq_of_eq
    erw [ImplicitDoubleFunctor.mapSquare_def]
    erw [DoubleCategoryStruct.Cell.cast_rfl, rightAdjointDoubleCategory.mates_map]
    rfl

variable {B} {a b c d : B} {p : a ⟶ b} {q : c ⟶ d}
  {l : Adj.Hom a c} {r : Adj.Hom b d}

/-- On any ordinary left-adjoint square, extracting represented mates through the two
comparisons agrees with ordinary mates. -/
theorem extract_representedMates_map
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p q l r) :
    (rightAdjointDoubleCategory.extractOrdinaryIso B).hom.map
      ((representedMatesDoubleIso B).extract.hom.map
        ((leftAdjointDoubleCategory.extractOrdinaryIso B).inv.map α)) =
      (ordinaryMatesDoubleIso B).hom.map α := by
  have hc := StrictDoubleFunctor.hcongr_map
    (congrArg StrictDoubleIso.hom (extract_mates_trans_extractOrdinaryIso B))
    ((leftAdjointDoubleCategory.extractOrdinaryIso B).inv.map α)
  -- Congruence retains dependent boundary indices; the comparisons fix all edges.
  apply eq_of_heq
  exact hc.trans (congr_arg_heq (fun β ↦ (ordinaryMatesDoubleIso B).hom.map β)
    (leftAdjointDoubleCategory.extractOrdinaryIso_hom_map_inv_map α))

/-- On any ordinary right-adjoint square, extracting the inverse represented mates through
the two comparisons agrees with the inverse ordinary mates. -/
theorem extract_representedMates_inv_map
    (β : (ordinaryRightAdjointDoubleCategory B).Cell p q l r) :
    (leftAdjointDoubleCategory.extractOrdinaryIso B).hom.map
      ((representedMatesDoubleIso B).extract.inv.map
        ((rightAdjointDoubleCategory.extractOrdinaryIso B).inv.map β)) =
      (ordinaryMatesDoubleIso B).inv.map β := by
  have hc := StrictDoubleFunctor.hcongr_map
    (congrArg StrictDoubleIso.inv (extract_mates_trans_extractOrdinaryIso B)) β
  exact (congrArg (leftAdjointDoubleCategory.extractOrdinaryIso B).hom.map
    (eq_of_heq hc)).trans (leftAdjointDoubleCategory.extractOrdinaryIso_hom_map_inv_map _)

end TauCeti.Bicategory
