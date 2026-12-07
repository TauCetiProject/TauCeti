/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Radical.Quotient.Basic
public import TauCeti.CategoryTheory.Skeletal
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import Mathlib.LinearAlgebra.FreeModule.Basic
-- Non-public: the dimension–cardinality comparison is used only inside proofs.
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The quiver of irreducible morphisms of a linear category

Let `C` be a `k`-linear category over a division ring `k`, and let `P` be a property of objects
of `C`, such as finite generation or pointwise finite dimensionality. The vertices of
`TauCeti.IrreducibleMorphismQuiver k P` are the isomorphism classes of indecomposable objects
satisfying `P`. For each pair of vertices, choose representatives and a `k`-basis of their space
`rad / rad²` of irreducible morphisms, `TauCeti.irreducibleMorphismSpace`; the arrows index that
basis.

The number of arrows is independent of the representatives (`card_arrows_of`, `mk_arrows_of`).
Between objects with local endomorphism rings, in a category with binary biproducts, every basis
vector is represented by an irreducible morphism
(`exists_isIrreducibleMorphism_irreducibleMorphismMk_eq_arrowBasis`), and an arrow exists exactly
when an irreducible morphism exists (`nonempty_arrows_of_iff`). No finiteness of the morphism
spaces is needed for these statements; it is needed only for finiteness of the arrow sets.

When every indecomposable has endomorphism ring with residue division ring `k`, as over an
algebraically closed field for finite-dimensional objects, this is the underlying quiver of the
Auslander–Reiten quiver. Over other fields the arrows index a basis over the ground field, not
over the residue division rings, so the valuations of the Auslander–Reiten quiver are not
recorded.

Let `C` and `D` be preadditive categories with binary biproducts, and let `E : C ≌ D` be an
equivalence that identifies object properties `P` and `P'`, with `P'` closed under isomorphisms.
Then `E` identifies the vertices of the two quivers
(`CategoryTheory.Equivalence.irreducibleMorphismQuiverVertexEquiv`), and if `E` is `k`-linear over
the division ring `k`, corresponding pairs of vertices are joined by arrow sets of the same
cardinality (`CategoryTheory.Equivalence.lift_mk_arrows_irreducibleMorphismQuiverVertexEquiv`,
and `CategoryTheory.Equivalence.card_arrows_irreducibleMorphismQuiverVertexEquiv` for
`Nat.card`).

The vertex type is a structure wrapping Mathlib's `CategoryTheory.Skeleton` of the full
subcategory, identified with it by `IrreducibleMorphismQuiver.equivSkeleton`, so that the ground
ring `k` determining the arrows is part of the type. The choices of representatives and bases
are noncomputable.

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Vol. I (2006), IV.1.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), VII.1.
-/

public section

namespace TauCeti

open CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasBinaryBiproducts C]

/-- The isomorphism classes of indecomposable objects satisfying `P`. Its quiver structure, over
a division ring `k` acting linearly on `C`, has as arrows a chosen `k`-basis of `rad / rad²`
between representatives. -/
@[ext]
structure IrreducibleMorphismQuiver (k : Type w) (P : ObjectProperty C) where
  /-- The isomorphism class, as an element of Mathlib's skeleton of the full subcategory. -/
  isoClass : Skeleton (ObjectProperty.FullSubcategory fun X : C ↦ P X ∧ Indecomposable X)

namespace IrreducibleMorphismQuiver

variable {k : Type w} {P : ObjectProperty C}

/-- The vertices are the skeleton of the indecomposable objects satisfying `P`. -/
def equivSkeleton : IrreducibleMorphismQuiver k P ≃
    Skeleton (ObjectProperty.FullSubcategory fun X : C ↦ P X ∧ Indecomposable X) where
  toFun a := a.isoClass
  invFun a := ⟨a⟩

/-- `equivSkeleton` reads off the skeleton class. -/
@[simp]
theorem equivSkeleton_apply (a : IrreducibleMorphismQuiver k P) :
    equivSkeleton a = a.isoClass :=
  (rfl)

/-- The inverse of `equivSkeleton` wraps a skeleton class. -/
@[simp]
theorem isoClass_equivSkeleton_symm
    (a : Skeleton (ObjectProperty.FullSubcategory fun X : C ↦ P X ∧ Indecomposable X)) :
    (equivSkeleton.symm a : IrreducibleMorphismQuiver k P).isoClass = a :=
  (rfl)

/-- The vertex represented by an indecomposable object satisfying `P`. -/
def of (k : Type w) {M : C} (hM : P M) (hI : Indecomposable M) : IrreducibleMorphismQuiver k P :=
  ⟨toSkeleton ⟨M, hM, hI⟩⟩

/-- The vertex of an object corresponds to its skeleton class. -/
@[simp]
theorem isoClass_of {M : C} (hM : P M) (hI : Indecomposable M) :
    (of k hM hI).isoClass =
      toSkeleton (⟨M, hM, hI⟩ : ObjectProperty.FullSubcategory
        fun X : C ↦ P X ∧ Indecomposable X) :=
  (rfl)

/-- A skeleton class becomes the vertex of the same object. -/
@[simp]
theorem equivSkeleton_symm_toSkeleton
    (M : ObjectProperty.FullSubcategory fun X : C ↦ P X ∧ Indecomposable X) :
    equivSkeleton.symm (toSkeleton M) = of k M.property.1 M.property.2 :=
  (rfl)

/-- Two objects determine the same vertex exactly when they are isomorphic. -/
@[simp]
theorem of_eq_of_iff {M N : C} (hM : P M) (hI : Indecomposable M)
    (hN : P N) (hJ : Indecomposable N) :
    of k hM hI = of k hN hJ ↔ Nonempty (M ≅ N) := by
  rw [IrreducibleMorphismQuiver.ext_iff, isoClass_of, isoClass_of]
  exact ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _

/-- A chosen object in the isomorphism class of a vertex. -/
noncomputable def representative (a : IrreducibleMorphismQuiver k P) : C :=
  ((fromSkeleton _).obj a.isoClass).obj

/-- A representative satisfies `P` and is indecomposable. -/
theorem representative_property (a : IrreducibleMorphismQuiver k P) :
    P a.representative ∧ Indecomposable a.representative :=
  ((fromSkeleton _).obj a.isoClass).property

/-- The chosen representative of an object's vertex is isomorphic to that object. -/
noncomputable def representativeIso (k : Type w) {M : C} (hM : P M) (hI : Indecomposable M) :
    (of k hM hI).representative ≅ M :=
  ObjectProperty.ι _ |>.mapIso (fromSkeletonToSkeletonIso
    (⟨M, hM, hI⟩ : ObjectProperty.FullSubcategory fun X : C ↦ P X ∧ Indecomposable X))

/-- Taking the class of a chosen representative recovers the vertex. -/
@[simp]
theorem of_representative (a : IrreducibleMorphismQuiver k P) :
    of k a.representative_property.1 a.representative_property.2 = a :=
  IrreducibleMorphismQuiver.ext (toSkeleton_fromSkeleton_obj a.isoClass)

variable [DivisionRing k] [Linear k C]

/-- Arrows index a ground-ring basis of the irreducible morphism space between
representatives. -/
noncomputable instance : Quiver (IrreducibleMorphismQuiver k P) where
  Hom a b := Module.Free.ChooseBasisIndex k
    (irreducibleMorphismSpace k a.representative b.representative)

/-- The basis of `rad / rad²` indexed by the arrows of the quiver. -/
noncomputable def arrowBasis (a b : IrreducibleMorphismQuiver k P) :
    Module.Basis (a ⟶ b) k (irreducibleMorphismSpace k a.representative b.representative) :=
  Module.Free.chooseBasis k _

instance (a b : IrreducibleMorphismQuiver k P)
    [FiniteDimensional k (irreducibleMorphismSpace k a.representative b.representative)] :
    Finite (a ⟶ b) :=
  Module.Finite.finite_basis (arrowBasis a b)

/-- The cardinality of the set of arrows is the rank of the irreducible morphism space. -/
theorem mk_arrows (a b : IrreducibleMorphismQuiver k P) :
    Cardinal.mk (a ⟶ b) =
      Module.rank k (irreducibleMorphismSpace k a.representative b.representative) :=
  (arrowBasis a b).mk_eq_rank''

/-- The cardinality of the set of arrows can be computed on any representatives of the two
classes. -/
theorem mk_arrows_of {M N : C} (hM : P M) (hI : Indecomposable M)
    (hN : P N) (hJ : Indecomposable N) :
    Cardinal.mk (of k hM hI ⟶ of k hN hJ) = Module.rank k (irreducibleMorphismSpace k M N) := by
  rw [mk_arrows]
  exact (irreducibleMorphismSpaceCongr k (representativeIso k hM hI)
    (representativeIso k hN hJ)).rank_eq

/-- The arrow count is the dimension of the irreducible morphism space. Both sides are `0` when
that space is infinite-dimensional. -/
theorem card_arrows (a b : IrreducibleMorphismQuiver k P) :
    Nat.card (a ⟶ b) =
      Module.finrank k (irreducibleMorphismSpace k a.representative b.representative) := by
  simpa only [Cardinal.toNat_mk, Module.finrank] using congrArg Cardinal.toNat (mk_arrows a b)

/-- The arrow count can be computed on any representatives of the two classes. -/
theorem card_arrows_of {M N : C} (hM : P M) (hI : Indecomposable M)
    (hN : P N) (hJ : Indecomposable N) :
    Nat.card (of k hM hI ⟶ of k hN hJ) =
      Module.finrank k (irreducibleMorphismSpace k M N) := by
  simpa only [Cardinal.toNat_mk, Module.finrank] using
    congrArg Cardinal.toNat (mk_arrows_of hM hI hN hJ)

/-- There is an arrow between two vertices exactly when the irreducible morphism space between
their representatives is nonzero. -/
theorem nonempty_arrows_iff (a b : IrreducibleMorphismQuiver k P) :
    Nonempty (a ⟶ b) ↔
      Nontrivial (irreducibleMorphismSpace k a.representative b.representative) := by
  refine ⟨fun ⟨i⟩ ↦ nontrivial_of_ne _ 0 ((arrowBasis a b).ne_zero i), fun _ ↦ ?_⟩
  exact (arrowBasis a b).index_nonempty

/-- Every arrow's basis vector is represented by an irreducible morphism, when the two
representatives have local endomorphism rings. -/
theorem exists_isIrreducibleMorphism_irreducibleMorphismMk_eq_arrowBasis
    (a b : IrreducibleMorphismQuiver k P)
    [IsLocalRing (End a.representative)] [IsLocalRing (End b.representative)] (i : a ⟶ b) :
    ∃ f : jacobsonRadicalSubmodule k a.representative b.representative,
      IsIrreducibleMorphism (f : a.representative ⟶ b.representative) ∧
        irreducibleMorphismMk k _ _ f = arrowBasis a b i :=
  exists_isIrreducibleMorphism_irreducibleMorphismMk_eq ((arrowBasis a b).ne_zero i)

/-- Between objects with local endomorphism rings, there is an arrow between their classes
exactly when they admit an irreducible morphism. -/
theorem nonempty_arrows_of_iff {M N : C} (hM : P M) (hI : Indecomposable M)
    (hN : P N) (hJ : Indecomposable N) [IsLocalRing (End M)] [IsLocalRing (End N)] :
    Nonempty (of k hM hI ⟶ of k hN hJ) ↔ ∃ f : M ⟶ N, IsIrreducibleMorphism f := by
  rw [nonempty_arrows_iff, ← nontrivial_irreducibleMorphismSpace_iff (k := k)]
  exact (irreducibleMorphismSpaceCongr k (representativeIso k hM hI)
    (representativeIso k hN hJ)).nontrivial_congr

end IrreducibleMorphismQuiver

end TauCeti

/-! ### Transport along an equivalence of categories -/

namespace CategoryTheory.Equivalence

open TauCeti Limits IrreducibleMorphismQuiver

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]
  {P : ObjectProperty C} {P' : ObjectProperty D} [P'.IsClosedUnderIsomorphisms]
  (E : C ≌ D) (k : Type w) (h : ∀ M : C, P' (E.functor.obj M) ↔ P M)

/-- Let the categories be preadditive with binary biproducts, and let `P'` be closed under
isomorphisms. An equivalence of categories that identifies the
object properties `P` and `P'` identifies the vertices of their quivers of irreducible morphisms:
the isomorphism class of an indecomposable object `M` is sent to the isomorphism class of its
image. -/
noncomputable def irreducibleMorphismQuiverVertexEquiv :
    IrreducibleMorphismQuiver k P ≃ IrreducibleMorphismQuiver k P' :=
  equivSkeleton.trans <|
    (E.indecomposableEquivalence h).skeletonIsoCat.objEquiv.trans equivSkeleton.symm

/-- The vertex correspondence sends the class of an object to the class of its image. -/
@[simp]
theorem irreducibleMorphismQuiverVertexEquiv_of {M : C} (hM : P M) (hI : Indecomposable M) :
    E.irreducibleMorphismQuiverVertexEquiv k h (of k hM hI) =
      of k ((h M).2 hM) (E.indecomposable_functor_obj hI) := by
  let X : ObjectProperty.FullSubcategory (fun N : C ↦ P N ∧ Indecomposable N) := ⟨M, hM, hI⟩
  let F := E.indecomposableEquivalence h
  have hX : F.skeletonIsoCat.objEquiv (toSkeleton X) = toSkeleton (F.functor.obj X) :=
    F.functor.mapSkeleton_obj_toSkeleton X
  simp only [irreducibleMorphismQuiverVertexEquiv, Equiv.trans_apply, equivSkeleton_apply,
    isoClass_of]
  rw [hX, equivSkeleton_symm_toSkeleton, of_eq_of_iff]
  exact ⟨eqToIso (E.indecomposableEquivalence_functor_obj_obj h X)⟩

variable [DivisionRing k] [Linear k C] [Linear k D] [E.functor.Linear k]

/-- Over a division ring `k`, a `k`-linear equivalence preserves the cardinality of the set of
arrows between two vertices of the quiver of irreducible morphisms, as cardinals lifted to a
common universe. No additivity hypothesis is needed: the functor of an equivalence between
categories with binary biproducts is additive. -/
theorem lift_mk_arrows_irreducibleMorphismQuiverVertexEquiv
    (a b : IrreducibleMorphismQuiver k P) :
    Cardinal.lift.{v} (Cardinal.mk (E.irreducibleMorphismQuiverVertexEquiv k h a ⟶
        E.irreducibleMorphismQuiverVertexEquiv k h b)) =
      Cardinal.lift.{v'} (Cardinal.mk (a ⟶ b)) := by
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have ha := E.irreducibleMorphismQuiverVertexEquiv_of k h a.representative_property.1
    a.representative_property.2
  have hb := E.irreducibleMorphismQuiverVertexEquiv_of k h b.representative_property.1
    b.representative_property.2
  simp only [of_representative] at ha hb
  rw [ha, hb, mk_arrows_of, mk_arrows]
  exact (E.irreducibleMorphismSpaceEquiv k a.representative b.representative).lift_rank_eq.symm

/-- Over a division ring `k`, a `k`-linear equivalence preserves the `Nat.card` of the set of
arrows between two vertices of the quiver of irreducible morphisms. Here `Nat.card` of an infinite
set is `0`, so the statement compares actual numbers of arrows only where the arrow sets are
finite, that is, where the spaces of irreducible morphisms are finite-dimensional. -/
@[simp]
theorem card_arrows_irreducibleMorphismQuiverVertexEquiv (a b : IrreducibleMorphismQuiver k P) :
    Nat.card (E.irreducibleMorphismQuiverVertexEquiv k h a ⟶
        E.irreducibleMorphismQuiverVertexEquiv k h b) = Nat.card (a ⟶ b) := by
  have hc := congrArg Cardinal.toNat (E.lift_mk_arrows_irreducibleMorphismQuiverVertexEquiv k h a b)
  simpa only [Cardinal.toNat_lift, Cardinal.toNat_mk] using hc

end CategoryTheory.Equivalence
