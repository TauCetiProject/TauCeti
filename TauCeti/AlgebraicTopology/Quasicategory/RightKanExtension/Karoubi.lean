/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Final
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op

/-!
# Functors on a Karoubi envelope are right Kan extensions

Let `C` be a small category and `X` a quasicategory. Every map `G` from the nerve of the Karoubi
envelope of `C` to `X` is a pointwise right Kan extension of its restriction to the nerve of `C`,
without any assumption on limits in `X`. So such a `G` is determined, vertex by vertex and up to
equivalence, by its restriction (`SSet.IsRightKanExtension.exists_edge_isEquivalence`). For the
walking idempotent this says that a splitting of a homotopy-coherent idempotent is a limit of the
idempotent.

The reason is that, for an object `P` of the envelope, the objects under `P` that come from `C` are
coinitial among all objects under `P`: an arrow `P ⟶ Q` factors through the object of `C` of which
`Q` is a retract.

## Main results

* `CategoryTheory.Functor.isFinal_opFunctor_map_nerveMap_iff`: coinitiality of a map of nerves, in
  terms of the opposite functor.
* `SSet.isRightKanExtension_nerveMap_toKaroubi`: functors on the nerve of a Karoubi envelope are
  right Kan extensions of their restrictions.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.5 and §5.1.4.
-/

public section

universe u

open CategoryTheory Idempotents MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial

namespace CategoryTheory

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- The opposite of a map of nerves is final exactly when the nerve of the opposite functor is. -/
theorem Functor.isFinal_opFunctor_map_nerveMap_iff (F : C ⥤ D) :
    SSet.IsFinal (opFunctor.map (nerveMap F)) ↔ SSet.IsFinal (nerveMap F.op) := by
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms
      (MorphismProperty.rlp_of_isIso _ (nerve.opIso C).hom),
    ← nerve.opIso_hom_naturality,
    isFinal_postcomp_iff_of_rlp_monomorphisms (MorphismProperty.rlp_of_isIso _ _)]

namespace Idempotents

/-- A map `h` from an object of `C` to `Q`, seen as a map to the object underlying `Q`, is `h`
followed by the inclusion of `Q`. -/
private lemma toKaroubi_map_hom_f {W : C} {Q : Karoubi C} (h : (toKaroubi C).obj W ⟶ Q) :
    (toKaroubi C).map h.f = h ≫ Q.decompId_i := by
  ext
  exact (Karoubi.comp_p h).symm

private lemma comp_decompId_i_decompId_p {P Q : Karoubi C} (g : P ⟶ Q) :
    (g ≫ Q.decompId_i) ≫ Q.decompId_p = g := by
  rw [Category.assoc, ← Karoubi.decompId, Category.comp_id]

variable (P : Karoubi C) (x : (StructuredArrow P (𝟭 (Karoubi C)))ᵒᵖ)

/-- The object of `C` underlying `Q`, as an object under `P`, for an arrow `P ⟶ Q`. -/
private def factorizationObj : StructuredArrow P (toKaroubi C) :=
  StructuredArrow.mk (S := P) (T := toKaroubi C) (Y := x.unop.right.X)
    ((x.unop.hom : P ⟶ x.unop.right) ≫ Karoubi.decompId_i x.unop.right)

/-- The factorization of an arrow `P ⟶ Q` through the object of `C` underlying `Q`. -/
private def factorization :
    StructuredArrow x (StructuredArrow.pre P (toKaroubi C) (𝟭 _)).op :=
  StructuredArrow.mk (Y := op (factorizationObj P x))
    (Quiver.Hom.op (X := (StructuredArrow.pre P (toKaroubi C) (𝟭 _)).obj (factorizationObj P x))
      (Y := x.unop) (StructuredArrow.homMk (Karoubi.decompId_p x.unop.right)
        (comp_decompId_i_decompId_p (Q := x.unop.right) x.unop.hom)))

variable {P x} in
/-- The arrow to `Q` of a factorization of `P ⟶ Q` through an object of `C`. -/
private def toTarget (A : StructuredArrow x (StructuredArrow.pre P (toKaroubi C) (𝟭 _)).op) :
    (toKaroubi C).obj A.right.unop.right ⟶ x.unop.right :=
  A.hom.unop.right

variable {P x} in
private lemma hom_comp_toTarget
    (A : StructuredArrow x (StructuredArrow.pre P (toKaroubi C) (𝟭 _)).op) :
    A.right.unop.hom ≫ toTarget A = x.unop.hom :=
  StructuredArrow.w A.hom.unop

/-- Every factorization of `P ⟶ Q` through an object of `C` maps to the one through the object
underlying `Q`. -/
private def factorizationHom :
    (Functor.const _).obj (factorization P x) ⟶ 𝟭 _ where
  app A := StructuredArrow.homMk
    (Quiver.Hom.op (X := A.right.unop) (Y := factorizationObj P x)
      (StructuredArrow.homMk (toTarget A).f
        ((congrArg (A.right.unop.hom ≫ ·) (toKaroubi_map_hom_f (toTarget A))).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ Karoubi.decompId_i _) (hom_comp_toTarget A))))))
    (Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _
      ((congrArg (· ≫ Karoubi.decompId_p _) (toKaroubi_map_hom_f (toTarget A))).trans
        (comp_decompId_i_decompId_p (toTarget A)))))
  naturality A B φ := by
    have h : (toKaroubi C).map φ.right.unop.right ≫ toTarget A = toTarget B :=
      congrArg (fun k ↦ k.unop.right) (StructuredArrow.w φ)
    have h' : φ.right.unop.right ≫ (toTarget A).f = (toTarget B).f := by
      rw [← h, Karoubi.comp_f, toKaroubi_map_f]
    refine StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _ ?_))
    exact (Category.comp_id _).trans h'.symm

/-- Among the objects under `P`, those that come from `C` are coinitial. -/
private lemma isFinal_nerveMap_op_pre_toKaroubi :
    SSet.IsFinal (nerveMap (StructuredArrow.pre P (toKaroubi C) (𝟭 _)).op) :=
  (Functor.isFinal_nerveMap_iff _).2 fun x ↦
    Zigzag.isWeaklyContractible_nerve (.of_inv (factorizationHom P x))

end Idempotents

end CategoryTheory

namespace SSet

variable {C : Type u} [Category.{u} C] {X : SSet.{u}} [Quasicategory X]

/-- **Functors on a Karoubi envelope are right Kan extensions of their restrictions.** Let `X` be a
quasicategory and let `G` be a map to `X` from the nerve of the Karoubi envelope of a small category
`C`, with restriction `F` to the nerve of `C`. Then `G`, with the constant homotopy, is a pointwise
right Kan extension of `F`. -/
theorem isRightKanExtension_nerveMap_toKaroubi {F : nerve C ⟶ X} (G : nerve (Karoubi C) ⟶ X)
    (h : nerveMap (toKaroubi C) ≫ G = F) :
    IsRightKanExtension (nerveMap (toKaroubi C))
      (.mk' (fst _ _ ≫ F) (by simp [h]) (by simp) : Homotopy (nerveMap (toKaroubi C) ≫ G) F) := by
  refine (isRightKanExtension_strict_iff h).2 fun b ↦ ?_
  obtain ⟨P, rfl⟩ := nerveEquiv.symm.surjective b
  refine comma.isLimit_pointwiseCone_of_isFinal_op ?_ G h
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms
      (MorphismProperty.rlp_of_isIso _ (opFunctor.map ((toKaroubi C).nerveCommaIso P).hom)),
    ← Functor.map_comp, Functor.nerveCommaIso_hom_toCoslice, Functor.map_comp,
    isFinal_postcomp_iff_of_rlp_monomorphisms (MorphismProperty.rlp_of_isIso _ _),
    Functor.isFinal_opFunctor_map_nerveMap_iff]
  exact isFinal_nerveMap_op_pre_toKaroubi P

end SSet
