/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Final.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Final

/-!
# Right Kan extensions along a retract-dense functor

Let `F : C ⥤ D` be a fully faithful functor of small categories such that every object of `D` is a
retract of an object in the image of `F`, and let `X` be a quasicategory. Every map `G` from the
nerve of `D` to `X` is a pointwise right Kan extension of its restriction to the nerve of `C`,
without any assumption on limits in `X`. So such a `G` is determined, vertex by vertex and up to
equivalence, by its restriction (`SSet.IsRightKanExtension.exists_edge_isEquivalence`). The main
example is the inclusion of `C` into its Karoubi envelope. For the walking idempotent this says that
a splitting of a homotopy-coherent idempotent is a limit of the idempotent.

The reason is that, for an object `P` of `D`, the objects under `P` that come from `C` are coinitial
among all objects under `P`: an arrow `P ⟶ Q` factors through an object of `C` of which `Q` is a
retract.

## Main results

* `SSet.isRightKanExtension_nerveMap_of_retract`: every map on the nerve of `D` is a right Kan
  extension of its restriction along `F`.
* `SSet.isRightKanExtension_nerveMap_toKaroubi`: functors on the nerve of a Karoubi envelope are
  right Kan extensions of their restrictions.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.5 and §5.1.4.
-/

public section

universe u

open CategoryTheory Idempotents MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial

namespace CategoryTheory

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) [F.Full] [F.Faithful]

section Retract

variable {P : D} (x : (StructuredArrow P (𝟭 D))ᵒᵖ) {W : C} (r : Retract x.unop.right (F.obj W))

/-- The object `W` of `C`, of which `Q` is a retract, as an object under `P`, for an arrow
`P ⟶ Q`. -/
private def factorizationObj : StructuredArrow P F :=
  StructuredArrow.mk (S := P) (T := F) (Y := W) ((x.unop.hom : P ⟶ x.unop.right) ≫ r.i)

/-- The factorization of an arrow `P ⟶ Q` through an object of `C` of which `Q` is a retract. -/
private def factorization : StructuredArrow x (StructuredArrow.pre P F (𝟭 D)).op :=
  StructuredArrow.mk (Y := op (factorizationObj F x r))
    (Quiver.Hom.op (X := (StructuredArrow.pre P F (𝟭 D)).obj (factorizationObj F x r))
      (Y := x.unop) (StructuredArrow.homMk r.r (by
        change (x.unop.hom ≫ r.i) ≫ r.r = x.unop.hom
        rw [Category.assoc, r.retract]
        exact Category.comp_id _)))

variable {F x} in
/-- The arrow to `Q` of a factorization of `P ⟶ Q` through an object of `C`. -/
private def toTarget (A : StructuredArrow x (StructuredArrow.pre P F (𝟭 D)).op) :
    F.obj A.right.unop.right ⟶ x.unop.right :=
  A.hom.unop.right

omit [F.Full] [F.Faithful] in
variable {F x} in
private lemma hom_comp_toTarget (A : StructuredArrow x (StructuredArrow.pre P F (𝟭 D)).op) :
    A.right.unop.hom ≫ toTarget A = x.unop.hom := by
  simpa [toTarget] using StructuredArrow.w A.hom.unop

omit [F.Full] [F.Faithful] in
variable {F x} in
private lemma map_comp_toTarget {A B : StructuredArrow x (StructuredArrow.pre P F (𝟭 D)).op}
    (φ : A ⟶ B) : F.map φ.right.unop.right ≫ toTarget A = toTarget B := by
  simpa [toTarget] using congrArg (fun k ↦ k.unop.right) (StructuredArrow.w φ)

/-- Every factorization of `P ⟶ Q` through an object of `C` maps to the one through `W`. -/
private noncomputable def factorizationHom :
    (Functor.const _).obj (factorization F x r) ⟶ 𝟭 _ where
  app A := StructuredArrow.homMk
    (Quiver.Hom.op (X := A.right.unop) (Y := factorizationObj F x r)
      (StructuredArrow.homMk (F.preimage (toTarget A ≫ r.i)) (by
        change A.right.unop.hom ≫ F.map (F.preimage (toTarget A ≫ r.i)) = x.unop.hom ≫ r.i
        rw [F.map_preimage, ← Category.assoc, hom_comp_toTarget])))
    (Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _ (by
      change F.map (F.preimage (toTarget A ≫ r.i)) ≫ r.r = toTarget A
      rw [F.map_preimage, Category.assoc, r.retract]
      exact Category.comp_id _)))
  naturality A B φ := by
    have h : φ.right.unop.right ≫ F.preimage (toTarget A ≫ r.i) =
        F.preimage (toTarget B ≫ r.i) :=
      F.map_injective (by
        rw [F.map_comp, F.map_preimage, F.map_preimage, ← Category.assoc, map_comp_toTarget])
    refine StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _ ?_))
    change F.preimage (toTarget B ≫ r.i) ≫ 𝟙 _ =
      φ.right.unop.right ≫ F.preimage (toTarget A ≫ r.i)
    rw [Category.comp_id, h]

end Retract

/-- Among the objects under `P`, those that come from `C` are coinitial. -/
private lemma isFinal_nerveMap_op_pre_of_retract (hF : ∀ d, ∃ c, Nonempty (Retract d (F.obj c)))
    (P : D) : SSet.IsFinal (nerveMap (StructuredArrow.pre P F (𝟭 D)).op) :=
  (Functor.isFinal_nerveMap_iff _).2 fun x ↦ by
    obtain ⟨W, ⟨r⟩⟩ := hF x.unop.right
    exact Zigzag.isWeaklyContractible_nerve (.of_inv (factorizationHom F x r))

end CategoryTheory

namespace SSet

variable {C D : Type u} [Category.{u} C] [Category.{u} D] {X : SSet.{u}} [Quasicategory X]

/-- **Maps are right Kan extensions of their restrictions along retract-dense functors.** Let
`F : C ⥤ D` be a fully faithful functor of small categories such that every object of `D` is a
retract of some `F.obj c`. Let `G` be a map from the nerve of `D` to a quasicategory `X`, with
restriction `H` to the nerve of `C`. Then `G`, with the constant homotopy, is a pointwise right Kan
extension of `H`. -/
theorem isRightKanExtension_nerveMap_of_retract (F : C ⥤ D) [F.Full] [F.Faithful]
    (hF : ∀ d, ∃ c, Nonempty (Retract d (F.obj c))) {H : nerve C ⟶ X} (G : nerve D ⟶ X)
    (h : nerveMap F ≫ G = H) :
    IsRightKanExtension (nerveMap F)
      (.mk' (fst _ _ ≫ H) (by simp [h]) (by simp) : Homotopy (nerveMap F ≫ G) H) := by
  refine (isRightKanExtension_strict_iff h).2 fun b ↦ ?_
  obtain ⟨P, rfl⟩ := nerveEquiv.symm.surjective b
  refine comma.isLimit_pointwiseCone_of_isFinal_op ?_ G h
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms
      (MorphismProperty.rlp_of_isIso _ (opFunctor.map (F.nerveCommaIso P).hom)),
    ← Functor.map_comp, Functor.nerveCommaIso_hom_toCoslice, Functor.map_comp,
    isFinal_postcomp_iff_of_rlp_monomorphisms (MorphismProperty.rlp_of_isIso _ _),
    Functor.isFinal_opFunctor_map_nerveMap_iff]
  exact isFinal_nerveMap_op_pre_of_retract F hF P

/-- **Functors on a Karoubi envelope are right Kan extensions of their restrictions.** Let `X` be a
quasicategory and let `G` be a map to `X` from the nerve of the Karoubi envelope of a small category
`C`, with restriction `H` to the nerve of `C`. Then `G`, with the constant homotopy, is a pointwise
right Kan extension of `H`. -/
theorem isRightKanExtension_nerveMap_toKaroubi {H : nerve C ⟶ X} (G : nerve (Karoubi C) ⟶ X)
    (h : nerveMap (toKaroubi C) ≫ G = H) :
    IsRightKanExtension (nerveMap (toKaroubi C))
      (.mk' (fst _ _ ≫ H) (by simp [h]) (by simp) : Homotopy (nerveMap (toKaroubi C) ≫ G) H) :=
  isRightKanExtension_nerveMap_of_retract (toKaroubi C)
    (fun P ↦ ⟨P.X, ⟨⟨P.decompId_i, P.decompId_p, P.decompId.symm⟩⟩⟩) G h

end SSet
