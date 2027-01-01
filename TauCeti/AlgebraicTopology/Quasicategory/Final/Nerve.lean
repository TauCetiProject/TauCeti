/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.ULift
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Opposites
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation

/-!
# Finality for maps of nerves

The undercategory comparison `CategoryTheory.nerve.cosliceIso` and Mathlib's
`CategoryTheory.nerveAdjunction` identify the fibres tested by `SSet.IsFinal` with nerves
of structured arrow categories. Weak contractibility implies connectedness. The edge
description `CategoryTheory.nerve.homEquiv` turns simplicial connectedness of those nerves
into the zigzag condition for `CategoryTheory.Functor.Final`.
For a right adjoint the unit provides initial objects in these structured arrow categories,
so their nerves are contractible. The nerve of a right adjoint is final
(`CategoryTheory.Functor.isFinal_nerveMap_of_isRightAdjoint`) and stays final after lifting it to a
larger universe (`CategoryTheory.Functor.isFinal_uliftFunctor_map_nerveMap_of_isRightAdjoint`), and
the lifted nerve of a left adjoint has a final opposite
(`CategoryTheory.Functor.isFinal_opFunctor_map_uliftFunctor_map_nerveMap_of_isLeftAdjoint`).

In particular the nerve of the diagonal functor `D ⥤ D × D` is final when `D` has an endofunctor
`J` with natural transformations to the identity functor, componentwise split epimorphisms, and
to a constant functor (`CategoryTheory.Functor.isFinal_nerveMap_diag_of_natTrans`).

For a fully faithful `F : C ⥤ D` such that every object of `D` is a retract of an object in the
image, the objects under an object of `D` that come from `C` are coinitial
(`CategoryTheory.Functor.isFinal_nerveMap_pre_op_of_retract`).

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.1.3.1.
* Kerodon, §1.2.1, Connected Components of Simplicial Sets (Tag 00G5).
-/

public section

universe w v u

open SSet CategoryTheory Limits MorphismProperty Opposite Simplicial

namespace CategoryTheory.Functor

open nerve

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- A map of nerves is final exactly when the structured arrow categories have weakly
contractible nerves, the comma-category condition of HTT Theorem 4.1.3.1. -/
theorem isFinal_nerveMap_iff (F : C ⥤ D) :
    SSet.IsFinal (nerveMap F) ↔ ∀ x : D, IsWeaklyContractible (nerve (StructuredArrow x F)) := by
  rw [SSet.isFinal_iff]
  constructor
  · intro h x
    have := h (nerveEquiv.symm x)
    exact IsWeaklyContractible.of_iso
      (F.nerveCommaIso x).symm
  · intro h y
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective y
    have := h x
    exact IsWeaklyContractible.of_iso (F.nerveCommaIso x)

/-- The nerve of a right adjoint is final. Its structured arrow categories admit initial
objects, given by components of the unit. -/
private theorem isFinal_nerveMap_of_isRightAdjoint_small (F : C ⥤ D) [F.IsRightAdjoint] :
    SSet.IsFinal (nerveMap F) := by
  rw [F.isFinal_nerveMap_iff]
  intro d
  exact IsWeaklyContractible.of_homotopy
    (mkInitialOfLeftAdjoint F (.ofIsRightAdjoint F) d).nerveContraction

section LocallySmall

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The opposite of a map of nerves is final exactly when the nerve of the opposite functor is. -/
theorem isFinal_opFunctor_map_nerveMap_iff (F : C ⥤ D) :
    SSet.IsFinal (opFunctor.map (nerveMap F)) ↔ SSet.IsFinal (nerveMap F.op) := by
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms
      (MorphismProperty.rlp_of_isIso _ (nerve.opIso C).hom),
    ← nerve.opIso_hom_naturality,
    isFinal_postcomp_iff_of_rlp_monomorphisms (MorphismProperty.rlp_of_isIso _ _)]

/-- Lifting the nerve of a functor tests finality on its small models. -/
theorem isFinal_uliftFunctor_map_nerveMap_iff (F : C ⥤ D) :
    SSet.IsFinal (SSet.uliftFunctor.{w}.map (nerveMap F)) ↔
      SSet.IsFinal (nerveMap (AsSmall.down.{v, u, w} ⋙ F ⋙ AsSmall.up.{v, u, w})) := by
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (asSmallIso C).hom),
    ← asSmallIso_hom_naturality,
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (asSmallIso D).hom)]

/-- The nerve of a right adjoint, lifted to any universe, is final. -/
theorem isFinal_uliftFunctor_map_nerveMap_of_isRightAdjoint (F : C ⥤ D) [F.IsRightAdjoint] :
    SSet.IsFinal (SSet.uliftFunctor.{w}.map (nerveMap F)) := by
  -- The lift is the nerve of the right adjoint `AsSmall C ⥤ AsSmall D` given by `F`.
  have : (AsSmall.down.{v, u, w} (C := C)).IsRightAdjoint :=
    inferInstanceAs AsSmall.equiv.inverse.IsRightAdjoint
  have : (AsSmall.up.{v, u, w} (C := D)).IsRightAdjoint :=
    inferInstanceAs AsSmall.equiv.functor.IsRightAdjoint
  rw [isFinal_uliftFunctor_map_nerveMap_iff]
  exact isFinal_nerveMap_of_isRightAdjoint_small _

/-- The nerve of a right adjoint is final, even when morphisms and objects live in
different universes. -/
theorem isFinal_nerveMap_of_isRightAdjoint (F : C ⥤ D) [F.IsRightAdjoint] :
    SSet.IsFinal (nerveMap F) := by
  let e := SSet.uliftFunctorTrivial.{max u v, 0}
  have he := e.hom.naturality (nerveMap F)
  rw [Functor.id_map] at he
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (e.hom.app (nerve C))),
    ← he, isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (e.hom.app (nerve D)))]
  exact isFinal_uliftFunctor_map_nerveMap_of_isRightAdjoint.{0} F

/-- The opposite of the nerve of a left adjoint, lifted to any universe, is final. -/
theorem isFinal_opFunctor_map_uliftFunctor_map_nerveMap_of_isLeftAdjoint (F : C ⥤ D)
    [F.IsLeftAdjoint] :
    SSet.IsFinal (opFunctor.map (SSet.uliftFunctor.{w}.map (nerveMap F))) := by
  have := (Adjunction.ofIsLeftAdjoint F).op.isRightAdjoint
  -- The nerve of `Cᵒᵖ` is the opposite of the nerve of `C`, naturally, also after lifting.
  let e (E : Type u) [Category.{v} E] := SSet.uliftFunctor.{w}.mapIso (opIso E) ≪≫
    opFunctorCompUliftFunctorIso.app (nerve E)
  have he : SSet.uliftFunctor.{w}.map (nerveMap F.op) ≫ (e D).hom =
      (e C).hom ≫ opFunctor.map (SSet.uliftFunctor.map (nerveMap F)) := by
    have h := opFunctorCompUliftFunctorIso.{max u v, w}.hom.naturality (nerveMap F)
    simp only [Functor.comp_map] at h
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, ← h]
    rw [← Functor.map_comp_assoc, opIso_hom_naturality, Functor.map_comp_assoc]
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (e C).hom), ← he,
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (e D).hom)]
  exact F.op.isFinal_uliftFunctor_map_nerveMap_of_isRightAdjoint

end LocallySmall

/-- A functor whose nerve map is final is final in the ordinary sense. -/
theorem final_of_isFinal_nerveMap (F : C ⥤ D)
    (h : SSet.IsFinal (nerveMap F)) : F.Final := by
  constructor
  intro x
  have := F.isFinal_nerveMap_iff.1 h x
  have connected : (nerve (StructuredArrow x F)).IsConnected := inferInstance
  have : Nonempty (StructuredArrow x F) := connected.nonempty.map nerveEquiv
  apply zigzag_isConnected
  intro a b
  obtain ⟨a, rfl⟩ := nerveEquiv.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.surjective b
  have hab := (π₀.mk_eq_mk_iff (X := nerve (StructuredArrow x F)) a b).mp (Subsingleton.elim _ _)
  induction hab with
  | rel _ _ h => exact h.elim fun e ↦ Zigzag.of_hom (nerve.homEquiv e)
  | refl => exact Zigzag.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The nerve of the diagonal functor of `D` is final when `D` has an endofunctor `J` with natural
transformations to the identity functor, componentwise split epimorphisms, and to a constant
functor. -/
theorem isFinal_nerveMap_diag_of_natTrans (J : D ⥤ D) (ι : J ⟶ 𝟭 D) [∀ Y, IsSplitEpi (ι.app Y)]
    {d : D} (τ : J ⟶ (Functor.const D).obj d) : SSet.IsFinal (nerveMap (Functor.diag D)) :=
  (Functor.isFinal_nerveMap_iff _).2 fun x ↦ J.isWeaklyContractible_nerve_structuredArrow_diag ι τ x

section Retract

variable (F : C ⥤ D) [F.Full] [F.Faithful]

variable {P : D} (x : (StructuredArrow P (𝟭 D))ᵒᵖ) {W : C} (r : Retract x.unop.right (F.obj W))

/-- The object `W` of `C`, of which `Q` is a retract, as an object under `P`, for an arrow
`P ⟶ Q`. -/
private def factorizationObj : StructuredArrow P F :=
  StructuredArrow.mk (S := P) (T := F) (Y := W) ((x.unop.hom : P ⟶ x.unop.right) ≫ r.i)

omit [F.Full] [F.Faithful] in
private lemma factorizationObj_hom :
    (factorizationObj F x r).hom = (x.unop.hom : P ⟶ x.unop.right) ≫ r.i :=
  StructuredArrow.mk_hom_eq_self _

/-- The factorization of an arrow `P ⟶ Q` through an object of `C` of which `Q` is a retract. -/
private def factorization : StructuredArrow x (StructuredArrow.pre P F (𝟭 D)).op :=
  StructuredArrow.mk (Y := op (factorizationObj F x r))
    (Quiver.Hom.op (X := (StructuredArrow.pre P F (𝟭 D)).obj (factorizationObj F x r))
      (Y := x.unop) (StructuredArrow.homMk r.r (by simp [factorizationObj])))

variable {F x} in
/-- The arrow to `Q` of a factorization of `P ⟶ Q` through an object of `C`. -/
private def toTarget (A : StructuredArrow x (StructuredArrow.pre P F (𝟭 D)).op) :
    F.obj A.right.unop.right ⟶ x.unop.right :=
  A.hom.unop.right

omit [F.Full] [F.Faithful] in
private lemma toTarget_factorization : toTarget (factorization F x r) = r.r :=
  (rfl)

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
      -- `show` states each condition on arrows, without the comma-category wrappers around it
      (StructuredArrow.homMk (F.preimage (toTarget A ≫ r.i))
        (show A.right.unop.hom ≫ F.map (F.preimage (toTarget A ≫ r.i)) =
            (factorizationObj F x r).hom from
          (congrArg _ (F.map_preimage _)).trans
            ((StructuredArrow.w_assoc A.hom.unop r.i).trans (factorizationObj_hom F x r).symm))))
    (Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _
      (show F.map (F.preimage (toTarget A ≫ r.i)) ≫ toTarget (factorization F x r) = toTarget A by
        simp [toTarget_factorization])))
  naturality A B φ := by
    have h : φ.right.unop.right ≫ F.preimage (toTarget A ≫ r.i) =
        F.preimage (toTarget B ≫ r.i) :=
      F.map_injective (by
        rw [F.map_comp, F.map_preimage, F.map_preimage, ← Category.assoc, map_comp_toTarget])
    refine StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _ ?_))
    -- `change` removes the comma-category, `op` and `Functor.const` wrappers around the two
    -- composites: their underlying arrows in `C` are the two sides of `h`, up to an identity
    change F.preimage (toTarget B ≫ r.i) ≫ 𝟙 _ =
      φ.right.unop.right ≫ F.preimage (toTarget A ≫ r.i)
    rw [Category.comp_id, h]

end Retract

/-- Among the objects under `P`, those that come from `C` are coinitial, when `F` is fully faithful
and every object of `D` is a retract of an object `F.obj c`. -/
theorem isFinal_nerveMap_pre_op_of_retract (F : C ⥤ D) [F.Full] [F.Faithful]
    (hF : ∀ d, ∃ c, Nonempty (Retract d (F.obj c)))
    (P : D) : SSet.IsFinal (nerveMap (StructuredArrow.pre P F (𝟭 D)).op) :=
  (Functor.isFinal_nerveMap_iff _).2 fun x ↦ by
    obtain ⟨W, ⟨r⟩⟩ := hF x.unop.right
    exact Zigzag.isWeaklyContractible_nerve (.of_inv (factorizationHom F x r))

end CategoryTheory.Functor
