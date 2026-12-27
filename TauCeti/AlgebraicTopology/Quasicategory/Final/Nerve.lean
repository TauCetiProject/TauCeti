/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Final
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
so their nerves are contractible. The nerve of a right adjoint stays final after lifting it to a
larger universe (`CategoryTheory.Functor.isFinal_uliftFunctor_map_nerveMap_of_isRightAdjoint`), and
the lifted nerve of a left adjoint has a final opposite
(`CategoryTheory.Functor.isFinal_opFunctor_map_uliftFunctor_map_nerveMap_of_isLeftAdjoint`).

In particular the nerve of the diagonal functor `D ⥤ D × D` is final when `D` has an endofunctor
`J` with natural transformations to the identity functor, componentwise split epimorphisms, and
to a constant functor (`CategoryTheory.Functor.isFinal_nerveMap_diag_of_natTrans`).

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.1.3.1.
* Kerodon, §1.2.1, Connected Components of Simplicial Sets (Tag 00G5).
-/

public section

universe w v u

open SSet CategoryTheory Limits MorphismProperty Simplicial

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
theorem isFinal_nerveMap_of_isRightAdjoint (F : C ⥤ D) [F.IsRightAdjoint] :
    SSet.IsFinal (nerveMap F) := by
  rw [F.isFinal_nerveMap_iff]
  intro d
  exact IsWeaklyContractible.of_homotopy
    (mkInitialOfLeftAdjoint F (.ofIsRightAdjoint F) d).nerveContraction

section ULift

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Lifting the nerve of a functor tests finality on its small models. -/
theorem isFinal_uliftFunctor_map_nerveMap_iff (F : C ⥤ D) :
    SSet.IsFinal (SSet.uliftFunctor.{w}.map (nerveMap F)) ↔
      SSet.IsFinal (nerveMap (AsSmall.down.{v, u, w} ⋙ F ⋙ AsSmall.up.{v, u, w})) := by
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (asSmallIso C).hom),
    ← asSmallIso_hom_naturality,
    isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (asSmallIso D).hom)]

/-- Lifting a nerve within the lowest universe preserves and reflects finality. -/
theorem isFinal_uliftFunctor_map_nerveMap_iff_zero {A B : Type} [Category.{0} A]
    [Category.{0} B] (F : A ⥤ B) :
    SSet.IsFinal (SSet.uliftFunctor.{0}.map (nerveMap F)) ↔ SSet.IsFinal (nerveMap F) := by
  let e := SSet.uliftFunctorTrivial.{0, 0}
  have h := e.hom.naturality (nerveMap F)
  rw [Functor.id_map] at h
  rw [← isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (e.hom.app (nerve A))),
    ← h, isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ (e.hom.app (nerve B)))]

/-- The nerve of a right adjoint, lifted to any universe, is final. -/
theorem isFinal_uliftFunctor_map_nerveMap_of_isRightAdjoint (F : C ⥤ D) [F.IsRightAdjoint] :
    SSet.IsFinal (SSet.uliftFunctor.{w}.map (nerveMap F)) := by
  -- The lift is the nerve of the right adjoint `AsSmall C ⥤ AsSmall D` given by `F`.
  have : (AsSmall.down.{v, u, w} (C := C)).IsRightAdjoint :=
    inferInstanceAs AsSmall.equiv.inverse.IsRightAdjoint
  have : (AsSmall.up.{v, u, w} (C := D)).IsRightAdjoint :=
    inferInstanceAs AsSmall.equiv.functor.IsRightAdjoint
  rw [isFinal_uliftFunctor_map_nerveMap_iff]
  exact isFinal_nerveMap_of_isRightAdjoint _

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

end ULift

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

end CategoryTheory.Functor
