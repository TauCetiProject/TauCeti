/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic

import TauCeti.Algebra.Homology.ShortComplex.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.Reflective

/-!
# Torsion pairs in abelian categories

A *torsion pair* `(T, F)` in an abelian category consists of two classes of objects, closed under
isomorphisms, such that every morphism from an object of `T` to an object of `F` vanishes and every
object `X` has a *torsion sequence*: a short exact sequence `0 ⟶ A ⟶ X ⟶ B ⟶ 0` with `A` in `T`
and `B` in `F`.

Mathlib's `CategoryTheory.Abelian.TorsionTheory` asks that `T` and `F` be the orthogonals of each
other, and does not ask for torsion sequences. `CategoryTheory.Abelian.TorsionPair` extends it by
the torsion sequences. The orthogonality follows from the definition above, by
`CategoryTheory.Abelian.TorsionPair.of_le_rightOrthogonal`. The closure of `T` under quotients and
extensions, and of `F` under subobjects and extensions, are Mathlib's instances for
`CategoryTheory.Abelian.IsTorsionClass` and `CategoryTheory.Abelian.IsTorsionFreeClass`.

Torsion sequences are functorial in `X`, and unique up to unique isomorphism, by
`CategoryTheory.ShortComplex.Exact.existsUnique_hom` and
`CategoryTheory.ObjectProperty.existsUnique_shortComplex_iso_of_le_rightOrthogonal`. These only use
that the morphisms from `T` to `F` vanish.

## Main definitions and results

* `CategoryTheory.Abelian.TorsionPair T F`: the classes `T` and `F` form a torsion pair.
* `CategoryTheory.Abelian.torsionPair_iff`: a torsion pair is a torsion theory with torsion
  sequences.
* `CategoryTheory.Abelian.TorsionPair.of_le_rightOrthogonal`: classes closed under isomorphisms,
  with no nonzero morphism from the first to the second and with torsion sequences, form a torsion
  pair.
* `CategoryTheory.Abelian.TorsionPair.isLeftAdjoint_ι` and
  `CategoryTheory.Abelian.TorsionPair.isRightAdjoint_ι`: the inclusion of `T` has a right adjoint
  and the inclusion of `F` has a left adjoint.
* `CategoryTheory.Abelian.TorsionPair.shortExact_counit_unit`: the torsion sequence of `X` consists
  of the counit of the first adjunction and the unit of the second.

## References

* D. Huybrechts, *Introduction to stability conditions*, in *Moduli Spaces*, LMS Lecture Note
  Series 411 (2014), Definition 1.10.
* D. Juteau, *Correspondance de Springer modulaire et matrices de décomposition*, thesis,
  Université Paris 7 (2007), Definition 1.3.1.
-/

public section

namespace CategoryTheory

open Limits ZeroObject

namespace Abelian

variable {C : Type*} [Category* C] [Abelian C] {T F : ObjectProperty C}

/-- A torsion pair `(T, F)` in an abelian category is a torsion theory in which every object `X`
has a torsion sequence: a short exact sequence `0 ⟶ A ⟶ X ⟶ B ⟶ 0` with `A` in `T` and `B` in `F`.
To construct one from the vanishing of the morphisms from `T` to `F` and the torsion sequences, use
`CategoryTheory.Abelian.TorsionPair.of_le_rightOrthogonal`. -/
@[mk_iff]
structure TorsionPair (T F : ObjectProperty C) : Prop extends TorsionTheory T F where
  /-- Every object has a torsion sequence. -/
  exists_shortExact (X : C) : ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0),
    (ShortComplex.mk i p w).ShortExact ∧ T A ∧ F B

namespace TorsionPair

/-- Let `T` and `F` be classes of objects closed under isomorphisms. If every morphism from an
object of `T` to an object of `F` vanishes, and every object has a torsion sequence, then `(T, F)`
is a torsion pair. In particular `T` and `F` are the orthogonals of each other. -/
theorem of_le_rightOrthogonal [T.IsClosedUnderIsomorphisms] [F.IsClosedUnderIsomorphisms]
    (hTF : F ≤ T.rightOrthogonal)
    (h : ∀ X : C, ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ T A ∧ F B) : TorsionPair T F where
  leftOrthogonal_eq := by
    refine le_antisymm (fun X hX ↦ ?_) ((T.le_leftOrthogonal_iff_le_rightOrthogonal F).2 hTF)
    -- The morphism from `X` to its torsion-free quotient vanishes, so that quotient is zero.
    obtain ⟨A, B, i, p, w, hS, hA, hB⟩ := h X
    have := hS.epi_g
    have : IsIso i := hS.isIso_f_iff.2 (IsZero.of_epi_eq_zero p (hX p hB))
    exact T.prop_of_iso (asIso i) hA
  rightOrthogonal_eq := by
    refine le_antisymm (fun X hX ↦ ?_) hTF
    -- The morphism to `X` from its torsion subobject vanishes, so that subobject is zero.
    obtain ⟨A, B, i, p, w, hS, hA, hB⟩ := h X
    have := hS.mono_f
    have : IsIso p := hS.isIso_g_iff.2 (IsZero.of_mono_eq_zero i (hX i hA))
    exact F.prop_of_iso (asIso p).symm hB
  exists_shortExact := h

/-- The pair of all objects and the zero objects is a torsion pair. -/
theorem top_isZero : TorsionPair (⊤ : ObjectProperty C) IsZero :=
  of_le_rightOrthogonal (fun _ hX _ _ _ ↦ hX.eq_of_tgt _ _) fun X ↦
    ⟨X, 0, 𝟙 X, 0, comp_zero, (ShortComplex.Splitting.ofIsIsoOfIsZero _
      (inferInstanceAs (IsIso (𝟙 X))) (isZero_zero C)).shortExact, trivial, isZero_zero C⟩

/-- The pair of the zero objects and all objects is a torsion pair. -/
theorem isZero_top : TorsionPair IsZero (⊤ : ObjectProperty C) :=
  of_le_rightOrthogonal (fun _ _ _ _ hY ↦ hY.eq_of_src _ _) fun X ↦
    ⟨0, X, 0, 𝟙 X, zero_comp, (ShortComplex.Splitting.ofIsZeroOfIsIso _
      (isZero_zero C) (inferInstanceAs (IsIso (𝟙 X)))).shortExact, isZero_zero C, trivial⟩

/-- A torsion pair on `C` induces a torsion pair on `Cᵒᵖ`, with the two classes exchanged. -/
theorem op (h : TorsionPair T F) : TorsionPair F.op T.op where
  toTorsionTheory := h.toTorsionTheory.op
  exists_shortExact X := by
    obtain ⟨A, B, i, p, w, hS, hA, hB⟩ := h.exists_shortExact X.unop
    exact ⟨.op B, .op A, p.op, i.op, by rw [← op_comp, w, op_zero],
      by simpa [ShortComplex.op] using hS.op, (F.op_iff _).2 hB, (T.op_iff _).2 hA⟩

/-- A torsion pair on `Cᵒᵖ` induces a torsion pair on `C`, with the two classes exchanged. -/
theorem unop {T F : ObjectProperty Cᵒᵖ} (h : TorsionPair T F) : TorsionPair F.unop T.unop where
  toTorsionTheory := h.toTorsionTheory.unop
  exists_shortExact X := by
    obtain ⟨A, B, i, p, w, hS, hA, hB⟩ := h.exists_shortExact (.op X)
    exact ⟨B.unop, A.unop, p.unop, i.unop, by rw [← unop_comp, w, unop_zero],
      by simpa [ShortComplex.unop] using hS.unop, (F.unop_iff _).2 hB, (T.unop_iff _).2 hA⟩

/-- The inclusion of the torsion class of a torsion pair has a right adjoint. It sends `X` to the
first object of its torsion sequence
(`CategoryTheory.Abelian.TorsionPair.shortExact_counit_unit`). -/
theorem isLeftAdjoint_ι (h : TorsionPair T F) : T.ι.IsLeftAdjoint := by
  rw [Functor.isLeftAdjoint_iff_rightAdjointObjIsDefined_eq_top, eq_top_iff]
  intro X _
  obtain ⟨A, B, i, p, w, hS, hA, hB⟩ := h.exists_shortExact X
  have := hS.mono_f
  exact T.rightAdjointObjIsDefined_ι_iff.2
    ⟨A, i, hA, hS.exact.isColocal_f (h.rightOrthogonal_eq.ge _ hB)⟩

/-- The inclusion of the torsion-free class of a torsion pair has a left adjoint. It sends `X` to
the third object of its torsion sequence
(`CategoryTheory.Abelian.TorsionPair.shortExact_counit_unit`). -/
theorem isRightAdjoint_ι (h : TorsionPair T F) : F.ι.IsRightAdjoint := by
  rw [Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top, eq_top_iff]
  intro X _
  obtain ⟨A, B, i, p, w, hS, hA, hB⟩ := h.exists_shortExact X
  have := hS.epi_g
  exact F.leftAdjointObjIsDefined_ι_iff.2
    ⟨B, p, hB, hS.exact.isLocal_g (h.leftOrthogonal_eq.ge _ hA)⟩

/-- **The torsion sequence by adjoints.** For a right adjoint `R` of the inclusion of the torsion
class and a left adjoint `L` of the inclusion of the torsion-free class, the counit and the unit
form a short exact sequence `0 ⟶ R X ⟶ X ⟶ L X ⟶ 0`. -/
theorem shortExact_counit_unit (h : TorsionPair T F) {R : C ⥤ T.FullSubcategory}
    {L : C ⥤ F.FullSubcategory} (adj : T.ι ⊣ R) (adj' : L ⊣ F.ι) (X : C) :
    (ShortComplex.mk (adj.counit.app X) (adj'.unit.app X)
      (h.rightOrthogonal_eq.ge _ (L.obj X).property _ (R.obj X).property)).ShortExact := by
  obtain ⟨A, B, i, p, w, hS, hA, hB⟩ := h.exists_shortExact X
  have := hS.mono_f
  have := hS.epi_g
  have hi : T.isColocal i := hS.exact.isColocal_f (h.rightOrthogonal_eq.ge _ hB)
  have hp : F.isLocal p := hS.exact.isLocal_g (h.leftOrthogonal_eq.ge _ hA)
  have hc : T.isColocal (adj.counit.app X) := fun Y hY ↦
    (T.fullyFaithfulι.homEquiv.symm.trans (adj.homEquiv ⟨Y, hY⟩ X).symm).bijective
  have hu : F.isLocal (adj'.unit.app X) := fun Y hY ↦
    ObjectProperty.bijective_unit_app_comp adj' X hY
  -- The counit factors through `i`, and the unit through `p`, by isomorphisms.
  obtain ⟨l, hl : l ≫ i = adj.counit.app X⟩ := (hi _ (R.obj X).property).2 (adj.counit.app X)
  obtain ⟨r, hr : p ≫ r = adj'.unit.app X⟩ := (hp _ (L.obj X).property).2 (adj'.unit.app X)
  have : IsIso l := (T.isColocal_iff_isIso l (R.obj X).property hA).1
    (T.isColocal.of_postcomp l i hi (by rwa [hl]))
  have : IsIso r := (F.isLocal_iff_isIso r hB (L.obj X).property).1
    (F.isLocal.of_precomp p r hp (by rwa [hr]))
  let e : ShortComplex.mk i p w ≅ ShortComplex.mk (adj.counit.app X) (adj'.unit.app X)
      (h.rightOrthogonal_eq.ge _ (L.obj X).property _ (R.obj X).property) :=
    ShortComplex.isoMk (asIso l).symm (Iso.refl X) (asIso r) (by simp [← hl]) (by simp [← hr])
  exact ShortComplex.shortExact_of_iso e hS

end TorsionPair

end Abelian

end CategoryTheory
