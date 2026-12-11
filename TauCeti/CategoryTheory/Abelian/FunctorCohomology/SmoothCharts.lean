/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.CategoryTheory.Subfunctor.MayerVietoris

/-!
# Smooth algebras and restricted functors in Zariski-local closed classes

Let `A` be a commutative ring and `g : C ⥤ CommAlgCat.{u} A` a functor, with underlying ring
functor `ι := g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}`. Write `h_S` for the functor of
`A`-algebra points of an `A`-algebra `S` (i.e., `uliftCoyoneda.obj (op (CommAlgCat.of A S))`).
Suppose `P` is a closed class of functors `C ⥤ AddCommGrpCat.{max u w}`
(`CategoryTheory.ObjectProperty.IsClosedClass`) that is Zariski-local on free abelian functors and
contains `ℤ[g ⋙ h_S]` for every standard étale algebra `S` over a polynomial ring
`MvPolynomial (Fin d) A`.

Using the local structure of smooth algebras
(`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`) and Mayer–Vietoris for closed classes
(`ObjectProperty.IsClosedClass.prop_free_iSup`), we prove:

* `ObjectProperty.IsClosedClass.prop_free_uliftCoyoneda_of_smooth`: `P` contains
  `ℤ[g ⋙ h_B]` for every smooth `A`-algebra `B`.
* `ObjectProperty.IsClosedClass.prop_free_comp_restrictScalars_of_isZariskiLocallyTop`:
  for a `k`-algebra `A` and a functor `X : CommAlgCat.{u} k ⥤ Type (max u w)` admitting a
  Zariski-locally everything subfunctor `V` such that `ℤ[V]` lies in every closed class on
  `CommAlgCat.{u} k ⥤ AddCommGrpCat.{max u w}` containing the free abelian point functors of all
  smooth `k`-algebras, `P` contains `ℤ[(g ⋙ CommAlgCat.restrictScalars (algebraMap k A)) ⋙ X]`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/SmoothBaseChange.lean` (`New.Variety.ComparedTheory.mem_testSpec_of_smooth`,
`New.Variety.ComparedTheory.mem_of_isClosedClass_of_isCharting`).
-/

public section

open CategoryTheory Limits TensorProduct

universe w u' v' u

namespace CategoryTheory.ObjectProperty.IsClosedClass

/-- If a closed class `P` on `C ⥤ AddCommGrpCat` is Zariski-local on free abelian functors and
contains `ℤ[g ⋙ h_S]` for every standard étale algebra `S` over `MvPolynomial (Fin d) A` (where
`h_S` is the functor of `A`-algebra points of `S`), then `P` contains `ℤ[g ⋙ h_B]` for every
smooth `A`-algebra `B`. -/
theorem prop_free_uliftCoyoneda_of_smooth {C : Type u'} [Category.{v'} C]
    {A : Type u} [CommRing A] (g : C ⥤ CommAlgCat.{u} A)
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{max u w})} [P.IsClosedClass]
    (hlocal : ∀ ⦃Y : C ⥤ Type (max u w)⦄ (U : Subfunctor Y),
      U.IsZariskiLocallyTop (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) →
      P (U.toFunctor ⋙ AddCommGrpCat.free) → P (Y ⋙ AddCommGrpCat.free))
    (hstd : ∀ (d : ℕ) (S : Type u) [CommRing S] [Algebra A S]
      [Algebra (MvPolynomial (Fin d) A) S] [IsScalarTower A (MvPolynomial (Fin d) A) S]
      [Algebra.IsStandardEtale (MvPolynomial (Fin d) A) S],
      P ((g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A S))) ⋙ AddCommGrpCat.free))
    (B : Type u) [CommRing B] [Algebra A B] [Algebra.Smooth A B] :
    P ((g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A B))) ⋙ AddCommGrpCat.free) := by
  classical
  choose a ha d algebra_x tower_x h_etale using fun x : PrimeSpectrum B ↦
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := x.asIdeal)
  obtain ⟨s, hs⟩ : ∃ s : Finset (PrimeSpectrum B),
      ⋃ x ∈ s, (PrimeSpectrum.basicOpen (a x) : Set (PrimeSpectrum B)) = Set.univ :=
    CompactSpace.elim_nhds_subcover _ fun x ↦
      PrimeSpectrum.isOpen_basicOpen.mem_nhds (ha x)
  have hs' : (⋃ x : s, (PrimeSpectrum.basicOpen (a x.val) : Set (PrimeSpectrum B))) = Set.univ := by
    simpa [Set.iUnion_subtype] using hs
  have hpiece (x : PrimeSpectrum B) (f : B) :
      P ((TauCeti.CommAlgCat.basicOpen.{w} g (a x * f)).toFunctor ⋙ AddCommGrpCat.free) := by
    let : Algebra (MvPolynomial (Fin (d x)) A) (Localization.Away (a x)) := algebra_x x
    have : IsScalarTower A (MvPolynomial (Fin (d x)) A) (Localization.Away (a x)) := tower_x x
    have : Algebra.IsStandardEtale (MvPolynomial (Fin (d x)) A) (Localization.Away (a x)) :=
      h_etale x
    let L := Localization.Away (algebraMap B (Localization.Away (a x)) f)
    have : Algebra.IsStandardEtale (MvPolynomial (Fin (d x)) A) L :=
      Algebra.IsStandardEtale.of_isLocalizationAway (algebraMap B (Localization.Away (a x)) f)
    have : IsLocalization.Away (a x * f) L :=
      mul_comm f (a x) ▸ IsLocalization.Away.mul (Localization.Away (a x)) L (a x) f
    have e := Functor.isoWhiskerRight (TauCeti.CommAlgCat.basicOpenIsoAway.{w} g (a x * f) L)
      AddCommGrpCat.free
    exact P.prop_of_iso e (hstd (d x) L)
  refine hlocal (⨆ x : s, TauCeti.CommAlgCat.basicOpen.{w} g (a x.val))
    (TauCeti.CommAlgCat.isZariskiLocallyTop_iSup_basicOpen g (fun x : s ↦ a x.val) hs') ?_
  refine prop_free_iSup (S := Set.range fun p : PrimeSpectrum B × B ↦
      TauCeti.CommAlgCat.basicOpen.{w} g (a p.fst * p.snd)) ?_ ?_ (fun x ↦ ⟨(x.val, 1), by simp⟩)
  · rintro _ ⟨⟨x, f⟩, rfl⟩ _ ⟨⟨y, f'⟩, rfl⟩
    exact ⟨(x, f * a y * f'), by
      simp only [← TauCeti.CommAlgCat.basicOpen_mul, mul_assoc, mul_left_comm]⟩
  · exact Set.forall_mem_range.mpr fun p ↦ hpiece p.fst p.snd

/-- Under the hypotheses of `prop_free_uliftCoyoneda_of_smooth`, if `A` is a `k`-algebra and
`X : CommAlgCat.{u} k ⥤ Type (max u w)` has a Zariski-locally everything subfunctor `V` such that
`ℤ[V]` lies in every closed class on `CommAlgCat.{u} k ⥤ AddCommGrpCat.{max u w}` containing the
free abelian point functors of all smooth `k`-algebras, then `P` contains
`ℤ[(g ⋙ CommAlgCat.restrictScalars (algebraMap k A)) ⋙ X]`. -/
theorem prop_free_comp_restrictScalars_of_isZariskiLocallyTop {C : Type u'} [Category.{v'} C]
    {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (g : C ⥤ CommAlgCat.{u} A)
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{max u w})} [P.IsClosedClass]
    (hlocal : ∀ ⦃Y : C ⥤ Type (max u w)⦄ (U : Subfunctor Y),
      U.IsZariskiLocallyTop (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) →
      P (U.toFunctor ⋙ AddCommGrpCat.free) → P (Y ⋙ AddCommGrpCat.free))
    (hstd : ∀ (d : ℕ) (S : Type u) [CommRing S] [Algebra A S]
      [Algebra (MvPolynomial (Fin d) A) S] [IsScalarTower A (MvPolynomial (Fin d) A) S]
      [Algebra.IsStandardEtale (MvPolynomial (Fin d) A) S],
      P ((g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A S))) ⋙ AddCommGrpCat.free))
    {X : CommAlgCat.{u} k ⥤ Type (max u w)} (V : Subfunctor X)
    (hV_local : V.IsZariskiLocallyTop (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}))
    (hV_charts : ∀ (Q : ObjectProperty (CommAlgCat.{u} k ⥤ AddCommGrpCat.{max u w}))
      [Q.IsClosedClass],
      (∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.Smooth k B],
        Q (uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of k B)) ⋙ AddCommGrpCat.free)) →
      Q (V.toFunctor ⋙ AddCommGrpCat.free)) :
    P (((g ⋙ CommAlgCat.restrictScalars.{u} (algebraMap k A)) ⋙ X) ⋙ AddCommGrpCat.free) := by
  let R := g ⋙ CommAlgCat.restrictScalars.{u} (algebraMap k A)
  let W := (Functor.whiskeringLeft C (CommAlgCat.{u} k) AddCommGrpCat.{max u w}).obj R
  have hQ_smooth (B : Type u) [CommRing B] [Algebra k B] [Algebra.Smooth k B] :
      (P.inverseImage W)
        (uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of k B)) ⋙ AddCommGrpCat.free) := by
    have eAdj : uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A (A ⊗[k] B))) ≅
        CommAlgCat.restrictScalars.{u} (algebraMap k A) ⋙
          uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of k B)) :=
      Functor.isoWhiskerRight
        ((CommAlgCat.extendRestrictScalarsAdj.{u, u, u} k A).compCoyonedaIso.app
          (Opposite.op (CommAlgCat.of k B)))
        uliftFunctor.{w}
    have e := Functor.isoWhiskerRight (Functor.isoWhiskerLeft g eAdj) AddCommGrpCat.free
    exact P.prop_of_iso e (prop_free_uliftCoyoneda_of_smooth g hlocal hstd (A ⊗[k] B))
  have hlocR : (V.whiskerLeft R).IsZariskiLocallyTop
      (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) := by
    have h := hV_local.whiskerLeft R
    rwa [Functor.assoc, CommAlgCat.restrictScalars_comp_forget₂] at h
  refine hlocal (V.whiskerLeft R) hlocR ?_
  exact P.prop_of_iso (Functor.isoWhiskerRight (V.whiskerLeftToFunctorIso R) AddCommGrpCat.free)
    (hV_charts (P.inverseImage W) hQ_smooth)

end CategoryTheory.ObjectProperty.IsClosedClass
