/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.Category.CommAlgCat.Away.Points
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ZariskiDescent
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.CategoryTheory.Subfunctor.MayerVietoris

/-!
# Smooth algebras and charted functors in Zariski-local closed classes

Let `A` be a commutative ring and `g : C ⥤ CommAlgCat.{u} A` a functor, with underlying ring
functor `ι := g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}`. Suppose `P` is a closed class of
functors `C ⥤ AddCommGrpCat.{max u w}` (`CategoryTheory.ObjectProperty.IsClosedClass`) that is
Zariski-local on free abelian functors and contains `ℤ[Spec S]` for every standard étale algebra
`S` over a polynomial ring `MvPolynomial (Fin d) A`.

Using the local structure of smooth algebras
(`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`) and Mayer–Vietoris for closed classes
(`ObjectProperty.IsClosedClass.prop_free_iSup`), we prove:

* `TauCeti.CommAlgCat.isZariskiLocallyTop_iSup_basicOpen`: a finite cover of `Spec B` by basic
  opens `PrimeSpectrum.basicOpen (a i)` yields a Zariski-locally everything supremum of
  `TauCeti.CommAlgCat.basicOpen g (a i)`.
* `TauCeti.CommAlgCat.coyonedaRestrictScalarsIsoBaseChange`: natural isomorphism identifying
  `k`-algebra points of `B` along `g ⋙ restrictScalars` with `A`-algebra points of `A ⊗[k] B`.
* `CategoryTheory.ObjectProperty.IsClosedClass.prop_free_coyoneda_of_smooth`: `P` contains
  `ℤ[g ⋙ h_B]` for every smooth `A`-algebra `B`.
* `CategoryTheory.ObjectProperty.IsClosedClass.prop_free_of_charting`: for a `k`-algebra `A` and
  a functor `X : CommAlgCat.{u} k ⥤ Type (max u w)` admitting a Zariski-locally everything
  subfunctor `V` whose free abelian functor lies in every closed class containing all smooth
  affine charts, `P` contains `ℤ[(g ⋙ CommAlgCat.restrictScalars (algebraMap k A)) ⋙ X]`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/SmoothBaseChange.lean` (`New.Variety.ComparedTheory.mem_testSpec_of_smooth`,
`New.Variety.ComparedTheory.mem_of_isClosedClass_of_isCharting`).
-/

public section

open CategoryTheory Limits ZeroObject TensorProduct

universe w u' v' u

namespace TauCeti.CommAlgCat

/-- A finite cover of `Spec B` by basic opens `PrimeSpectrum.basicOpen (a i)` gives a
Zariski-locally everything supremum of basic open subfunctors `basicOpen g (a i)`. -/
theorem isZariskiLocallyTop_iSup_basicOpen {C : Type u'} [Category.{v'} C]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (g : C ⥤ CommAlgCat.{u} A) {ι' : Type*} (s : Finset ι') (a : ι' → B)
    (hs : ⋃ i ∈ s, (PrimeSpectrum.basicOpen (a i) : Set (PrimeSpectrum B)) = Set.univ) :
    (⨆ i : s, basicOpen.{w} g (a i.val)).IsZariskiLocallyTop
      (g ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) := by
  refine (Subfunctor.isZariskiLocallyTop_iff _ _).mpr fun c φ m hm ↦ ?_
  have hmem : PrimeSpectrum.comap φ.down.hom.toRingHom ⟨m, hm.isPrime⟩ ∈
      ⋃ i ∈ s, (PrimeSpectrum.basicOpen (a i) : Set (PrimeSpectrum B)) := by
    rw [hs]; exact Set.mem_univ _
  obtain ⟨i, hi, hai⟩ := Set.mem_iUnion₂.mp hmem
  refine ⟨φ.down.hom (a i), hai, fun d f hf ↦ ?_⟩
  rw [Subfunctor.iSup_obj]
  refine Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
  rw [mem_basicOpen_iff]
  exact hf

/-- Natural isomorphism between `k`-algebra points of `B` restricted along `k → A` and `A`-algebra
points of the base change `A ⊗[k] B`. -/
noncomputable def coyonedaRestrictScalarsIsoBaseChange {C : Type u'} [Category.{v'} C]
    {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (g : C ⥤ CommAlgCat.{u} A) :
    (g ⋙ CommAlgCat.restrictScalars.{u} (algebraMap k A) ⋙
        uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of k B))) ≅
      (g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A (A ⊗[k] B)))) :=
  NatIso.ofComponents (fun c ↦
    letI : Algebra k (g.obj c) := Algebra.compHom (g.obj c) (algebraMap k A)
    have : IsScalarTower k A (g.obj c) := IsScalarTower.of_algebraMap_eq' rfl
    Equiv.toIso
      { toFun φ := ⟨CommAlgCat.ofHom (Algebra.TensorProduct.lift
          (Algebra.ofId A (g.obj c)) φ.down.hom (fun _ _ ↦ Commute.all _ _))⟩
        invFun ψ := ⟨CommAlgCat.ofHom ((ψ.down.hom.restrictScalars k).comp
          Algebra.TensorProduct.includeRight)⟩
        left_inv φ := ULift.down_injective <| CommAlgCat.hom_ext <| AlgHom.ext fun b ↦ by simp
        right_inv ψ := ULift.down_injective <| CommAlgCat.hom_ext <|
          Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by
            dsimp
            rw [← Algebra.TensorProduct.one_def, map_one, mul_one]
            exact (ψ.down.hom.commutes a).symm)
            (AlgHom.ext fun b ↦ by simp) })
    fun {c d} f ↦ by
      let : Algebra k (g.obj c) := Algebra.compHom (g.obj c) (algebraMap k A)
      have : IsScalarTower k A (g.obj c) := IsScalarTower.of_algebraMap_eq' rfl
      let : Algebra k (g.obj d) := Algebra.compHom (g.obj d) (algebraMap k A)
      have : IsScalarTower k A (g.obj d) := IsScalarTower.of_algebraMap_eq' rfl
      ext φ
      refine ULift.down_injective <| CommAlgCat.hom_ext <|
        Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by simp) (AlgHom.ext fun b ↦ by simp)

end TauCeti.CommAlgCat

namespace CategoryTheory.ObjectProperty.IsClosedClass

/-- If a closed class `P` on `C ⥤ AddCommGrpCat` is Zariski-local on free abelian functors and
contains `ℤ[g ⋙ h_S]` for every standard étale algebra `S` over `MvPolynomial (Fin d) A`, then
`P` contains `ℤ[g ⋙ h_B]` for every smooth `A`-algebra `B`. -/
theorem prop_free_coyoneda_of_smooth {C : Type u'} [Category.{v'} C]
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
  have : P.ContainsZero := ⟨0, isZero_zero _, IsClosedClass.prop_of_isZero (isZero_zero _)⟩
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  choose a ha d algebra_x tower_x h_etale using fun x : PrimeSpectrum B ↦
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := x.asIdeal)
  obtain ⟨s, hs⟩ : ∃ s : Finset (PrimeSpectrum B),
      ⋃ x ∈ s, (PrimeSpectrum.basicOpen (a x) : Set (PrimeSpectrum B)) = Set.univ :=
    CompactSpace.elim_nhds_subcover _ fun x ↦
      PrimeSpectrum.isOpen_basicOpen.mem_nhds (ha x)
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
    (TauCeti.CommAlgCat.isZariskiLocallyTop_iSup_basicOpen g s a hs) ?_
  refine prop_free_iSup (S := Set.range fun p : PrimeSpectrum B × B ↦
      TauCeti.CommAlgCat.basicOpen.{w} g (a p.fst * p.snd)) ?_ ?_ (fun x ↦ ⟨(x.val, 1), by simp⟩)
  · rintro _ ⟨⟨x, f⟩, rfl⟩ _ ⟨⟨y, f'⟩, rfl⟩
    exact ⟨(x, f * a y * f'), by
      simp only [← TauCeti.CommAlgCat.basicOpen_mul, mul_assoc, mul_left_comm]⟩
  · exact Set.forall_mem_range.mpr fun p ↦ hpiece p.fst p.snd

/-- **Descent to charted functors.** Under the hypotheses of `prop_free_coyoneda_of_smooth`, if
`A` is a `k`-algebra and `X : CommAlgCat k ⥤ Type (max u w)` has a Zariski-locally everything
subfunctor `V` whose free abelian functor belongs to every closed class containing all smooth
affine charts over `k`, then `P` contains
`ℤ[(g ⋙ CommAlgCat.restrictScalars (algebraMap k A)) ⋙ X]`. -/
theorem prop_free_of_charting {C : Type u'} [Category.{v'} C]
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
  have : P.ContainsZero := ⟨0, isZero_zero _, IsClosedClass.prop_of_isZero (isZero_zero _)⟩
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  let R := g ⋙ CommAlgCat.restrictScalars.{u} (algebraMap k A)
  let W := (Functor.whiskeringLeft C (CommAlgCat.{u} k) AddCommGrpCat.{max u w}).obj R
  let Q : ObjectProperty (CommAlgCat.{u} k ⥤ AddCommGrpCat.{max u w}) := fun N ↦ P (W.obj N)
  have : Q.IsClosedClass :=
    { prop_of_isZero := fun {N} hN ↦ IsClosedClass.prop_of_isZero (P := P) (W.map_isZero hN)
      prop_X₂_iff_prop_X₃ := fun {S} hS h₁ ↦
        IsClosedClass.prop_X₂_iff_prop_X₃ (P := P) (hS.map_of_exact W) h₁ }
  have hQ_smooth (B : Type u) [CommRing B] [Algebra k B] [Algebra.Smooth k B] :
      Q (uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of k B)) ⋙ AddCommGrpCat.free) := by
    have e := Functor.isoWhiskerRight
      (TauCeti.CommAlgCat.coyonedaRestrictScalarsIsoBaseChange.{w} g (k := k) (B := B))
      AddCommGrpCat.free
    exact P.prop_of_iso e.symm (prop_free_coyoneda_of_smooth g hlocal hstd (A ⊗[k] B))
  have eV : (R ⋙ V.toFunctor) ≅ (V.whiskerLeft R).toFunctor :=
    NatIso.ofComponents (fun c ↦ Equiv.toIso
      { toFun x := ⟨x.val, (V.mem_whiskerLeft_obj_iff R x.val).mpr x.property⟩
        invFun x := ⟨x.val, (V.mem_whiskerLeft_obj_iff R x.val).mp x.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }) fun _ ↦ rfl
  refine hlocal (V.whiskerLeft R) (hV_local.whiskerLeft R) ?_
  exact P.prop_of_iso (Functor.isoWhiskerRight eV AddCommGrpCat.free) (hV_charts Q hQ_smooth)

end CategoryTheory.ObjectProperty.IsClosedClass
