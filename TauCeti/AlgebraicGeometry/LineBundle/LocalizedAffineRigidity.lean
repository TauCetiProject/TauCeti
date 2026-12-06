/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import TauCeti.AlgebraicGeometry.LineBundle.SectionRigidity
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.RingTheory.MvPolynomial.Localization.Basic
import TauCeti.RingTheory.PicardGroup.Localization
import TauCeti.RingTheory.TensorProduct.LocalizationPolynomial
import TauCeti.RingTheory.TensorProduct.PolynomialUnits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Line bundles over principal opens of affine space

Let the base be an integral locally factorial scheme over a field `K`. The pullbacks
of a line bundle along the sections at two rational points are isomorphic for the
principal open of the affine line defined by a split polynomial. Over an algebraically
closed field the comparison holds on any principal open of affine space. The sections
at the two rational points are given by `Scheme.Hom.affinePointSection`.

## References

* [The Stacks Project, Tag 0BEH](https://stacks.math.columbia.edu/tag/0BEH)
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open Scheme.Hom (le_preimage_preimage_of_comp_eq_id)
open scoped TensorProduct Polynomial

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
  {X : Scheme.{u}}

local notation "Specₐ[" k "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap k B))

private theorem nonvanishing_eq_of_smul_surjective {Y : Scheme.{u}} (L : InvertibleSheaf Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (e : Γ(L.obj, U))
    (he : Function.Surjective fun r : Γ(Y, U) ↦ r • e) :
    L.obj.nonvanishingLocus e = U := by
  refine le_antisymm (L.obj.nonvanishingLocus_le e) fun x hx ↦ ?_
  let z : U := ⟨x, hx⟩
  let S := (hU.primeIdealOf z).asIdeal.primeCompl
  let := TopCat.Presheaf.algebra_section_stalk Y.presheaf z
  let := Scheme.Modules.moduleSectionStalk L.obj z
  have := Scheme.Modules.isScalarTower_sectionStalk L.obj z
  have := hU.isLocalization_stalk z
  have := L.obj.isLocalizedModule_germₗ z hU
  have hs := IsLocalizedModule.map_surjective S
    (Algebra.linearMap Γ(Y, U) (Y.presheaf.stalk x)) (L.obj.germₗ z)
    (LinearMap.toSpanSingleton Γ(Y, U) Γ(L.obj, U) e) he
  rw [IsLocalizedModule.map_toSpanSingleton] at hs
  refine (L.obj.mem_nonvanishingLocus_iff_of_mem hx).mpr
    ((Submodule.span_singleton_eq_top_iff _ _).mpr ?_)
  intro v
  obtain ⟨r, hr⟩ := hs v
  exact ⟨r, by
    -- Restriction of scalars does not change the underlying function of the span map.
    change (LinearMap.toSpanSingleton (Y.presheaf.stalk x) _ (L.obj.germₗ z e)) r = v at hr
    simpa only [LinearMap.toSpanSingleton_apply, Scheme.Modules.germₗ_apply] using hr⟩

private theorem exists_basicOpen_generator {Y : Scheme.{u}} (L : InvertibleSheaf Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (S : Submonoid Γ(Y, U))
    [IsDomain (Localization S)] [UniqueFactorizationMonoid (Localization S)] :
    ∃ r ∈ S, ∃ e : Γ(L.obj, Y.basicOpen r), L.obj.nonvanishingLocus e = Y.basicOpen r := by
  let L' : InvertibleSheaf (Spec Γ(Y, U)) := ⟨L.obj.restrict hU.fromSpec, inferInstance⟩
  have : Module.Invertible Γ(Y, U) Γ(L.obj.restrict hU.fromSpec, ⊤) :=
    InvertibleSheaf.invertible_moduleSpecΓ L'
  have : Module.Invertible Γ(Y, U) Γ(L.obj, U) :=
    Module.Invertible.congr (L.obj.fromSpecSectionsEquiv hU).symm
  obtain ⟨r, hr, e, he⟩ := Module.Invertible.exists_bijective_localized_smuls (N := Γ(L.obj, U)) S
  let A := Γ(Y, Y.basicOpen r)
  let j := L.obj.basicOpenRestrict r
  have := hU.isLocalization_basicOpen r
  have := L.obj.isLocalizedModule_basicOpenRestrict hU r
  have hs := (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (Algebra.linearMap Γ(Y, U) A) j).mpr he
  rw [IsLocalizedModule.map_toSpanSingleton] at hs
  exact ⟨r, hr, j e, nonvanishing_eq_of_smul_surjective L (hU.basicOpen r) (j e) hs.surjective⟩

section Field

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

private theorem exists_preimage_generator [IsIntegral X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {g : K[X]} (hg : g ≠ 0)
    (L : InvertibleSheaf (Limits.pullback f Specₐ[K,Localization.Away g])) (x : X) :
    let π := pullback.fst f Specₐ[K,Localization.Away g]
    ∃ U : X.Opens, x ∈ U ∧ ∃ e : Γ(L.obj, π ⁻¹ᵁ U),
      L.obj.nonvanishingLocus e = π ⁻¹ᵁ U := by
  let B := Localization.Away g
  let Y := Limits.pullback f Specₐ[K,B]
  let π : Y ⟶ X := pullback.fst f Specₐ[K,B]
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : Y.Over (Spec (.of B)) := ⟨pullback.snd f Specₐ[K,B]⟩
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by trivial)
  let z : U := ⟨x, hxU⟩
  let W := π ⁻¹ᵁ U
  let A := Γ(X, U)
  let : Algebra K A := ((X.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let : Algebra A Γ(Y, W) := (π.app U).hom.toAlgebra
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  let : Algebra K (X.presheaf.stalk x) :=
    ((algebraMap A (X.presheaf.stalk x)).comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let M := (hU.primeIdealOf z).asIdeal.primeCompl
  have : IsLocalization M (X.presheaf.stalk x) := hU.isLocalization_stalk z
  have : UniqueFactorizationMonoid (X.presheaf.stalk x) := hX x
  obtain ⟨e, -⟩ := exists_affineSectionsTensor (R := K) (R' := B) (Y := Y)
    (IsPullback.of_hasPullback f Specₐ[K,B]) hU
  let S := Algebra.algebraMapSubmonoid Γ(Y, W) M
  obtain ⟨hD, hUFD⟩ := Algebra.TensorProduct.isDomain_and_uniqueFactorizationMonoid_localization
    (Aₘ := X.presheaf.stalk x) M hg e
  have : IsDomain (Localization S) := hD
  have : UniqueFactorizationMonoid (Localization S) := hUFD
  have : IsAffineHom π := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback f Specₐ[K,B]).flip inferInstance
  obtain ⟨_, ⟨a, ha, rfl⟩, v, hv⟩ := exists_basicOpen_generator L (hU.preimage π) S
  refine ⟨X.basicOpen a, (hU.mem_basicOpen_iff_notMem_primeIdealOf z a).mpr ha, ?_⟩
  -- Identify the open in the dependent type of the section before rewriting its preimage.
  change ∃ v : Γ(L.obj, π ⁻¹ᵁ X.basicOpen a), L.obj.nonvanishingLocus v = π ⁻¹ᵁ X.basicOpen a
  rw [Scheme.preimage_basicOpen]
  exact ⟨v, hv⟩

private theorem affinePointSection_unit_ratio [IsIntegral X] {g : K[X]}
    (hsplit : g.Splits) (p q : Localization.Away g →ₐ[K] K)
    (U : X.Opens) (hU : IsAffineOpen U) :
    let B := Localization.Away g
    let Y := Limits.pullback f Specₐ[K,B]
    let π := pullback.fst f Specₐ[K,B]
    letI : X.Over (Spec (.of K)) := ⟨f⟩
    ∀ v : Γ(Y, π ⁻¹ᵁ U)ˣ, ∃ c : Kˣ,
      (f.affinePointSection p).appLE _ U
          (le_preimage_preimage_of_comp_eq_id (f.affinePointSection_fst p) le_rfl)
          (v : Γ(Y, π ⁻¹ᵁ U)) =
        ((X.baseRingToStructurePresheaf K).app (op U) (c : K)) *
          (f.affinePointSection q).appLE _ U
            (le_preimage_preimage_of_comp_eq_id (f.affinePointSection_fst q) le_rfl)
            (v : Γ(Y, π ⁻¹ᵁ U)) := by
  intro B Y π v
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : Y.Over (Spec (.of B)) := ⟨pullback.snd f Specₐ[K,B]⟩
  by_cases h : Nonempty U
  swap
  · have hbot : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim
    have : Subsingleton Γ(X, U) := CommRingCat.subsingleton_of_isTerminal
      (X.sheaf.isTerminalOfEqEmpty hbot)
    exact ⟨1, Subsingleton.elim _ _⟩
  let := h
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  obtain ⟨e, he⟩ := exists_affineSectionsTensor (R := K) (R' := B) (Y := Y)
    (IsPullback.of_hasPullback f Specₐ[K,B]) hU
  obtain ⟨a, b, hab⟩ :=
    hsplit.exists_units_eq_tmul (Units.map e.symm.toRingHom.toMonoidHom v)
  have hv : (v : Γ(Y, π ⁻¹ᵁ U)) = e ((a : Γ(X, U)) ⊗ₜ[K] (b : B)) :=
    e.symm_apply_eq.mp hab
  let bp := Units.map p.toMonoidHom b
  let bq := Units.map q.toMonoidHom b
  let c := bp * bq⁻¹
  have hc : (c : K) * q b = p b := congrArg Units.val (inv_mul_cancel_right bp bq)
  refine ⟨c, ?_⟩
  rw [hv, he, map_mul, map_mul, Scheme.Hom.appLE_preimage_of_section (f.affinePointSection_fst p),
    Scheme.Hom.appLE_preimage_of_section (f.affinePointSection_fst q),
    Scheme.Hom.affinePointSection_baseRing, Scheme.Hom.affinePointSection_baseRing]
  rw [mul_left_comm, ← map_mul, hc]

private theorem nonempty_iso_pullback_of_mapAffineParameter
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) (p q : B →ₐ[K] K) (L : InvertibleSheaf (Limits.pullback f Specₐ[K,A]))
    (h : Nonempty
      ((Scheme.Modules.pullback (f.affinePointSection p)).obj
          ((Scheme.Modules.pullback (f.mapAffineParameter φ)).obj L.obj) ≅
        (Scheme.Modules.pullback (f.affinePointSection q)).obj
          ((Scheme.Modules.pullback (f.mapAffineParameter φ)).obj L.obj))) :
    Nonempty ((Scheme.Modules.pullback (f.affinePointSection (p.comp φ))).obj L.obj ≅
      (Scheme.Modules.pullback (f.affinePointSection (q.comp φ))).obj L.obj) := by
  rw [← f.affinePointSection_comp_mapAffineParameter φ p,
    ← f.affinePointSection_comp_mapAffineParameter φ q]
  obtain ⟨i⟩ := h
  exact ⟨((Scheme.Modules.pullbackComp _ _).app L.obj).symm ≪≫ i ≪≫
    (Scheme.Modules.pullbackComp _ _).app L.obj⟩

/-- On an integral, locally factorial scheme, the restrictions of a line bundle along two
rational points of a localized affine line are isomorphic when the localizer splits. -/
theorem nonempty_iso_pullback_affinePointSection_of_splits [IsIntegral X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {g : K[X]} (hsplit : g.Splits) (p q : Localization.Away g →ₐ[K] K)
    (L : InvertibleSheaf (Limits.pullback f Specₐ[K,Localization.Away g])) :
    Nonempty ((Scheme.Modules.pullback (f.affinePointSection p)).obj L.obj ≅
      (Scheme.Modules.pullback (f.affinePointSection q)).obj L.obj) := by
  have hg : g ≠ 0 := by
    intro hz
    have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map p
    have hz' : p (algebraMap K[X] (Localization.Away g) g) = 0 :=
      (congrArg (fun a : K[X] ↦ p (algebraMap K[X] (Localization.Away g) a)) hz).trans
        (by simp only [map_zero])
    exact not_isUnit_zero (hz' ▸ h)
  let : X.Over (Spec (.of K)) := ⟨f⟩
  exact Scheme.Modules.nonempty_iso_pullback_of_unitRatios (R := K)
    (pullback.fst f Specₐ[K,Localization.Away g]) (f.affinePointSection_fst p)
    (f.affinePointSection_fst q) L.obj (exists_preimage_generator f hX hg L)
    (affinePointSection_unit_ratio f hsplit p q)

/-- Over an algebraically closed field, the restrictions of a line bundle along two rational
points of a principal open of affine space are isomorphic when the base scheme is integral
and locally factorial. -/
theorem nonempty_iso_pullback_affinePointSection_mvPolynomial [IsAlgClosed K] [IsIntegral X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {σ : Type u} (r : MvPolynomial σ K)
    (p q : Localization.Away r →ₐ[K] K)
    (L : InvertibleSheaf (Limits.pullback f Specₐ[K,Localization.Away r])) :
    Nonempty ((Scheme.Modules.pullback (f.affinePointSection p)).obj L.obj ≅
      (Scheme.Modules.pullback (f.affinePointSection q)).obj L.obj) := by
  obtain ⟨g, φ, p', q', hp, hq, -, -⟩ :=
    MvPolynomial.exists_algHom_localizationAway_polynomial r p q
  rw [← hp, ← hq]
  exact nonempty_iso_pullback_of_mapAffineParameter f φ p' q' L
    (nonempty_iso_pullback_affinePointSection_of_splits f hX (IsAlgClosed.splits g) p' q'
      ((InvertibleSheaf.pullback (f.mapAffineParameter φ)).obj L))

end Field

end TauCeti.AlgebraicGeometry.InvertibleSheaf
