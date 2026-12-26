/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Nonvanishing
import TauCeti.AlgebraicGeometry.LineBundle.SectionRigidity
public import TauCeti.AlgebraicGeometry.Scheme.AffinePointSection
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.Sections.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.MvPolynomial.Localization.Basic
import TauCeti.RingTheory.TensorProduct.LocalizationPolynomial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.PicardGroup
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Line bundles over principal opens of affine space

Let the base be an integral locally factorial scheme over a field `K`. The pullbacks
of a line bundle along the sections at two rational points are isomorphic for the
principal open of the affine line defined by a split polynomial. Over an algebraically
closed field the comparison holds on any principal open of affine space. The sections
at the two rational points are given by `baseChangeSection`.

## References

* [The Stacks Project, Tag 0BEH](https://stacks.math.columbia.edu/tag/0BEH)
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Polynomial

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
  {X : Scheme.{u}}

local notation "Specₐ[" k "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap k B))

local notation "sectionAt[" f "," p "]" =>
  baseChangeSection _ _ (Spec.map_algHom_comp_map_algebraMap_self p) (Over.mk f)

section Field

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- For a nonzero polynomial, a line bundle over the corresponding principal open of the affine
line over an integral, locally factorial scheme has a generator over the preimage of a
neighborhood of each point of the base. -/
theorem exists_nonvanishing_section_preimage_away [IsIntegral X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {g : K[X]} {B : Type u} [CommRing B] [Algebra K B] [Algebra K[X] B]
    [IsScalarTower K K[X] B] [IsLocalization.Away g B] (hg : g ≠ 0)
    (L : InvertibleSheaf (Limits.pullback f Specₐ[K,B])) (x : X) :
    let π := pullback.fst f Specₐ[K,B]
    ∃ U : X.Opens, x ∈ U ∧ ∃ e : Γ(L.obj, π ⁻¹ᵁ U),
      L.obj.nonvanishingLocus e = π ⁻¹ᵁ U := by
  let Y := Limits.pullback f Specₐ[K,B]
  let π : Y ⟶ X := pullback.fst f Specₐ[K,B]
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : Y.Over (Spec (.of B)) := ⟨pullback.snd f Specₐ[K,B]⟩
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by trivial)
  let z : U := ⟨x, hxU⟩
  let W := π ⁻¹ᵁ U
  let A := Γ(X, U)
  let : Algebra K A := X.algebraOfOver K U
  let : Algebra A Γ(Y, W) := (π.app U).hom.toAlgebra
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  have : IsScalarTower K A (X.presheaf.stalk x) := X.isScalarTower_base_section_stalk K z
  let M := (hU.primeIdealOf z).asIdeal.primeCompl
  have : IsLocalization M (X.presheaf.stalk x) := hU.isLocalization_stalk z
  have : UniqueFactorizationMonoid (X.presheaf.stalk x) := hX x
  let e := affineSectionsTensorEquiv (R := K) (R' := B) (Y := Y)
    (IsPullback.of_hasPullback f Specₐ[K,B]) hU
  let S := Algebra.algebraMapSubmonoid Γ(Y, W) M
  obtain ⟨hD, hUFD⟩ := Algebra.TensorProduct.isDomain_and_uniqueFactorizationMonoid_localization
    (Aₘ := X.presheaf.stalk x) M (Polynomial.map_ne_zero hg) e
  have : IsDomain (Localization S) := hD
  have : UniqueFactorizationMonoid (Localization S) := hUFD
  have : IsAffineHom π :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f Specₐ[K,B]).flip inferInstance
  have hW := hU.preimage π
  let := L.invertible_sections_of_isAffineOpen hW
  let : Module.Free (Localization S) (LocalizedModule S Γ(L.obj, W)) := inferInstance
  obtain ⟨_, ⟨a, ha, rfl⟩, v, hv⟩ := exists_basicOpen_generator L hW S
  refine ⟨X.basicOpen a, (hU.mem_basicOpen_iff_notMem_primeIdealOf z a).mpr ha, ?_⟩
  -- Identify the open in the dependent type of the section before rewriting its preimage.
  change ∃ v : Γ(L.obj, π ⁻¹ᵁ X.basicOpen a), L.obj.nonvanishingLocus v = π ⁻¹ᵁ X.basicOpen a
  rw [Scheme.preimage_basicOpen]
  exact ⟨v, hv⟩

private theorem nonempty_iso_pullback_of_parameterHom
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) (p q : B →ₐ[K] K) (L : InvertibleSheaf (Limits.pullback f Specₐ[K,A]))
    (h : Nonempty
      ((Scheme.Modules.pullback sectionAt[f,p]).obj
          ((Scheme.Modules.pullback (Over.mk f ◁ specOverMap φ).left).obj L.obj) ≅
        (Scheme.Modules.pullback sectionAt[f,q]).obj
          ((Scheme.Modules.pullback (Over.mk f ◁ specOverMap φ).left).obj L.obj))) :
    Nonempty ((Scheme.Modules.pullback sectionAt[f,p.comp φ]).obj L.obj ≅
      (Scheme.Modules.pullback sectionAt[f,q.comp φ]).obj L.obj) := by
  have hcomp (r : B →ₐ[K] K) :
      sectionAt[f,r] ≫ (Over.mk f ◁ specOverMap φ).left = sectionAt[f,r.comp φ] := by
    refine baseChangeSection_comp_whiskerLeft_left (Spec.map_algHom_comp_map_algebraMap_self r)
      (Spec.map_algHom_comp_map_algebraMap_self (r.comp φ)) (specOverMap φ) ?_ (Over.mk f)
    rw [specOverMap_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_toRingHom,
      AlgHom.toRingHom_eq_coe]
  rw [← hcomp p, ← hcomp q]
  obtain ⟨i⟩ := h
  exact ⟨((Scheme.Modules.pullbackComp _ _).app L.obj).symm ≪≫ i ≪≫
    (Scheme.Modules.pullbackComp _ _).app L.obj⟩

/-- On an integral, locally factorial scheme, the restrictions of a line bundle along two
rational points of a localized affine line are isomorphic when the localizer splits. -/
theorem nonempty_iso_pullback_baseChangeSection_of_splits [IsIntegral X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {g : K[X]} {B : Type u} [CommRing B] [Algebra K B] [Algebra K[X] B]
    [IsScalarTower K K[X] B] [IsLocalization.Away g B]
    (hsplit : g.Splits) (p q : B →ₐ[K] K) (L : InvertibleSheaf (Limits.pullback f Specₐ[K,B])) :
    Nonempty ((Scheme.Modules.pullback sectionAt[f,p]).obj L.obj ≅
      (Scheme.Modules.pullback sectionAt[f,q]).obj L.obj) := by
  have hg : g ≠ 0 := by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := B) g).map p
    rintro rfl
    simp at h
  let : X.Over (Spec (.of K)) := ⟨f⟩
  have hs (r : B →ₐ[K] K) :=
    baseChangeSection_fst _ _ (Spec.map_algHom_comp_map_algebraMap_self r) (Over.mk f)
  exact Scheme.Modules.nonempty_iso_pullback_of_appLE_eq_mul (R := K)
    (pullback.fst f Specₐ[K,B]) (hs p) (hs q) L.obj
    (exists_nonvanishing_section_preimage_away f hX hg L)
    (f.exists_units_appLE_baseChangeSection_eq_mul hsplit p q)

/-- Over an algebraically closed field, the restrictions of a line bundle along two rational
points of a principal open of affine space are isomorphic when the base scheme is integral
and locally factorial. -/
theorem nonempty_iso_pullback_baseChangeSection_mvPolynomial [IsAlgClosed K] [IsIntegral X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {σ B : Type u} [CommRing B] [Algebra K B] [Algebra (MvPolynomial σ K) B]
    [IsScalarTower K (MvPolynomial σ K) B] (r : MvPolynomial σ K)
    [IsLocalization.Away r B] (p q : B →ₐ[K] K)
    (L : InvertibleSheaf (Limits.pullback f Specₐ[K,B])) :
    Nonempty ((Scheme.Modules.pullback sectionAt[f,p]).obj L.obj ≅
      (Scheme.Modules.pullback sectionAt[f,q]).obj L.obj) := by
  obtain ⟨g, φ, p', q', hp, hq, -, -⟩ :=
    MvPolynomial.exists_algHom_localizationAway_polynomial r p q
  rw [← hp, ← hq]
  exact nonempty_iso_pullback_of_parameterHom f φ p' q' L
    (nonempty_iso_pullback_baseChangeSection_of_splits f hX (IsAlgClosed.splits g) p' q'
      ((InvertibleSheaf.pullback (Over.mk f ◁ specOverMap φ).left).obj L))

end Field

end TauCeti.AlgebraicGeometry.InvertibleSheaf
