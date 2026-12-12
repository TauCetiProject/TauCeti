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
public import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.RingTheory.MvPolynomial.Localization.Basic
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
at the two rational points are given by `baseChangeSection`.

## References

* [The Stacks Project, Tag 0BEH](https://stacks.math.columbia.edu/tag/0BEH)
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open scoped TensorProduct Polynomial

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
  let : Algebra K A := X.algebraOfOver K U
  let : Algebra A Γ(Y, W) := (π.app U).hom.toAlgebra
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  let : Algebra K (X.presheaf.stalk x) :=
    ((algebraMap A (X.presheaf.stalk x)).comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let M := (hU.primeIdealOf z).asIdeal.primeCompl
  have : IsLocalization M (X.presheaf.stalk x) := hU.isLocalization_stalk z
  have : UniqueFactorizationMonoid (X.presheaf.stalk x) := hX x
  let e := affineSectionsTensorEquiv (R := K) (R' := B) (Y := Y)
    (IsPullback.of_hasPullback f Specₐ[K,B]) hU
  let S := Algebra.algebraMapSubmonoid Γ(Y, W) M
  obtain ⟨hD, hUFD⟩ := Algebra.TensorProduct.isDomain_and_uniqueFactorizationMonoid_localization
    (Aₘ := X.presheaf.stalk x) M hg e
  have : IsDomain (Localization S) := hD
  have : UniqueFactorizationMonoid (Localization S) := hUFD
  have : IsGCDMonoid (Localization S) :=
    ⟨UniqueFactorizationMonoid.toGCDMonoid (Localization S)⟩
  have : IsAffineHom π := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback f Specₐ[K,B]).flip inferInstance
  obtain ⟨_, ⟨a, ha, rfl⟩, v, hv⟩ := exists_basicOpen_generator L (hU.preimage π) S
  refine ⟨X.basicOpen a, (hU.mem_basicOpen_iff_notMem_primeIdealOf z a).mpr ha, ?_⟩
  -- Identify the open in the dependent type of the section before rewriting its preimage.
  change ∃ v : Γ(L.obj, π ⁻¹ᵁ X.basicOpen a), L.obj.nonvanishingLocus v = π ⁻¹ᵁ X.basicOpen a
  rw [Scheme.preimage_basicOpen]
  exact ⟨v, hv⟩

private theorem baseChangeSection_unit_ratio [IsIntegral X] {g : K[X]}
    (hsplit : g.Splits) (p q : Localization.Away g →ₐ[K] K)
    (U : X.Opens) (hU : IsAffineOpen U) :
    let B := Localization.Away g
    let Y := Limits.pullback f Specₐ[K,B]
    let π := pullback.fst f Specₐ[K,B]
    let s (r : B →ₐ[K] K) : X ⟶ Y := sectionAt[f,r]
    let hs (r : B →ₐ[K] K) : s r ≫ π = 𝟙 X := f.baseChangeSection_affinePoint_fst r
    letI : X.Over (Spec (.of K)) := ⟨f⟩
    ∀ v : Γ(Y, π ⁻¹ᵁ U)ˣ, ∃ c : Kˣ,
      (s p).appLE _ U (preimage_preimage_of_comp_eq_id π (hs p) U).ge
          (v : Γ(Y, π ⁻¹ᵁ U)) =
        ((X.baseRingToStructurePresheaf K).app (op U) (c : K)) *
          (s q).appLE _ U (preimage_preimage_of_comp_eq_id π (hs q) U).ge
            (v : Γ(Y, π ⁻¹ᵁ U)) := by
  intro B Y π s hs v
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : Y.Over (Spec (.of B)) := ⟨pullback.snd f Specₐ[K,B]⟩
  by_cases h : Nonempty U
  swap
  · have hbot : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim
    have : Subsingleton Γ(X, U) := CommRingCat.subsingleton_of_isTerminal
      (X.sheaf.isTerminalOfEqEmpty hbot)
    exact ⟨1, Subsingleton.elim _ _⟩
  let := h
  let : Algebra K Γ(X, U) := X.algebraOfOver K U
  let : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  have hPullback : IsPullback π (Y ↘ Spec (.of B)) (X ↘ Spec (.of K)) Specₐ[K,B] :=
    IsPullback.of_hasPullback f Specₐ[K,B]
  let e := affineSectionsTensorEquiv hPullback hU
  obtain ⟨a, b, hab⟩ :=
    hsplit.exists_units_eq_tmul (Units.map e.symm.toRingHom.toMonoidHom v)
  have hv : (v : Γ(Y, π ⁻¹ᵁ U)) = e ((a : Γ(X, U)) ⊗ₜ[K] (b : B)) :=
    e.symm_apply_eq.mp hab
  let bp := Units.map p.toMonoidHom b
  let bq := Units.map q.toMonoidHom b
  let c := bp * bq⁻¹
  have hc : (c : K) * q b = p b := congrArg Units.val (inv_mul_cancel_right bp bq)
  refine ⟨c, ?_⟩
  have evaluate (r : B →ₐ[K] K) :
      (s r).appLE _ U (preimage_preimage_of_comp_eq_id π (hs r) U).ge (v : Γ(Y, π ⁻¹ᵁ U)) =
        (a : Γ(X, U)) * (X.baseRingToStructurePresheaf K).app (op U) (r b) := by
    rw [hv, affineSectionsTensorEquiv_tmul, map_mul,
      f.appLE_baseChangeSection_baseRingToStructurePresheaf_app]
    exact congrArg (fun a' ↦ a' * (X.baseRingToStructurePresheaf K).app (op U) (r b))
      (ConcreteCategory.congr_hom (app_comp_appLE_of_comp_eq_id π (hs r) U) a)
  rw [evaluate p, evaluate q, ← hc, map_mul, mul_left_comm]

private theorem nonempty_iso_pullback_of_mapAffineParameter
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) (p q : B →ₐ[K] K) (L : InvertibleSheaf (Limits.pullback f Specₐ[K,A]))
    (h : Nonempty
      ((Scheme.Modules.pullback sectionAt[f,p]).obj
          ((Scheme.Modules.pullback (f.mapAffineParameter φ)).obj L.obj) ≅
        (Scheme.Modules.pullback sectionAt[f,q]).obj
          ((Scheme.Modules.pullback (f.mapAffineParameter φ)).obj L.obj))) :
    Nonempty ((Scheme.Modules.pullback sectionAt[f,p.comp φ]).obj L.obj ≅
      (Scheme.Modules.pullback sectionAt[f,q.comp φ]).obj L.obj) := by
  rw [← f.baseChangeSection_comp_mapAffineParameter φ p,
    ← f.baseChangeSection_comp_mapAffineParameter φ q]
  obtain ⟨i⟩ := h
  exact ⟨((Scheme.Modules.pullbackComp _ _).app L.obj).symm ≪≫ i ≪≫
    (Scheme.Modules.pullbackComp _ _).app L.obj⟩

/-- On an integral, locally factorial scheme, the restrictions of a line bundle along two
rational points of a localized affine line are isomorphic when the localizer splits. -/
theorem nonempty_iso_pullback_baseChangeSection_of_splits [IsIntegral X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {g : K[X]} (hsplit : g.Splits) (p q : Localization.Away g →ₐ[K] K)
    (L : InvertibleSheaf (Limits.pullback f Specₐ[K,Localization.Away g])) :
    Nonempty ((Scheme.Modules.pullback sectionAt[f,p]).obj L.obj ≅
      (Scheme.Modules.pullback sectionAt[f,q]).obj L.obj) := by
  have hg : g ≠ 0 := by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map p
    rintro rfl
    simp at h
  let : X.Over (Spec (.of K)) := ⟨f⟩
  have hs (r : Localization.Away g →ₐ[K] K) := f.baseChangeSection_affinePoint_fst r
  exact Scheme.Modules.nonempty_iso_pullback_of_unitRatios (R := K)
    (pullback.fst f Specₐ[K,Localization.Away g]) (hs p) (hs q) L.obj
    (exists_preimage_generator f hX hg L) (baseChangeSection_unit_ratio f hsplit p q)

/-- Over an algebraically closed field, the restrictions of a line bundle along two rational
points of a principal open of affine space are isomorphic when the base scheme is integral
and locally factorial. -/
theorem nonempty_iso_pullback_baseChangeSection_mvPolynomial [IsAlgClosed K] [IsIntegral X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {σ : Type u} (r : MvPolynomial σ K)
    (p q : Localization.Away r →ₐ[K] K)
    (L : InvertibleSheaf (Limits.pullback f Specₐ[K,Localization.Away r])) :
    Nonempty ((Scheme.Modules.pullback sectionAt[f,p]).obj L.obj ≅
      (Scheme.Modules.pullback sectionAt[f,q]).obj L.obj) := by
  obtain ⟨g, φ, p', q', hp, hq, -, -⟩ :=
    MvPolynomial.exists_algHom_localizationAway_polynomial r p q
  rw [← hp, ← hq]
  exact nonempty_iso_pullback_of_mapAffineParameter f φ p' q' L
    (nonempty_iso_pullback_baseChangeSection_of_splits f hX (IsAlgClosed.splits g) p' q'
      ((InvertibleSheaf.pullback (f.mapAffineParameter φ)).obj L))

end Field

end TauCeti.AlgebraicGeometry.InvertibleSheaf
