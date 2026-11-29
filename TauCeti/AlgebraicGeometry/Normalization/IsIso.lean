/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Recognizing the relative normalization

Let `f : X ⟶ Y` be quasi-compact and quasi-separated, and factor it as `f = f₁ ≫ f₂` with
`f₂ : T ⟶ Y` integral. The universal property of the relative normalization gives a morphism
`f.normalizationDesc f₁ f₂ H : f.normalization ⟶ T` over `Y`. This file characterizes when it is
an isomorphism, that is, when `T` is the normalization of `Y` in `X`: exactly when, for every affine
open `U ⊆ Y`, the restriction `Γ(T, f₂ ⁻¹ U) → Γ(X, f ⁻¹ U)` along `f₁` is injective with image the
integral closure of `Γ(Y, U)` in `Γ(X, f ⁻¹ U)`.

The main application is to normal schemes. Let `T` be an integral scheme whose local rings are
integrally closed, and `g : T ⟶ Y` an integral morphism. Then `T` is the normalization of `Y` in
the function field of `T`, along the generic point `Spec k(T) ⟶ T ⟶ Y`. On a nonempty affine open
`V` of `T`, the ring `Γ(T, V)` is an integrally closed domain with fraction field `k(T)`
(`AlgebraicGeometry.IsAffineOpen.isIntegrallyClosed_iff_forall_stalk`), and it is integral over
`Γ(Y, U)` when `V = g ⁻¹ U`, so it is the integral closure of `Γ(Y, U)` in `k(T)`.

Another application is to a quasi-compact scheme-theoretically dominant open immersion `f : X ⟶ Y`:
over any normal open `V ⊆ Y`, the relative normalization `f.fromNormalization` is an isomorphism,
so `V ≤ f.fromNormalization.isoLocus`, and if `Y` is normal then `f.fromNormalization` is an
isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_normalizationDesc_iff`: `f.normalizationDesc f₁ f₂ H` is an
  isomorphism if and only if, over every affine open of `Y`, the sections of `T` map injectively
  onto the integral closure.
* `AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_normalizationDesc_iff`: the same criterion
  over a single affine open of `Y`.
* `AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_iff`: the normalization of `Y` in `X` is
  `Y` itself if and only if, over every affine open of `Y`, the sections of `Y` map injectively
  onto the integral closure.
* `AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_fromNormalization_iff`: the same criterion
  over a single affine open of `Y`.
* `AlgebraicGeometry.Scheme.Hom.le_isoLocus_fromNormalization_of_isNormalScheme`,
  `AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_fromNormalization_of_isNormalScheme`, and
  `AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_of_isNormalScheme`: a quasi-compact
  scheme-theoretically dominant open immersion into a scheme has normalization an isomorphism over
  every normal open of the target, and globally when the target is normal.
* `TauCeti.AlgebraicGeometry.isIso_normalizationDesc_fromSpecStalk_genericPoint`: an integral
  scheme with integrally closed local rings, integral over `Y`, is the normalization of `Y` in its
  function field.
* `TauCeti.AlgebraicGeometry.isIso_morphismRestrict_fromNormalization_of_isIntegrallyClosed`:
  the normalization of an integral scheme in its function field is an isomorphism over every
  affine open with integrally closed ring of sections.

## References

* The Stacks Project, Tag 035H (relative normalization).
-/

public section

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X Y T : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (f₁ : X ⟶ T) (f₂ : T ⟶ Y) [IsIntegralHom f₂]

/-- The preimage under `f.normalizationDesc f₁ f₂ H` of the preimage of `U` under `f₂` is the
preimage of `U` in the relative normalization. -/
@[simp]
theorem normalizationDesc_preimage_preimage (H : f = f₁ ≫ f₂) (U : Y.Opens) :
    f.normalizationDesc f₁ f₂ H ⁻¹ᵁ f₂ ⁻¹ᵁ U = f.fromNormalization ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, normalizationDesc_comp]

/-- Over an affine open `U ⊆ Y`, the sections of `f.normalizationDesc f₁ f₂ H`, read in the integral
closure of `Γ(Y, U)` in `Γ(X, f ⁻¹ U)` through `normalizationObjIso`, are the restriction maps of
`f₁`. -/
theorem normalizationDesc_app_normalizationObjIso (H : f = f₁ ≫ f₂) {U : Y.Opens}
    (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    (f.normalizationDesc f₁ f₂ H).app (f₂ ⁻¹ᵁ U) ≫
        f.normalization.presheaf.map
          (eqToHom (f.normalizationDesc_preimage_preimage f₁ f₂ H U).symm).op ≫
        (f.normalizationObjIso hU).hom ≫ CommRingCat.ofHom (Subalgebra.val _).toRingHom =
      f₁.appLE (f₂ ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [H]) := by
  have h := Scheme.Hom.comp_appLE f.toNormalization (f.normalizationDesc f₁ f₂ H) (f₂ ⁻¹ᵁ U)
    (f ⁻¹ᵁ U) (by simp [H])
  simp only [toNormalization_normalizationDesc] at h
  rw [h, normalizationObjIso_hom_val, map_appLE]

/-- Over an affine open `U ⊆ Y`, the map of sections of `f.normalizationDesc f₁ f₂ H` is an
isomorphism if and only if the restriction `Γ(T, f₂ ⁻¹ U) → Γ(X, f ⁻¹ U)` along `f₁` is injective
and its image contains every element integral over `Γ(Y, U)`. -/
theorem isIso_normalizationDesc_app_iff (H : f = f₁ ≫ f₂) {U : Y.Opens} (hU : IsAffineOpen U) :
    IsIso ((f.normalizationDesc f₁ f₂ H).app (f₂ ⁻¹ᵁ U)) ↔
      Function.Injective (f₁.appLE (f₂ ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [H])) ∧
      ∀ s, (f.app U).hom.IsIntegralElem s →
        s ∈ (f₁.appLE (f₂ ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [H])).hom.range := by
  let := (f.app U).hom.toAlgebra
  let e := f.normalization.presheaf.map
      (eqToHom (f.normalizationDesc_preimage_preimage f₁ f₂ H U).symm).op ≫
    (f.normalizationObjIso hU).hom
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e
  have hval := f.normalizationDesc_app_normalizationObjIso f₁ f₂ H hU
  rw [ConcreteCategory.isIso_iff_bijective, ← he.of_comp_iff' ]
  set ψ := e.hom.comp ((f.normalizationDesc f₁ f₂ H).app (f₂ ⁻¹ᵁ U)).hom
  have hψ (b) : (ψ b : Γ(X, f ⁻¹ᵁ U)) =
      f₁.appLE (f₂ ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [H]) b := by
    -- `ψ b` is the composite of the maps in `hval` applied to `b`.
    rw [← hval]
    rfl
  refine ⟨fun h ↦ ⟨fun a b hab ↦ h.1 (Subtype.ext ((hψ a).trans (hab.trans (hψ b).symm))),
      fun s hs ↦ ?_⟩, fun h ↦ ⟨fun a b hab ↦ h.1 ((hψ a).symm.trans
        ((congrArg Subtype.val hab).trans (hψ b))), fun t ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := h.2 ⟨s, hs⟩
    exact ⟨b, (hψ b).symm.trans (congrArg Subtype.val hb)⟩
  · obtain ⟨b, hb⟩ := h.2 t.val t.property
    exact ⟨b, Subtype.ext ((hψ b).trans hb)⟩

/-- Over an affine open `U ⊆ Y`, the morphism `f.normalizationDesc f₁ f₂ H` is an isomorphism over
`f₂ ⁻¹ U` if and only if the restriction `Γ(T, f₂ ⁻¹ U) → Γ(X, f ⁻¹ U)` along `f₁` is injective and
its image contains every element integral over `Γ(Y, U)`. -/
theorem isIso_morphismRestrict_normalizationDesc_iff (H : f = f₁ ≫ f₂) {U : Y.Opens}
    (hU : IsAffineOpen U) :
    IsIso (f.normalizationDesc f₁ f₂ H ∣_ f₂ ⁻¹ᵁ U) ↔
      Function.Injective (f₁.appLE (f₂ ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [H])) ∧
      ∀ s, (f.app U).hom.IsIntegralElem s →
        s ∈ (f₁.appLE (f₂ ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [H])).hom.range := by
  rw [isIso_morphismRestrict_iff_isIso_app _ (hU.preimage f₂)]
  exact f.isIso_normalizationDesc_app_iff f₁ f₂ H hU

/-- **Recognizing the relative normalization.** For `f = f₁ ≫ f₂` with `f₂` integral, the morphism
`f.normalizationDesc f₁ f₂ H : f.normalization ⟶ T` is an isomorphism if and only if, for every
affine open `U ⊆ Y`, the restriction `Γ(T, f₂ ⁻¹ U) → Γ(X, f ⁻¹ U)` along `f₁` is injective and its
image contains every element integral over `Γ(Y, U)`. Its image is always contained in the integral
closure, since `f₂` is integral. -/
theorem isIso_normalizationDesc_iff (H : f = f₁ ≫ f₂) :
    IsIso (f.normalizationDesc f₁ f₂ H) ↔ ∀ U : Y.Opens, IsAffineOpen U →
      Function.Injective (f₁.appLE (f₂ ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [H])) ∧
      ∀ s, (f.app U).hom.IsIntegralElem s →
        s ∈ (f₁.appLE (f₂ ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [H])).hom.range := by
  have hcover : ⨆ U : Y.affineOpens, f₂ ⁻¹ᵁ U.val = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _ hcover]
  exact ⟨fun h U hU ↦ (f.isIso_morphismRestrict_normalizationDesc_iff f₁ f₂ H hU).1 (h ⟨U, hU⟩),
    fun h U ↦ (f.isIso_morphismRestrict_normalizationDesc_iff f₁ f₂ H U.property).2
      (h U U.property)⟩

/-- The relative normalization `f.normalization ⟶ Y` is an isomorphism over an affine open
`U ⊆ Y` if and only if the map `Γ(Y, U) → Γ(X, f ⁻¹ U)` is injective and its image contains every
element integral over `Γ(Y, U)`: that is, `Γ(Y, U)` is integrally closed in `Γ(X, f ⁻¹ U)`. -/
theorem isIso_morphismRestrict_fromNormalization_iff {U : Y.Opens} (hU : IsAffineOpen U) :
    IsIso (f.fromNormalization ∣_ U) ↔ Function.Injective (f.app U) ∧
      ∀ s, (f.app U).hom.IsIntegralElem s → s ∈ (f.app U).hom.range := by
  have H : f = f ≫ 𝟙 Y := (Category.comp_id f).symm
  have h : f.normalizationDesc f (𝟙 Y) H = f.fromNormalization := by
    simpa using f.normalizationDesc_comp f (𝟙 Y) H
  rw [← h]
  refine (f.isIso_morphismRestrict_normalizationDesc_iff f (𝟙 Y) H hU).trans ?_
  simp only [Scheme.Hom.app_eq_appLE]
  -- The preimage `𝟙 Y ⁻¹ᵁ U` is `U` by definition; it occurs inside the dependent `appLE`, where
  -- rewriting with `TopologicalSpace.Opens.map_id_obj` is not possible.
  rfl

/-- The relative normalization `f.normalization ⟶ Y` is an isomorphism if and only if, for every
affine open `U ⊆ Y`, the map `Γ(Y, U) → Γ(X, f ⁻¹ U)` is injective and its image contains every
element integral over `Γ(Y, U)`: that is, `Y` is already the normalization of itself in `X`. -/
theorem isIso_fromNormalization_iff :
    IsIso f.fromNormalization ↔ ∀ U : Y.Opens, IsAffineOpen U →
      Function.Injective (f.app U) ∧
      ∀ s, (f.app U).hom.IsIntegralElem s → s ∈ (f.app U).hom.range := by
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _ (iSup_affineOpens_eq_top Y)]
  exact ⟨fun h U hU ↦ (f.isIso_morphismRestrict_fromNormalization_iff hU).1 (h ⟨U, hU⟩),
    fun h U ↦ (f.isIso_morphismRestrict_fromNormalization_iff U.property).2 (h U U.property)⟩

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open CategoryTheory _root_.AlgebraicGeometry

universe u

variable {T Y : Scheme.{u}}

/-- **A normal scheme integral over `Y` is the normalization of `Y` in its function field.** If `T`
is an integral scheme whose local rings are integrally closed and `g : T ⟶ Y` is integral, then the
morphism from the relative normalization of `Y` in `Spec k(T)`, along `Spec k(T) ⟶ T ⟶ Y`, to `T`
is an isomorphism. -/
theorem isIso_normalizationDesc_fromSpecStalk_genericPoint [IsIntegral T]
    (hT : ∀ x : T, IsIntegrallyClosed (T.presheaf.stalk x)) (g : T ⟶ Y) [IsIntegralHom g] :
    IsIso ((T.fromSpecStalk (genericPoint T) ≫ g).normalizationDesc _ g rfl) := by
  rw [Scheme.Hom.isIso_normalizationDesc_iff]
  intro U hU
  by_cases hη : genericPoint T ∈ g ⁻¹ᵁ U
  · have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨_, hη⟩⟩
    have hV := hU.preimage g
    set f := T.fromSpecStalk (genericPoint T)
    let := (f.app (g ⁻¹ᵁ U)).hom.toAlgebra
    have := Scheme.isFractionRing_app_fromSpecStalk_genericPoint hV
    have := hV.isIntegrallyClosed_iff_forall_stalk.mpr fun x _ ↦ hT x
    have key : f.appLE (g ⁻¹ᵁ U) ((f ≫ g) ⁻¹ᵁ U) (by simp) = f.app (g ⁻¹ᵁ U) := by
      rw [Scheme.Hom.app_eq_appLE]
      simp only [Scheme.Hom.comp_preimage]
    refine ⟨?_, fun (s : Γ(Spec T.functionField, f ⁻¹ᵁ g ⁻¹ᵁ U)) hs ↦ ?_⟩
    · rw [key]
      exact IsFractionRing.injective Γ(T, g ⁻¹ᵁ U) Γ(Spec T.functionField, f ⁻¹ᵁ g ⁻¹ᵁ U)
    · rw [Scheme.Hom.comp_app] at hs
      have ht : _root_.IsIntegral Γ(T, g ⁻¹ᵁ U) s := by
        obtain ⟨p, hp, hpe⟩ := hs
        refine ⟨p.map (g.app U).hom, hp.map _, ?_⟩
        -- `algebraMap` after `g.app U` is the composite `g.app U ≫ f.app (g ⁻¹ᵁ U)` of `hs`.
        rw [Polynomial.eval₂_map]
        exact hpe
      obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
      -- The algebra structure is `f.app (g ⁻¹ᵁ U)`, so this is `key` at `b`.
      exact ⟨b, by rw [key]; exact hb⟩
  · have := Scheme.subsingleton_of_genericPoint_notMem hη
    have : Subsingleton Γ(Spec T.functionField, (T.fromSpecStalk (genericPoint T) ≫ g) ⁻¹ᵁ U) :=
      Scheme.subsingleton_preimage_of_genericPoint_notMem (T.fromSpecStalk (genericPoint T)) hη
    exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- The normalization of an integral scheme `Y` in its function field, along `Spec k(Y) ⟶ Y`, is an
isomorphism over every affine open `U` whose ring of sections is integrally closed: the integral
closure of `Γ(Y, U)` in its fraction field `k(Y)` is `Γ(Y, U)` itself. -/
theorem isIso_morphismRestrict_fromNormalization_of_isIntegrallyClosed [IsIntegral Y]
    {U : Y.Opens} (hU : IsAffineOpen U) [IsIntegrallyClosed Γ(Y, U)] :
    IsIso ((Y.fromSpecStalk (genericPoint Y)).fromNormalization ∣_ U) := by
  set f := Y.fromSpecStalk (genericPoint Y)
  rw [isIso_morphismRestrict_iff_isIso_app _ hU, Scheme.Hom.fromNormalization_app _ hU]
  let := (f.app U).hom.toAlgebra
  suffices h : Function.Bijective
      (algebraMap Γ(Y, U) (integralClosure Γ(Y, U) Γ(Spec Y.functionField, f ⁻¹ᵁ U))) by
    have : IsIso (CommRingCat.ofHom (algebraMap Γ(Y, U)
        (integralClosure Γ(Y, U) Γ(Spec Y.functionField, f ⁻¹ᵁ U)))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr h
    infer_instance
  have := Scheme.isFractionRing_app_fromSpecStalk_genericPoint hU
  refine ⟨fun a b hab ↦ IsFractionRing.injective Γ(Y, U) _ (congrArg Subtype.val hab),
    fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  exact ⟨a, Subtype.ext (IsScalarTower.algebraMap_apply _ _ _ a).symm⟩

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

section Normal

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

private theorem exists_finset_basicOpen_cover_preimage
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsOpenImmersion f]
    {U : Y.Opens} (hU : IsAffineOpen U) :
    ∃ t : Finset Γ(Y, U), (∀ a ∈ t, Y.basicOpen a ≤ f.opensRange) ∧
      f ⁻¹ᵁ U ≤ ⨆ a : t, f ⁻¹ᵁ Y.basicOpen a.val := by
  let W : Y.Opens := f.opensRange ⊓ U
  have hW : IsCompact (W : Set Y) := by
    have himg : (f '' (f ⁻¹ᵁ U : Set X)) = W := by
      change f.base '' (f.base ⁻¹' (U : Set Y)) = (f.opensRange : Set Y) ∩ U
      rw [Set.image_preimage_eq_inter_range, Set.inter_comm]
      rfl
    exact himg ▸ (f.isCompact_preimage hU.isCompact).image f.continuous
  have hcov : ∀ y : W, ∃ a : Γ(Y, U), Y.basicOpen a ≤ W ∧ y.val ∈ Y.basicOpen a :=
    fun y ↦ hU.exists_basicOpen_le (V := W) y y.property.2
  choose a haW hya using hcov
  obtain ⟨s, hs⟩ := hW.elim_finite_subcover (fun y : W ↦ (Y.basicOpen (a y) : Set Y))
    (fun y ↦ (Y.basicOpen (a y)).isOpen) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hya ⟨y, hy⟩⟩)
  classical
  refine ⟨s.image a, fun b hb ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    exact (haW y).trans inf_le_left
  · obtain ⟨y, hy, hfy⟩ := Set.mem_iUnion₂.mp (hs ⟨⟨x, rfl⟩, hx⟩)
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨a y, Finset.mem_image_of_mem a hy⟩, hfy⟩

private theorem eq_zero_of_res_basicOpen_eq_zero
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {t : Finset Γ(Y, U)}
    (ht : f ⁻¹ᵁ U ≤ ⨆ a : t, f ⁻¹ᵁ Y.basicOpen a.val) (x : Γ(X, f ⁻¹ᵁ U))
    (hx : ∀ a : t, X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a.val))).op x = 0) :
    x = 0 :=
  X.sheaf.eq_of_locally_eq' (fun a : t ↦ f ⁻¹ᵁ Y.basicOpen a.val) (f ⁻¹ᵁ U)
    (fun a ↦ homOfLE (f.preimage_mono (Y.basicOpen_le a.val))) ht x 0 fun a ↦
      (hx a).trans (map_zero _).symm

private theorem exists_basicOpen_ne_zero_atPrime
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    {U : Y.Opens} (hU : IsAffineOpen U) (p : Ideal Γ(Y, U)) [p.IsPrime]
    {t : Finset Γ(Y, U)} (ht : f ⁻¹ᵁ U ≤ ⨆ a : t, f ⁻¹ᵁ Y.basicOpen a.val) :
    ∃ a₀ ∈ t, algebraMap Γ(Y, U) (Localization.AtPrime p) a₀ ≠ 0 := by
  classical
  by_contra! hzero
  choose u hu using fun a : t ↦
    (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) a.val).mp
      (hzero a.val a.property)
  let u₀ : p.primeCompl := ∏ a : t, u a
  have hu₀ : (f.app U) (u₀ : Γ(Y, U)) = 0 := by
    refine eq_zero_of_res_basicOpen_eq_zero f ht _ fun a ↦ ?_
    have hua : (u₀ : Γ(Y, U)) * a.val = 0 := by
      obtain ⟨r, hr⟩ : (u a : Γ(Y, U)) ∣ (u₀ : Γ(Y, U)) := by
        simpa [u₀] using Finset.dvd_prod_of_mem (fun b : t ↦ (u b : Γ(Y, U))) (Finset.mem_univ a)
      rw [hr, mul_comm (u a : Γ(Y, U)) r, mul_assoc, hu a, mul_zero]
    have := hU.isLocalization_basicOpen a.val
    have hYu : Y.presheaf.map (homOfLE (Y.basicOpen_le a.val)).op (u₀ : Γ(Y, U)) = 0 := by
      refine (IsLocalization.Away.algebraMap_isUnit a.val).mul_left_eq_zero.mp ?_
      change algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a.val) (u₀ : Γ(Y, U)) *
        algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a.val) a.val = 0
      rw [← map_mul, hua, map_zero]
    exact congr($(f.naturality (homOfLE (Y.basicOpen_le a.val)).op)
      (u₀ : Γ(Y, U))).symm.trans (by
      change (f.app (Y.basicOpen a.val))
        (Y.presheaf.map (homOfLE (Y.basicOpen_le a.val)).op (u₀ : Γ(Y, U))) = 0
      rw [hYu, map_zero])
  have hzero_u : (u₀ : Γ(Y, U)) = 0 := f.app_injective U (hu₀.trans (map_zero _).symm)
  exact u₀.property (hzero_u ▸ p.zero_mem)

private theorem exists_local_denominator_basicOpen
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {U : Y.Opens} (hU : IsAffineOpen U) (p : Ideal Γ(Y, U)) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] [IsIntegrallyClosed (Localization.AtPrime p)]
    {s : Γ(X, f ⁻¹ᵁ U)} (hs : (f.app U).hom.IsIntegralElem s)
    {a₀ : Γ(Y, U)} (ha₀ : Y.basicOpen a₀ ≤ f.opensRange)
    (ha₀_ne : algebraMap Γ(Y, U) (Localization.AtPrime p) a₀ ≠ 0) :
    ∃ (g₁ : p.primeCompl) (b₁ : Γ(Y, U)),
      have := f.isIso_app _ ha₀
      algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀) g₁.val *
        inv (f.app (Y.basicOpen a₀))
          (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a₀))).op s) =
        algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀) b₁ := by
  have := f.isIso_app _ ha₀
  let s'₀ : Γ(Y, Y.basicOpen a₀) := inv (f.app (Y.basicOpen a₀))
    (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a₀))).op s)
  have hs'₀_app : (f.app (Y.basicOpen a₀)) s'₀ =
      X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a₀))).op s := by simp [s'₀]
  let Aₚ := Localization.AtPrime p
  let Kₚ := FractionRing Aₚ
  have ha₀_unit : IsUnit (algebraMap Γ(Y, U) Kₚ a₀) := IsUnit.mk0 _ <| by
    rw [IsScalarTower.algebraMap_apply Γ(Y, U) Aₚ Kₚ]
    exact fun h ↦ ha₀_ne (IsFractionRing.injective Aₚ Kₚ (by simpa using h))
  have := hU.isLocalization_basicOpen a₀
  let φ₀ : Γ(Y, Y.basicOpen a₀) →+* Kₚ := IsLocalization.Away.lift a₀ ha₀_unit
  have hs'₀_int : _root_.IsIntegral Aₚ (φ₀ s'₀) := by
    obtain ⟨q, hq, hqs⟩ := hs
    refine ⟨q.map (algebraMap Γ(Y, U) Aₚ), hq.map _, ?_⟩
    have hev : Polynomial.eval₂ (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀)) s'₀ q = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (f.app (Y.basicOpen a₀))).1
      rw [map_zero, Polynomial.hom_eval₂, hs'₀_app]
      have hcomp : (f.app (Y.basicOpen a₀)).hom.comp (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀)) =
          (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a₀))).op).hom.comp
            (f.app U).hom := by
        ext x
        change (f.app (Y.basicOpen a₀)) (Y.presheaf.map (homOfLE (Y.basicOpen_le a₀)).op x) =
          X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a₀))).op ((f.app U) x)
        simp
      rw [hcomp, ← Polynomial.hom_eval₂, hqs, map_zero]
    have hφ := congrArg φ₀ hev
    rw [map_zero, Polynomial.hom_eval₂, IsLocalization.Away.lift_comp] at hφ
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq Γ(Y, U) Aₚ Kₚ]
    exact hφ
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs'₀_int
  obtain ⟨⟨b₀, g₀⟩, hy₀⟩ := IsLocalization.mk'_surjective p.primeCompl y
  obtain ⟨n, c₀, hc₀⟩ := IsLocalization.Away.surj a₀ s'₀
  have heqK : algebraMap Γ(Y, U) Kₚ (g₀.val * c₀) = algebraMap Γ(Y, U) Kₚ (b₀ * a₀ ^ n) := by
    have hmk : φ₀ s'₀ * algebraMap Γ(Y, U) Kₚ g₀.val = algebraMap Γ(Y, U) Kₚ b₀ := by
      rw [← hy, ← hy₀, IsScalarTower.algebraMap_apply Γ(Y, U) Aₚ Kₚ g₀.val, ← map_mul,
        IsLocalization.mk'_spec, IsScalarTower.algebraMap_apply Γ(Y, U) Aₚ Kₚ b₀]
    calc
      algebraMap Γ(Y, U) Kₚ (g₀.val * c₀)
          = algebraMap Γ(Y, U) Kₚ g₀.val * φ₀ (algebraMap Γ(Y, U) _ c₀) := by
              rw [map_mul, IsLocalization.Away.lift_eq]
      _ = algebraMap Γ(Y, U) Kₚ g₀.val *
            (φ₀ s'₀ * φ₀ (algebraMap Γ(Y, U) _ a₀ ^ n)) := by rw [← hc₀, map_mul]
      _ = (φ₀ s'₀ * algebraMap Γ(Y, U) Kₚ g₀.val) *
            algebraMap Γ(Y, U) Kₚ (a₀ ^ n) := by
              rw [map_pow, IsLocalization.Away.lift_eq, ← map_pow]; ring
      _ = algebraMap Γ(Y, U) Kₚ (b₀ * a₀ ^ n) := by rw [hmk, map_mul]
  obtain ⟨w₀, hw₀⟩ := IsLocalization.exists_of_eq (M := p.primeCompl) (S := Aₚ)
    (IsFractionRing.injective Aₚ Kₚ heqK)
  have hw₀' : w₀.val * (g₀.val * c₀) = w₀.val * (b₀ * a₀ ^ n) := by simpa using hw₀
  refine ⟨w₀ * g₀, w₀.val * b₀, ?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit a₀ n).mul_left_injective
  calc
    algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀) (w₀ * g₀).val * s'₀ *
          algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀) a₀ ^ n
        = algebraMap Γ(Y, U) _ (w₀ * g₀).val *
            (s'₀ * algebraMap Γ(Y, U) _ a₀ ^ n) := by rw [mul_assoc]
    _ = algebraMap Γ(Y, U) _ (w₀ * g₀).val * algebraMap Γ(Y, U) _ c₀ := by rw [hc₀]
    _ = algebraMap Γ(Y, U) _ (w₀.val * (g₀.val * c₀)) := by
          simp [mul_assoc]
    _ = algebraMap Γ(Y, U) _ ((w₀.val * b₀) * a₀ ^ n) := by
          rw [hw₀']; simp [mul_assoc]
    _ = algebraMap Γ(Y, U) _ (w₀.val * b₀) * algebraMap Γ(Y, U) _ a₀ ^ n := by
          rw [map_mul, map_pow]

private theorem exists_primeCompl_clear_basicOpen
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {U : Y.Opens} (hU : IsAffineOpen U) (p : Ideal Γ(Y, U)) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] {s : Γ(X, f ⁻¹ᵁ U)}
    {a₀ a : Γ(Y, U)} (ha₀ : Y.basicOpen a₀ ≤ f.opensRange) (ha : Y.basicOpen a ≤ f.opensRange)
    (ha₀_ne : algebraMap Γ(Y, U) (Localization.AtPrime p) a₀ ≠ 0)
    {g₁ : p.primeCompl} {b₁ : Γ(Y, U)}
    (hg₁_a₀ : have := f.isIso_app _ ha₀
      algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀) g₁.val *
        inv (f.app (Y.basicOpen a₀))
          (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a₀))).op s) =
        algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀) b₁) :
    ∃ u : p.primeCompl, have := f.isIso_app _ ha
      algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) u.val *
        (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) g₁.val *
          inv (f.app (Y.basicOpen a))
            (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a))).op s) -
          algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) b₁) = 0 := by
  have := f.isIso_app _ ha
  have := f.isIso_app _ ha₀
  have := hU.isLocalization_basicOpen a
  let s' := inv (f.app (Y.basicOpen a))
    (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a))).op s)
  let s'₀ := inv (f.app (Y.basicOpen a₀))
    (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a₀))).op s)
  set δ := algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) g₁.val * s' -
    algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) b₁
  obtain ⟨m, d, hm⟩ := IsLocalization.Away.surj a δ
  have hsub₁ : Y.basicOpen (a * a₀) ≤ Y.basicOpen a := Y.basicOpen_mul a a₀ ▸ inf_le_left
  have hsub₂ : Y.basicOpen (a * a₀) ≤ Y.basicOpen a₀ := Y.basicOpen_mul a a₀ ▸ inf_le_right
  have hiso₁₂ : IsIso (f.app (Y.basicOpen (a * a₀))) := f.isIso_app _ (hsub₂.trans ha₀)
  have hs'_eq : Y.presheaf.map (homOfLE hsub₁).op s' =
      Y.presheaf.map (homOfLE hsub₂).op s'₀ := by
    apply (ConcreteCategory.bijective_of_isIso (f.app (Y.basicOpen (a * a₀)))).1
    have h1 := congr($(f.naturality (homOfLE hsub₁).op) s')
    have h2 := congr($(f.naturality (homOfLE hsub₂).op) s'₀)
    have hs1 : (f.app (Y.basicOpen a)) s' =
        X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a))).op s := by simp [s']
    have hs2 : (f.app (Y.basicOpen a₀)) s'₀ =
        X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a₀))).op s := by simp [s'₀]
    dsimp at h1 h2 ⊢
    rw [h1, hs1, h2, hs2, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← X.presheaf.map_comp,
      ← op_comp, homOfLE_comp, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← X.presheaf.map_comp,
      ← op_comp, homOfLE_comp]
  have hresδ : Y.presheaf.map (homOfLE hsub₁).op δ = 0 := by
    simp only [δ, map_sub, map_mul, RingHom.algebraMap_toAlgebra]
    have hY1 : Y.presheaf.map (homOfLE hsub₁).op
        (Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op g₁.val) =
        Y.presheaf.map (homOfLE hsub₂).op
          (Y.presheaf.map (homOfLE (Y.basicOpen_le a₀)).op g₁.val) := by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Y.presheaf.map_comp, ← op_comp,
        homOfLE_comp, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Y.presheaf.map_comp,
        ← op_comp, homOfLE_comp]
    have hY2 : Y.presheaf.map (homOfLE hsub₁).op
        (Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op b₁) =
        Y.presheaf.map (homOfLE hsub₂).op
          (Y.presheaf.map (homOfLE (Y.basicOpen_le a₀)).op b₁) := by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Y.presheaf.map_comp, ← op_comp,
        homOfLE_comp, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Y.presheaf.map_comp,
        ← op_comp, homOfLE_comp]
    rw [hY1, hY2, hs'_eq, ← map_mul, ← map_sub]
    change Y.presheaf.map (homOfLE hsub₂).op
      (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀) g₁.val * s'₀ -
        algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a₀) b₁) = 0
    rw [sub_eq_zero.mpr hg₁_a₀, map_zero]
  have hd_zero : algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (a * a₀)) d = 0 := by
    have hcompd : algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (a * a₀)) d =
        Y.presheaf.map (homOfLE hsub₁).op (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) d) := by
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← RingHom.comp_apply,
        ← CommRingCat.hom_comp, ← Y.presheaf.map_comp, ← op_comp, homOfLE_comp]
    rw [hcompd, ← hm, map_mul, hresδ, zero_mul]
  have := hU.isLocalization_basicOpen (a * a₀)
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (a * a₀) (hd_zero.trans (map_zero _).symm)
  rw [mul_zero] at hk
  let Aₚ := Localization.AtPrime p
  by_cases ha_zero : algebraMap Γ(Y, U) Aₚ a = 0
  · obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl Aₚ a).mp ha_zero
    refine ⟨u, ?_⟩
    have hu_a : algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) u.val = 0 :=
      (IsLocalization.Away.algebraMap_isUnit a).mul_left_eq_zero.mp
        (by rw [← map_mul, hu, map_zero])
    dsimp only
    rw [hu_a, zero_mul]
  · have hd_p : algebraMap Γ(Y, U) Aₚ d = 0 := by
      have hmul_p : (algebraMap Γ(Y, U) Aₚ a * algebraMap Γ(Y, U) Aₚ a₀) ^ k *
          algebraMap Γ(Y, U) Aₚ d = 0 := by
        simpa [map_mul, map_pow] using congrArg (algebraMap Γ(Y, U) Aₚ) hk
      exact (mul_eq_zero.mp hmul_p).resolve_left (pow_ne_zero k (mul_ne_zero ha_zero ha₀_ne))
    obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl Aₚ d).mp hd_p
    refine ⟨u, ?_⟩
    dsimp only
    apply (IsLocalization.Away.algebraMap_pow_isUnit a m).mul_left_injective
    change (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) u.val * δ) *
        algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) a ^ m =
      0 * algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a) a ^ m
    rw [zero_mul, mul_assoc, hm, ← map_mul, hu, map_zero]

private theorem isIntegralElem_mem_range_app_of_isNormalScheme
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsOpenImmersion f]
    [IsSchemeTheoreticallyDominant f] {U : Y.Opens} (hU : IsAffineOpen U) [IsNormalScheme U]
    {s : Γ(X, f ⁻¹ᵁ U)} (hs : (f.app U).hom.IsIntegralElem s) :
    s ∈ (f.app U).hom.range := by
  classical
  have : IsNormalScheme (Spec Γ(Y, U)) := .of_isOpenImmersion hU.isoSpec.inv
  let I : Ideal Γ(Y, U) :=
    { carrier := { g | (f.app U) g * s ∈ (f.app U).hom.range }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {g₁ g₂} ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ ⟨b₁ + b₂, by simp [add_mul, hb₁, hb₂]⟩
      smul_mem' := fun r {g} ⟨b, hb⟩ ↦ ⟨r * b, by simp [smul_eq_mul, mul_assoc, hb]⟩ }
  suffices htop : I = ⊤ by
    have h1 : (1 : Γ(Y, U)) ∈ I := htop ▸ Submodule.mem_top
    simpa [I] using h1
  by_contra hne
  obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hne
  have ⟨hdom, hic⟩ := (isNormalScheme_Spec_iff_forall_localization Γ(Y, U)).mp ‹_› p
  obtain ⟨t, ht₁, ht₂⟩ := exists_finset_basicOpen_cover_preimage f hU
  obtain ⟨a₀, ha₀, ha₀_ne⟩ := exists_basicOpen_ne_zero_atPrime f hU p ht₂
  obtain ⟨g₁, b₁, hg₁_a₀⟩ :=
    exists_local_denominator_basicOpen f hU p hs (ht₁ a₀ ha₀) ha₀_ne
  choose u hu using fun a : t ↦
    exists_primeCompl_clear_basicOpen f hU p (ht₁ a₀ ha₀) (ht₁ a.val a.property) ha₀_ne hg₁_a₀
  let u₀ : p.primeCompl := ∏ a : t, u a
  let g : p.primeCompl := u₀ * g₁
  let b : Γ(Y, U) := u₀.val * b₁
  have hgI : (g : Γ(Y, U)) ∈ I := by
    refine ⟨b, Eq.symm (sub_eq_zero.mp ?_)⟩
    refine eq_zero_of_res_basicOpen_eq_zero f ht₂ _ fun a ↦ ?_
    have hisoa := f.isIso_app _ (ht₁ a.val a.property)
    let s' := inv (f.app (Y.basicOpen a.val))
      (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a.val))).op s)
    have hY_eq : algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a.val) g.val * s' -
        algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a.val) b = 0 := by
      obtain ⟨r, hr⟩ : (u a : Γ(Y, U)) ∣ (u₀ : Γ(Y, U)) := by
        simpa [u₀] using Finset.dvd_prod_of_mem (fun b : t ↦ (u b : Γ(Y, U))) (Finset.mem_univ a)
      have hfactor : algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a.val) g.val * s' -
          algebraMap Γ(Y, U) Γ(Y, Y.basicOpen a.val) b =
          algebraMap Γ(Y, U) _ r * (algebraMap Γ(Y, U) _ (u a).val *
            (algebraMap Γ(Y, U) _ g₁.val * s' - algebraMap Γ(Y, U) _ b₁)) := by
        simp only [g, b, Submonoid.coe_mul, hr, map_mul]
        ring
      rw [hfactor, hu a, mul_zero]
    have hcon := congrArg (f.app (Y.basicOpen a.val)) hY_eq
    have hg_nat := congr($(f.naturality (homOfLE (Y.basicOpen_le a.val)).op) g.val)
    have hb_nat := congr($(f.naturality (homOfLE (Y.basicOpen_le a.val)).op) b)
    have hs'_app : (f.app (Y.basicOpen a.val)) s' =
        X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le a.val))).op s := by simp [s']
    dsimp at hg_nat hb_nat hcon
    simpa only [map_sub, map_mul, RingHom.algebraMap_toAlgebra, hg_nat, hb_nat, hs'_app,
      map_zero] using hcon
  exact g.property (hIp hgI)

/-- Over any normal open `V ⊆ Y`, the relative normalization of `Y` along a quasi-compact
scheme-theoretically dominant open immersion `f : X ⟶ Y` is an isomorphism. -/
theorem le_isoLocus_fromNormalization_of_isNormalScheme {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [IsOpenImmersion f] [IsSchemeTheoreticallyDominant f]
    (V : Y.Opens) [IsNormalScheme V] :
    V ≤ f.fromNormalization.isoLocus := by
  intro y hy
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUV⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy V.isOpen
  refine f.fromNormalization.mem_isoLocus_iff.mpr ⟨U, hyU, ?_⟩
  have : IsNormalScheme U := .of_isOpenImmersion (Y.homOfLE (show U ≤ V from hUV))
  rw [f.isIso_morphismRestrict_fromNormalization_iff hU]
  exact ⟨f.app_injective U, fun _ hs ↦ isIntegralElem_mem_range_app_of_isNormalScheme f hU hs⟩

/-- Over any normal open `V ⊆ Y`, the restriction of `f.fromNormalization` to `V` is an
isomorphism for any quasi-compact scheme-theoretically dominant open immersion `f : X ⟶ Y`. -/
theorem isIso_morphismRestrict_fromNormalization_of_isNormalScheme {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [IsOpenImmersion f] [IsSchemeTheoreticallyDominant f]
    {V : Y.Opens} [IsNormalScheme V] :
    IsIso (f.fromNormalization ∣_ V) :=
  f.fromNormalization.le_isoLocus_iff.mp (f.le_isoLocus_fromNormalization_of_isNormalScheme V)

/-- If `Y` is a normal scheme and `f : X ⟶ Y` is a quasi-compact scheme-theoretically dominant
open immersion, then `f.fromNormalization : f.normalization ⟶ Y` is an isomorphism. -/
instance isIso_fromNormalization_of_isNormalScheme {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [IsOpenImmersion f] [IsSchemeTheoreticallyDominant f] [IsNormalScheme Y] :
    IsIso f.fromNormalization := by
  rw [← f.fromNormalization.isoLocus_eq_top_iff, eq_top_iff]
  exact f.le_isoLocus_fromNormalization_of_isNormalScheme ⊤

end Normal

end AlgebraicGeometry.Scheme.Hom
