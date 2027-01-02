/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.PoleBound
public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence

/-!
# Morphisms of vector bundles with bounded poles

Let `E` and `F` be finite locally free sheaves on a scheme `X` and `φ : E|_U ⟶ F|_U` a morphism on
an open subscheme `U`. This file applies the bounds on poles of
`TauCeti.AlgebraicGeometry.Modules.PoleBound` to `φ`, which is regarded as a morphism of modules by
`FiniteLocallyFreeSheaf.toModuleHom`. The bounds are preserved by the restriction
`FiniteLocallyFreeSheaf.restrictOpenHom` to a smaller open and by the pullback
`Scheme.Hom.pullbackOpenHom` along a morphism of schemes.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.hasPolesBoundedBy_top_toModuleHom_iff`: no
  poles means that the morphism extends to `X`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_iso_of_hasPolesBoundedBy_top`: if
  restriction to `U` is faithful, an isomorphism over `U` which has no poles in either direction
  extends to an isomorphism over `X`;
* `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy.restrictOpenHom`,
  `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy.pullbackOpenHom`: restriction and
  pullback, with the versions for `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedByDiv`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.hasPolesBoundedBy_iff_of_flat`: if `U` is
  scheme-theoretically dense with quasi-compact inclusion, bounds can be tested on a flat covering
  of `X`;
* `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy.toModuleHom_comp`,
  `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedByDiv.toModuleHom_comp`: bounds multiply
  under composition;
* `AlgebraicGeometry.Scheme.Modules.Hom.HasPolesBoundedBy.tensorOpenHom`: bounds are kept by
  tensoring with a vector bundle on `X`;
* `FiniteLocallyFreeSheaf.ExtendsToElementaryModification.hasPolesBoundedBy_inv`: the inverse of an
  elementary modification along `γ` has poles bounded by the ideal sheaf of `γ`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.eventually_hasPolesBoundedBy_pow`: if `X` is
  quasi-compact, `I` is locally finitely generated and `U` is a quasi-compactly embedded,
  scheme-theoretically dense open containing the complement of `V(I)`, then every morphism over `U`
  has poles bounded by `I ^ n` for large `n`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

open TauCeti.AlgebraicGeometry FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {U V : X.Opens} {I : X.IdealSheafData}
  {φ : (FiniteLocallyFreeSheaf.pullback U.ι).obj E ⟶ (FiniteLocallyFreeSheaf.pullback U.ι).obj F}

/-- Restriction to a smaller open keeps a bound by a difference of divisors. -/
theorem HasPolesBoundedByDiv.restrictOpenHom {J : X.IdealSheafData}
    (h : (toModuleHom φ).HasPolesBoundedByDiv I J) (hV : V ≤ U) :
    (toModuleHom (FiniteLocallyFreeSheaf.restrictOpenHom hV φ)).HasPolesBoundedByDiv I J := by
  rw [toModuleHom_restrictOpenHom]
  exact h.restrict (X.homOfLE_ι hV)

/-- Pullback along `g : X' ⟶ X` to an open `W` of `X'` over `U` keeps a bound by a difference of
divisors, with the ideals replaced by their inverse images. This requires `g^* I` to be the inverse
image ideal, which holds when `I` and the inverse image are ideals of effective Cartier
divisors. -/
theorem HasPolesBoundedByDiv.pullbackOpenHom {J : X.IdealSheafData}
    (h : (toModuleHom φ).HasPolesBoundedByDiv I J) {X' : Scheme.{u}} (g : X' ⟶ X) {W : X'.Opens}
    (hW : W ≤ g ⁻¹ᵁ U) [IsIso (I.pullbackSheafHom g)] :
    (toModuleHom (Scheme.Hom.pullbackOpenHom g hW φ)).HasPolesBoundedByDiv
      (I.comap g) (J.comap g) := by
  rw [Scheme.Hom.toModuleHom_pullbackOpenHom]
  simpa only [Category.assoc] using
    ((h.pullback ⟨Scheme.Hom.resLE_comp_ι g hW⟩).comp_map _).map_comp _

/-- **Bounds by differences of divisors add under composition** of morphisms of vector bundles over
`U`. -/
theorem HasPolesBoundedByDiv.toModuleHom_comp {G : FiniteLocallyFreeSheaf X}
    {J I' J' : X.IdealSheafData}
    {ψ : (FiniteLocallyFreeSheaf.pullback U.ι).obj F ⟶ (FiniteLocallyFreeSheaf.pullback U.ι).obj G}
    (hφ : (toModuleHom φ).HasPolesBoundedByDiv I J)
    (hψ : (toModuleHom ψ).HasPolesBoundedByDiv I' J') :
    (toModuleHom (φ ≫ ψ)).HasPolesBoundedByDiv (I * I') (J * J') := by
  rw [FiniteLocallyFreeSheaf.toModuleHom_comp]
  exact hφ.comp_of_mono hψ

/-- Restriction to a smaller open keeps a bound on the poles. -/
theorem HasPolesBoundedBy.restrictOpenHom (h : (toModuleHom φ).HasPolesBoundedBy I) (hV : V ≤ U) :
    (toModuleHom (FiniteLocallyFreeSheaf.restrictOpenHom hV φ)).HasPolesBoundedBy I :=
  ((hasPolesBoundedByDiv_top_right_iff.mpr h).restrictOpenHom hV).hasPolesBoundedBy

/-- Pullback along `g : X' ⟶ X` to an open `W` of `X'` over `U` keeps a bound on the poles, with the
ideal replaced by its inverse image. This requires `g^* I` to be the inverse image ideal, which
holds when `I` and the inverse image are ideals of effective Cartier divisors. -/
theorem HasPolesBoundedBy.pullbackOpenHom (h : (toModuleHom φ).HasPolesBoundedBy I)
    {X' : Scheme.{u}} (g : X' ⟶ X) {W : X'.Opens} (hW : W ≤ g ⁻¹ᵁ U)
    [IsIso (I.pullbackSheafHom g)] :
    (toModuleHom (Scheme.Hom.pullbackOpenHom g hW φ)).HasPolesBoundedBy (I.comap g) :=
  ((hasPolesBoundedByDiv_top_right_iff.mpr h).pullbackOpenHom g hW).hasPolesBoundedBy

/-- Tensoring with a vector bundle `K` on `X` keeps a bound on the poles. -/
theorem HasPolesBoundedBy.tensorOpenHom (h : (toModuleHom φ).HasPolesBoundedBy I)
    (K : FiniteLocallyFreeSheaf X) :
    (toModuleHom (FiniteLocallyFreeSheaf.tensorOpenHom K φ)).HasPolesBoundedBy I := by
  rw [toModuleHom_tensorOpenHom]
  exact h.tensorLeft K.obj

/-- **Bounds on poles multiply under composition** of morphisms of vector bundles over `U`. -/
theorem HasPolesBoundedBy.toModuleHom_comp {G : FiniteLocallyFreeSheaf X} {J : X.IdealSheafData}
    {ψ : (FiniteLocallyFreeSheaf.pullback U.ι).obj F ⟶ (FiniteLocallyFreeSheaf.pullback U.ι).obj G}
    (hφ : (toModuleHom φ).HasPolesBoundedBy I) (hψ : (toModuleHom ψ).HasPolesBoundedBy J) :
    (toModuleHom (φ ≫ ψ)).HasPolesBoundedBy (I * J) :=
  ((hasPolesBoundedByDiv_top_right_iff.mpr hφ).toModuleHom_comp
    (hasPolesBoundedByDiv_top_right_iff.mpr hψ)).hasPolesBoundedBy

end AlgebraicGeometry.Scheme.Modules.Hom

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules Scheme.Modules.Hom

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {U : X.Opens} {I : X.IdealSheafData}
  {φ : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F}

/-- A morphism of vector bundles over `U` has no poles if and only if it is the restriction of a
morphism of vector bundles on `X`. -/
-- The priority puts this before the general `Scheme.Modules.Hom.hasPolesBoundedBy_top_iff`, which
-- would give a statement about morphisms of the underlying modules.
@[simp high]
theorem hasPolesBoundedBy_top_toModuleHom_iff :
    (toModuleHom φ).HasPolesBoundedBy ⊤ ↔
      ∃ g : E ⟶ F, (pullback U.ι).map g = φ := by
  rw [hasPolesBoundedBy_top_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨ObjectProperty.homMk g, hom_ext_of_toModuleHom_eq ((toModuleHom_map _).trans hg)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.hom, (toModuleHom_map g).symm⟩

/-- The restriction to `U` of a morphism of vector bundles on `X` has poles bounded by every
ideal. -/
theorem hasPolesBoundedBy_toModuleHom_map (I : X.IdealSheafData) (g : E ⟶ F) :
    (toModuleHom ((pullback U.ι).map g)).HasPolesBoundedBy I := by
  rw [toModuleHom_map]
  exact hasPolesBoundedBy_map I g.hom

/-- **Bounds on poles are local for flat coverings.** Let `U` be a scheme-theoretically dense open
of `X` with quasi-compact inclusion, and let `g i : X' i ⟶ X` be a jointly surjective family of flat
morphisms. The poles of a morphism `φ : E|_U ⟶ F|_U` of vector bundles are bounded by `I` if and
only if, for every `i`, the poles of its pullback to `(g i)⁻¹ U` are bounded by the inverse image of
`I`. -/
theorem hasPolesBoundedBy_iff_of_flat [QuasiCompact U.ι] [IsSchemeTheoreticallyDominant U.ι]
    {ι : Type*} {X' : ι → Scheme.{u}} {g : ∀ i, X' i ⟶ X} [∀ i, Flat (g i)]
    (hg : ∀ x, ∃ i, x ∈ Set.range (g i)) {W : ∀ i, (X' i).Opens} (hW : ∀ i, W i = g i ⁻¹ᵁ U) :
    (toModuleHom φ).HasPolesBoundedBy I ↔ ∀ i,
      (toModuleHom (Scheme.Hom.pullbackOpenHom (g i) (hW i).le φ)).HasPolesBoundedBy
        (I.comap (g i)) := by
  have := U.ι.mono_pullbackPushforwardAdjunction_unit F.property
  have := F.property.1
  rw [Scheme.Modules.Hom.hasPolesBoundedBy_iff_of_flat hg
    fun i ↦ (g i).isPullback_resLE_of_eq U (hW i)]
  refine forall_congr' fun i ↦ ?_
  rw [Scheme.Hom.toModuleHom_pullbackOpenHom, hasPolesBoundedBy_map_comp_iff]
  simp only [← Category.assoc, hasPolesBoundedBy_comp_map_iff]

/-- The restriction to `U` of a morphism of vector bundles on `X` has poles bounded by `I` divided
by `J` if `I ≤ J`. -/
theorem hasPolesBoundedByDiv_toModuleHom_map {J : X.IdealSheafData} (hIJ : I ≤ J) (g : E ⟶ F) :
    (toModuleHom ((pullback U.ι).map g)).HasPolesBoundedByDiv I J := by
  rw [toModuleHom_map]
  exact hasPolesBoundedByDiv_map hIJ g.hom

/-- Bounds by differences of divisors are invariant under isomorphisms of the two vector bundles: if
the isomorphisms `a : E ≅ E'` and `b : F ≅ F'` on `X` identify `φ : E|_U ⟶ F|_U` with
`ψ : E'|_U ⟶ F'|_U`, then `φ` and `ψ` have the same bounds. -/
theorem hasPolesBoundedByDiv_toModuleHom_iff_of_iso {J : X.IdealSheafData}
    {E' F' : FiniteLocallyFreeSheaf X} {ψ : (pullback U.ι).obj E' ⟶ (pullback U.ι).obj F'}
    (a : E ≅ E') (b : F ≅ F')
    (w : φ ≫ (pullback U.ι).map b.hom = (pullback U.ι).map a.hom ≫ ψ) :
    (toModuleHom φ).HasPolesBoundedByDiv I J ↔ (toModuleHom ψ).HasPolesBoundedByDiv I J := by
  rw [← hasPolesBoundedByDiv_comp_map_iff b.hom.hom, ← hasPolesBoundedByDiv_map_comp_iff a.hom.hom,
    ← toModuleHom_map, ← toModuleHom_map, ← toModuleHom_comp, ← toModuleHom_comp, w]

/-- Bounds on poles are invariant under isomorphisms of the two vector bundles: if the isomorphisms
`a : E ≅ E'` and `b : F ≅ F'` on `X` identify `φ : E|_U ⟶ F|_U` with `ψ : E'|_U ⟶ F'|_U`, then `φ`
and `ψ` have the same bounds. -/
theorem hasPolesBoundedBy_toModuleHom_iff_of_iso {E' F' : FiniteLocallyFreeSheaf X}
    {ψ : (pullback U.ι).obj E' ⟶ (pullback U.ι).obj F'} (a : E ≅ E') (b : F ≅ F')
    (w : φ ≫ (pullback U.ι).map b.hom = (pullback U.ι).map a.hom ≫ ψ) :
    (toModuleHom φ).HasPolesBoundedBy I ↔ (toModuleHom ψ).HasPolesBoundedBy I := by
  simpa only [hasPolesBoundedByDiv_top_right_iff] using
    hasPolesBoundedByDiv_toModuleHom_iff_of_iso (J := ⊤) a b w

/-- `hasPolesBoundedBy_toModuleHom_iff_of_iso` for an isomorphism `φ : E|_U ≅ F|_U` and its inverse:
if isomorphisms `a : E ≅ E'` and `b : F ≅ F'` on `X` identify `φ` with `ψ : E'|_U ≅ F'|_U`, then `φ`
and `ψ` have the same bounds, and so do their inverses. -/
theorem hasPolesBoundedBy_hom_inv_iff_of_iso {E' F' : FiniteLocallyFreeSheaf X}
    {J : X.IdealSheafData} {φ : (pullback U.ι).obj E ≅ (pullback U.ι).obj F}
    {ψ : (pullback U.ι).obj E' ≅ (pullback U.ι).obj F'} (a : E ≅ E') (b : F ≅ F')
    (w : φ.hom ≫ (pullback U.ι).map b.hom = (pullback U.ι).map a.hom ≫ ψ.hom) :
    (toModuleHom φ.hom).HasPolesBoundedBy I ∧ (toModuleHom φ.inv).HasPolesBoundedBy J ↔
      (toModuleHom ψ.hom).HasPolesBoundedBy I ∧ (toModuleHom ψ.inv).HasPolesBoundedBy J :=
  and_congr (hasPolesBoundedBy_toModuleHom_iff_of_iso a b w)
    (hasPolesBoundedBy_toModuleHom_iff_of_iso b a (CommSq.mk w).horiz_inv.w)

/-- If restriction to `U` is faithful, an isomorphism `E|_U ≅ F|_U` such that neither it nor its
inverse has poles is the restriction of an isomorphism `E ≅ F`. -/
theorem exists_iso_of_hasPolesBoundedBy_top [(pullback U.ι).Faithful]
    (φ : (pullback U.ι).obj E ≅ (pullback U.ι).obj F)
    (h : (toModuleHom φ.hom).HasPolesBoundedBy ⊤) (h' : (toModuleHom φ.inv).HasPolesBoundedBy ⊤) :
    ∃ e : E ≅ F, (pullback U.ι).mapIso e = φ := by
  obtain ⟨g, hg⟩ := hasPolesBoundedBy_top_toModuleHom_iff.mp h
  obtain ⟨g', hg'⟩ := hasPolesBoundedBy_top_toModuleHom_iff.mp h'
  exact ⟨⟨g, g', (pullback U.ι).map_injective (by simp [hg, hg']),
    (pullback U.ι).map_injective (by simp [hg, hg'])⟩, Iso.ext hg⟩

/-- A morphism on `U` which extends to an elementary modification has no poles, so that it satisfies
every bound on the poles. -/
theorem ExtendsToElementaryModification.hasPolesBoundedBy {S : Scheme.{u}} {γ : S ⟶ X}
    (h : ExtendsToElementaryModification γ φ) (I : X.IdealSheafData) :
    (toModuleHom φ).HasPolesBoundedBy I := by
  obtain ⟨g, -, rfl⟩ := extendsToElementaryModification_iff.mp h
  exact hasPolesBoundedBy_toModuleHom_map I g

/-- **The inverse of an elementary modification has simple poles.** If a morphism `φ : E|_U ⟶ F|_U`
extends to an elementary modification `E ⟶ F` along `γ` and is an isomorphism, then `φ⁻¹` has poles
bounded by the ideal sheaf of `γ`, because this ideal kills the cokernel of `E ⟶ F`. -/
theorem ExtendsToElementaryModification.hasPolesBoundedBy_inv {S : Scheme.{u}} {γ : S ⟶ X}
    (h : ExtendsToElementaryModification γ φ) [IsIso φ] :
    (toModuleHom (inv φ)).HasPolesBoundedBy γ.ker := by
  obtain ⟨g, hg, rfl⟩ := extendsToElementaryModification_iff.mp h
  obtain ⟨L, -, q, w, hS⟩ := isElementaryModification_iff_exists_shortExact.mp hg
  have := hS.mono_f
  have hq : γ.ker.tensorSheafι F.obj ≫ q = 0 := by
    rw [← Scheme.IdealSheafData.tensorSheafι_naturality, γ.tensorSheafι_pushforward_eq_zero,
      Limits.comp_zero]
  have : IsIso ((Scheme.Modules.pullback U.ι).map g.hom) := by
    rw [← toModuleHom_map]
    infer_instance
  simpa only [toModuleHom_inv, toModuleHom_map] using
    hasPolesBoundedBy_inv_map (hS.exact.lift _ hq) (hS.exact.lift_f _ hq)

/-- **Poles of morphisms of vector bundles are bounded by powers.** Let `X` be quasi-compact, `I` a
locally finitely generated ideal sheaf and `U` a quasi-compactly embedded, scheme-theoretically
dense open containing the complement of `V(I)`. Then every morphism `E|_U ⟶ F|_U` of vector bundles
has poles bounded by `I ^ n` for all sufficiently large `n`. -/
theorem eventually_hasPolesBoundedBy_pow [CompactSpace X] [QuasiCompact U.ι]
    [IsSchemeTheoreticallyDominant U.ι] (hI : ∀ W : X.affineOpens, (I.ideal W).FG)
    (hU : I.support.compl ≤ U) (φ : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F) :
    ∀ᶠ n : ℕ in Filter.atTop, (toModuleHom φ).HasPolesBoundedBy (I ^ n) :=
  have := U.ι.mono_pullbackPushforwardAdjunction_unit F.property
  Scheme.Modules.Hom.eventually_hasPolesBoundedBy_pow hI hU _

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
