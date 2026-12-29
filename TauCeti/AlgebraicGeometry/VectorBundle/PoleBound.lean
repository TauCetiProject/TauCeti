/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.PoleBound
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom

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
  pullback;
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

/-- Restriction to a smaller open keeps a bound on the poles. -/
theorem HasPolesBoundedBy.restrictOpenHom (h : (toModuleHom φ).HasPolesBoundedBy I) (hV : V ≤ U) :
    (toModuleHom (FiniteLocallyFreeSheaf.restrictOpenHom hV φ)).HasPolesBoundedBy I := by
  rw [toModuleHom_restrictOpenHom]
  exact h.restrict (X.homOfLE_ι hV)

/-- Pullback along `g : X' ⟶ X` to an open `W` of `X'` over `U` keeps a bound on the poles, with the
ideal replaced by its inverse image. This requires `g^* I` to be the inverse image ideal, which
holds when `I` and the inverse image are ideals of effective Cartier divisors. -/
theorem HasPolesBoundedBy.pullbackOpenHom (h : (toModuleHom φ).HasPolesBoundedBy I)
    {X' : Scheme.{u}} (g : X' ⟶ X) {W : X'.Opens} (hW : W ≤ g ⁻¹ᵁ U)
    [IsIso (I.pullbackSheafHom g)] :
    (toModuleHom (Scheme.Hom.pullbackOpenHom g hW φ)).HasPolesBoundedBy (I.comap g) := by
  rw [Scheme.Hom.toModuleHom_pullbackOpenHom]
  simpa only [Category.assoc] using
    ((h.pullback ⟨Scheme.Hom.resLE_comp_ι g hW⟩).comp_map _).map_comp _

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
