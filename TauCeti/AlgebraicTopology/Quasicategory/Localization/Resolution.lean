/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Localizing a full subcategory with a resolution functor

Let `D` be a category with a class of maps `W`, let `ι : D₀ ⥤ D` be a fully faithful functor, and
let `Q : D ⥤ D₀` be a functor that sends `W` into the maps of `D₀` that `ι` sends to `W`. Suppose
that `Q` is a *resolution functor*, with a natural transformation `ε : Q ⋙ ι ⟶ 𝟭 D` whose
components lie in `W`, or a *coresolution functor*, with a natural transformation
`ε : 𝟭 D ⟶ Q ⋙ ι` whose components lie in `W`. For instance `D` may be a category of complexes,
with `D₀` its full subcategory of K-flat complexes and `Q` a functorial K-flat resolution, or with
`D₀` its full subcategory of K-injective complexes and `Q` a functorial K-injective resolution. If
`W` has the two-out-of-three property, the reflector of a reflective full subcategory whose unit has
components in `W` is also a coresolution functor: it sends `W` into the maps that `ι` sends to `W`
by the naturality of the unit. This file shows that the localization of the nerve of `D₀` at the
maps of `W` between its objects is equivalent to the localization of the nerve of `D` at `W`, both
in the sense of `SSet.IsLocalization` and with quasicategory targets: the map induced by `ι` on the
localizations is a categorical equivalence.

The result is first proved for two arbitrary functors `ι : D₀ ⥤ D` and `Q : D ⥤ D₀` between
categories with classes of maps `W₀` and `W`, such that `ι ⋙ Q` and `𝟭 D₀` are joined by a zigzag of
natural transformations whose components are in `W₀`, and `Q ⋙ ι` and `𝟭 D` by a zigzag of natural
transformations whose components are in `W`. The zigzags are expressed by `Relation.EqvGen`: a
single natural transformation `θ` in either direction is the case `.rel _ _ ⟨θ, hθ⟩` or
`.symm _ _ (.rel _ _ ⟨θ, hθ⟩)`. When `ι` and `Q` are the identity functors, the zigzags can be taken
to be trivial, and the statement is the uniqueness of the localization of a nerve
(`SSet.IsLocalization.exists_isCategoricalEquivalence`).

After a localization `L`, such a zigzag becomes an equivalence of functors
(`SSet.HomotopyCategory.nonempty_iso_mk_nerveMap_comp`). The two composites of the maps induced by
`ι` and `Q` on the localizations are then equivalent to the identities, because restriction along a
localization detects equivalences (`SSet.IsLocalization.nonempty_iso_comp_id_of_isEquivalence`), and
`SSet.QCat.isCategoricalEquivalence_of_isEquivalence_comp` concludes.

The objects and the maps of the categories may live in two different universes, as for the
category of complexes of modules, whose objects are one universe above its maps.

## Main results

* `SSet.IsLocalization.isCategoricalEquivalence_of_natTrans` and
  `SSet.IsLocalization.exists_isCategoricalEquivalence_of_natTrans`: functors `ι` and `Q` that are
  inverse to each other up to zigzags of natural transformations with marked components induce a
  categorical equivalence of the localizations of the nerves.
* `SSet.IsLocalization.isCategoricalEquivalence_of_resolution` and
  `SSet.IsLocalization.exists_isCategoricalEquivalence_of_resolution`: the localization of a full
  subcategory with a resolution functor is equivalent to the localization of the category.
* `SSet.IsLocalization.isCategoricalEquivalence_of_coresolution` and
  `SSet.IsLocalization.exists_isCategoricalEquivalence_of_coresolution`: the same for a full
  subcategory with a coresolution functor.

## References

* J. Lurie, *Higher Algebra*, Definition 1.3.4.1.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, §7.1.
* C. Barwick and D. M. Kan, *Relative categories: another model for the homotopy theory of homotopy
  theories*, §3, for homotopy equivalences of relative categories defined by zigzags.
-/

public section

universe v u

open CategoryTheory Simplicial SSet

namespace SSet.IsLocalization

variable {D₀ D : Type u} [Category.{v} D₀] [Category.{v} D]
  {W₀ : MorphismProperty D₀} {W : MorphismProperty D}
  {X₀ X : SSet.{max u v}} {L₀ : nerve D₀ ⟶ X₀} {L : nerve D ⟶ X}

/-- Let `ι : D₀ ⥤ D` and `Q : D ⥤ D₀` be functors such that `ι ⋙ Q` and `𝟭 D₀` are joined by a
zigzag of natural transformations whose components a map `L₀ : N D₀ ⟶ X₀` to a quasicategory sends
to equivalences. If `L ≫ h` is equivalent to `nerveMap Q ≫ L₀` in `Fun(N D, X₀)`, then
`nerveMap ι ≫ L ≫ h` is equivalent to `L₀` in `Fun(N D₀, X₀)`. -/
private theorem exists_isEquivalence_nerveMap_comp_comp [Quasicategory X₀] {ι : D₀ ⥤ D}
    {Q : D ⥤ D₀}
    (hη : Relation.EqvGen (fun F G : D₀ ⥤ D₀ ↦
      ∃ η : F ⟶ G, ∀ a, ((nerve.edgeMk (η.app a)).map L₀).IsEquivalence) (ι ⋙ Q) (𝟭 D₀))
    {h : X ⟶ X₀}
    (β : Edge ((ihomObj₀Equiv _ _).symm (L ≫ h)) ((ihomObj₀Equiv _ _).symm (nerveMap Q ≫ L₀)))
    (hβ : β.IsEquivalence) :
    ∃ β' : Edge ((ihomObj₀Equiv _ _).symm ((nerveMap ι ≫ L) ≫ h)) ((ihomObj₀Equiv _ _).symm L₀),
      β'.IsEquivalence := by
  obtain ⟨i⟩ := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨β.map ((MonoidalClosed.pre (nerveMap ι)).app X₀), hβ.map _⟩
  obtain ⟨j⟩ := HomotopyCategory.nonempty_iso_mk_nerveMap_comp hη
  simp only [pre_app_app_ihomObj₀Equiv_symm] at i
  simp only [Functor.nerveMap_comp, TauCeti.nerveMap_id, Category.assoc, Category.id_comp] at j
  exact HomotopyCategory.nonempty_iso_mk_iff.1 ⟨eqToIso (by rw [Category.assoc]) ≪≫ i ≪≫ j⟩

/-- **Functors inverse up to marked natural transformations induce equivalent localizations.**
Let `ι : D₀ ⥤ D` and `Q : D ⥤ D₀` be functors between categories with classes of maps `W₀` and
`W`, such that `Q` sends `W` into `W₀`. Suppose that `ι ⋙ Q` and `𝟭 D₀` are joined by a zigzag of
natural transformations whose components are in `W₀`, for instance by one natural transformation in
either direction, and `Q ⋙ ι` and `𝟭 D` by a zigzag of natural transformations whose components are
in `W`. Let `L₀` and `L` be localizations of the nerves of `D₀` and `D` at `W₀` and `W`, with
quasicategory targets. Then every map `g` between the targets such that `L₀ ≫ g` is equivalent to
`nerveMap ι ≫ L` is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_natTrans [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W₀ e.hom}) (hL : IsLocalization L {e | W e.hom})
    {ι : D₀ ⥤ D} {Q : D ⥤ D₀} (hQ : W ≤ W₀.inverseImage Q)
    (hη : Relation.EqvGen (fun F G : D₀ ⥤ D₀ ↦ ∃ η : F ⟶ G, ∀ a, W₀ (η.app a)) (ι ⋙ Q) (𝟭 D₀))
    (hε : Relation.EqvGen (fun F G : D ⥤ D ↦ ∃ ε : F ⟶ G, ∀ b, W (ε.app b)) (Q ⋙ ι) (𝟭 D))
    (g : X₀ ⟶ X)
    (α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)))
    (hα : α.IsEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  -- The functor `Q` induces a map `h` in the other direction, with `L ≫ h` equivalent to
  -- `nerveMap Q ≫ L₀`.
  obtain ⟨h, β, hβ⟩ :=
    hL.exists_factorization_up_to_equivalence _ (hL₀.isEquivalence_map_nerveMap_comp Q hQ)
  obtain ⟨β', hβ'⟩ := exists_isEquivalence_nerveMap_comp_comp
    (Relation.EqvGen.mono (fun _ _ ⟨θ, hθ⟩ ↦ ⟨θ, fun a ↦ hL₀.isEquivalence_edgeMk_map (hθ a)⟩)
      _ _ hη) β hβ
  obtain ⟨α', hα'⟩ := exists_isEquivalence_nerveMap_comp_comp
    (Relation.EqvGen.mono (fun _ _ ⟨θ, hθ⟩ ↦ ⟨θ, fun b ↦ hL.isEquivalence_edgeMk_map (hθ b)⟩)
      _ _ hε) α hα
  -- Restriction along `L₀` and along `L` identifies `g ≫ h` and `h ≫ g` with the identities.
  obtain ⟨e₁, he₁⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (nonempty_iso_comp_id_of_isEquivalence hL₀ α hα β' hβ')
  obtain ⟨e₂, he₂⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (nonempty_iso_comp_id_of_isEquivalence hL β hβ α' hα')
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk h) he₁ he₂

/-- Functors `ι` and `Q` as in `SSet.IsLocalization.isCategoricalEquivalence_of_natTrans`, with
`ι` sending `W₀` into `W`, induce a categorical equivalence `g` of the localizations such that
`L₀ ≫ g` is equivalent to `nerveMap ι ≫ L`. -/
theorem exists_isCategoricalEquivalence_of_natTrans [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W₀ e.hom}) (hL : IsLocalization L {e | W e.hom})
    {ι : D₀ ⥤ D} {Q : D ⥤ D₀} (hι : W₀ ≤ W.inverseImage ι) (hQ : W ≤ W₀.inverseImage Q)
    (hη : Relation.EqvGen (fun F G : D₀ ⥤ D₀ ↦ ∃ η : F ⟶ G, ∀ a, W₀ (η.app a)) (ι ⋙ Q) (𝟭 D₀))
    (hε : Relation.EqvGen (fun F G : D ⥤ D ↦ ∃ ε : F ⟶ G, ∀ b, W (ε.app b)) (Q ⋙ ι) (𝟭 D)) :
    ∃ g : X₀ ⟶ X,
      QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
        (ObjectProperty.homMk g) ∧
      ∃ α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)),
        α.IsEquivalence := by
  obtain ⟨g, α, hα⟩ :=
    hL₀.exists_factorization_up_to_equivalence _ (hL.isEquivalence_map_nerveMap_comp ι hι)
  exact ⟨g, isCategoricalEquivalence_of_natTrans hL₀ hL hQ hη hε g α hα, α, hα⟩

section Resolution

variable {ι : D₀ ⥤ D} [ι.Full] [ι.Faithful] {Q : D ⥤ D₀}

/-- **The localization of a full subcategory with a resolution functor.** Let `ι : D₀ ⥤ D` be fully
faithful and let `Q : D ⥤ D₀` send `W` into the maps that `ι` sends to `W`, with a natural
transformation `ε : Q ⋙ ι ⟶ 𝟭 D` whose components are in `W`. Let `L₀` be a localization of the
nerve of `D₀` at the maps that `ι` sends to `W`, and `L` a localization of the nerve of `D` at `W`,
with quasicategory targets. Then every map `g` between the targets such that `L₀ ≫ g` is equivalent
to `nerveMap ι ≫ L` is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_resolution [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W.inverseImage ι e.hom}) (hL : IsLocalization L {e | W e.hom})
    (hQ : W ≤ (W.inverseImage ι).inverseImage Q) (ε : Q ⋙ ι ⟶ 𝟭 D) (hε : ∀ b, W (ε.app b))
    (g : X₀ ⟶ X)
    (α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)))
    (hα : α.IsEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (ObjectProperty.homMk g) :=
  -- The components of `ε` at the objects of `D₀` lift along `ι` to `ι ⋙ Q ⟶ 𝟭 D₀`.
  isCategoricalEquivalence_of_natTrans hL₀ hL hQ
    (.rel _ _ ⟨((Functor.FullyFaithful.ofFullyFaithful ι).whiskeringRight D₀).preimage
      (Functor.whiskerLeft ι ε), fun a ↦ by simpa using hε (ι.obj a)⟩) (.rel _ _ ⟨ε, hε⟩) g α hα

/-- The localization of a full subcategory with a resolution functor, as in
`SSet.IsLocalization.isCategoricalEquivalence_of_resolution`, is equivalent to the localization of
the category: there is a categorical equivalence `g` such that `L₀ ≫ g` is equivalent to
`nerveMap ι ≫ L`. -/
theorem exists_isCategoricalEquivalence_of_resolution [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W.inverseImage ι e.hom}) (hL : IsLocalization L {e | W e.hom})
    (hQ : W ≤ (W.inverseImage ι).inverseImage Q) (ε : Q ⋙ ι ⟶ 𝟭 D) (hε : ∀ b, W (ε.app b)) :
    ∃ g : X₀ ⟶ X,
      QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
        (ObjectProperty.homMk g) ∧
      ∃ α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)),
        α.IsEquivalence := by
  obtain ⟨g, α, hα⟩ :=
    hL₀.exists_factorization_up_to_equivalence _ (hL.isEquivalence_map_nerveMap_comp ι le_rfl)
  exact ⟨g, isCategoricalEquivalence_of_resolution hL₀ hL hQ ε hε g α hα, α, hα⟩

/-- **The localization of a full subcategory with a coresolution functor.** Let `ι : D₀ ⥤ D` be
fully faithful and let `Q : D ⥤ D₀` send `W` into the maps that `ι` sends to `W`, with a natural
transformation `ε : 𝟭 D ⟶ Q ⋙ ι` whose components are in `W`. Let `L₀` be a localization of the
nerve of `D₀` at the maps that `ι` sends to `W`, and `L` a localization of the nerve of `D` at `W`,
with quasicategory targets. Then every map `g` between the targets such that `L₀ ≫ g` is equivalent
to `nerveMap ι ≫ L` is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_coresolution [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W.inverseImage ι e.hom}) (hL : IsLocalization L {e | W e.hom})
    (hQ : W ≤ (W.inverseImage ι).inverseImage Q) (ε : 𝟭 D ⟶ Q ⋙ ι) (hε : ∀ b, W (ε.app b))
    (g : X₀ ⟶ X)
    (α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)))
    (hα : α.IsEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (ObjectProperty.homMk g) :=
  -- The components of `ε` at the objects of `D₀` lift along `ι` to `𝟭 D₀ ⟶ ι ⋙ Q`.
  isCategoricalEquivalence_of_natTrans hL₀ hL hQ
    (.symm _ _ (.rel _ _ ⟨((Functor.FullyFaithful.ofFullyFaithful ι).whiskeringRight D₀).preimage
      (Functor.whiskerLeft ι ε), fun a ↦ by simpa using hε (ι.obj a)⟩))
    (.symm _ _ (.rel _ _ ⟨ε, hε⟩)) g α hα

/-- The localization of a full subcategory with a coresolution functor, as in
`SSet.IsLocalization.isCategoricalEquivalence_of_coresolution`, is equivalent to the localization of
the category: there is a categorical equivalence `g` such that `L₀ ≫ g` is equivalent to
`nerveMap ι ≫ L`. -/
theorem exists_isCategoricalEquivalence_of_coresolution [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W.inverseImage ι e.hom}) (hL : IsLocalization L {e | W e.hom})
    (hQ : W ≤ (W.inverseImage ι).inverseImage Q) (ε : 𝟭 D ⟶ Q ⋙ ι) (hε : ∀ b, W (ε.app b)) :
    ∃ g : X₀ ⟶ X,
      QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
        (ObjectProperty.homMk g) ∧
      ∃ α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)),
        α.IsEquivalence := by
  obtain ⟨g, α, hα⟩ :=
    hL₀.exists_factorization_up_to_equivalence _ (hL.isEquivalence_map_nerveMap_comp ι le_rfl)
  exact ⟨g, isCategoricalEquivalence_of_coresolution hL₀ hL hQ ε hε g α hα, α, hα⟩

end Resolution

end SSet.IsLocalization
