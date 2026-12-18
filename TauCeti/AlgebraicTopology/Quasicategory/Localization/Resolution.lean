/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Localizing a full subcategory with a resolution functor

Let `D` be a category with a class of maps `W`, let `ι : D₀ ⥤ D` be a fully faithful functor, and
let `Q : D ⥤ D₀` be a *resolution functor*: it sends `W` into the maps of `D₀` that `ι` sends to
`W`, and there is a natural transformation `ε : Q ⋙ ι ⟶ 𝟭 D` whose components lie in `W`. For
instance `D` may be a category of complexes, `D₀` its full subcategory of K-flat or K-injective
complexes and `Q` a functorial resolution. This file shows that the localization of the nerve of
`D₀` at the maps of `W` between its objects is equivalent to the localization of the nerve of `D`
at `W`, both in the sense of `SSet.IsLocalization` and with quasicategory targets: the map induced
by `ι` on the localizations is a categorical equivalence. Applied with `ι` and `Q` the identity
functors and `ε` the identity, this recovers the uniqueness of the localization of a nerve
(`SSet.IsLocalization.exists_isCategoricalEquivalence`).

The result is first proved for two arbitrary functors `ι : D₀ ⥤ D` and `Q : D ⥤ D₀` between
categories with classes of maps `W₀` and `W`, with natural transformations `ι ⋙ Q ⟶ 𝟭 D₀` and
`Q ⋙ ι ⟶ 𝟭 D` whose components are in `W₀` and in `W`. Such a natural transformation `θ` induces a
simplicial homotopy of nerves (`CategoryTheory.NatTrans.nerveHomotopy`), hence an edge of the
functor quasicategory, and after a map `L` out of the nerve of the target this edge is an
equivalence exactly when `L` sends the components of `θ` to equivalences
(`CategoryTheory.NatTrans.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff`). The
two composites of the maps induced by `ι` and `Q` on the localizations are then equivalent to the
identities, because restriction along a localization detects equivalences
(`SSet.IsLocalization.nonempty_iso_comp_id_of_isEquivalence`).

The objects and the maps of the categories may live in two different universes, as for the
category of complexes of modules, whose objects are one universe above its maps.

## Main results

* `CategoryTheory.NatTrans.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff`: the edge
  of `Fun(N A, X)` induced by a natural transformation `θ` and a map `L : N B ⟶ X` is an
  equivalence exactly when `L` sends every component of `θ` to an equivalence.
* `SSet.IsLocalization.isCategoricalEquivalence_of_natTrans`: functors `ι` and `Q` that are
  inverse to each other up to natural transformations with marked components induce a categorical
  equivalence of the localizations of the nerves.
* `SSet.IsLocalization.isCategoricalEquivalence_of_resolution` and
  `SSet.IsLocalization.exists_isCategoricalEquivalence_of_resolution`: the localization of a full
  subcategory with a resolution functor is equivalent to the localization of the category.

## References

* J. Lurie, *Higher Algebra*, Definition 1.3.4.1.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, §7.1.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial SSet

namespace CategoryTheory.NatTrans

variable {A B : Type u} [Category.{v} A] [Category.{v} B] {F G : A ⥤ B}

/-- The edge of the functor quasicategory `Fun(N A, X)` from `nerveMap F ≫ L` to `nerveMap G ≫ L`
induced by a natural transformation `θ : F ⟶ G` and a map `L : N B ⟶ X` to a quasicategory is an
equivalence exactly when `L` sends every component of `θ` to an equivalence of `X`. -/
theorem isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff (θ : F ⟶ G)
    {X : SSet.{max u v}} [Quasicategory X] (L : nerve B ⟶ X) :
    ((ihomEdgeEquiv _ _).symm (θ.nerveHomotopy.postcomp L)).IsEquivalence ↔
      ∀ a, ((nerve.edgeMk (θ.app a)).map L).IsEquivalence := by
  -- The component at a vertex `x` is the image under `L` of the vertical edge over `x`.
  have hx (x : (nerve A) _⦋0⦌) :
      (((ihomEdgeEquiv _ _).symm (θ.nerveHomotopy.postcomp L)).map (evalAt x X)).edge =
        L.app _ (θ.nerveHomotopy.h.app _ (verticalEdge x)) := by
    rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.postcomp_h, ← yonedaEquiv_lift_const_id]
    -- `yonedaEquiv_comp`, twice, which holds by `rfl`.
    rfl
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  refine (nerveEquiv.symm.forall_congr fun a ↦ Edge.isEquivalence_iff_of_edge_eq ?_).symm
  exact (Edge.map_edge _ _).trans
    ((congrArg (L.app _) (nerveHomotopy_h_app_verticalEdge θ a)).symm.trans (hx _).symm)

end CategoryTheory.NatTrans

namespace SSet.IsLocalization

variable {D₀ D : Type u} [Category.{v} D₀] [Category.{v} D]
  {W₀ : MorphismProperty D₀} {W : MorphismProperty D}
  {X₀ X : SSet.{max u v}} {L₀ : nerve D₀ ⟶ X₀} {L : nerve D ⟶ X}

/-- A localization of the nerve of `D` at the maps of `W`, with quasicategory target, sends the
edge of every map of `W` to an equivalence. -/
lemma isEquivalence_edgeMk_map [Quasicategory X] (hL : IsLocalization L {e | W e.hom}) {a b : D}
    {f : a ⟶ b} (hf : W f) : ((nerve.edgeMk f).map L).IsEquivalence := by
  -- Both edges are the image under `L` of the edge `mk₁ f` of the nerve.
  exact (Edge.isEquivalence_iff_of_edge_eq (by rfl)).1
    (hL.isEquivalence_map (nerve.edgeMk f).edge hf)

/-- A functor `F` sending `W` into `W₀`, followed by a localization of the nerve at `W₀`, sends
every edge of `W` to an equivalence. -/
private lemma isEquivalence_map_nerveMap_comp [Quasicategory X₀]
    (hL₀ : IsLocalization L₀ {e | W₀ e.hom}) (F : D ⥤ D₀) (hF : W ≤ W₀.inverseImage F) :
    ∀ w ∈ {e : (nerve D) _⦋1⦌ | W e.hom}, ((Edge.mk' w).map (nerveMap F ≫ L₀)).IsEquivalence :=
  -- Both edges are the image under `L₀` of the image of `w` under `nerveMap F`.
  fun w hw ↦ (Edge.isEquivalence_iff_of_edge_eq (by rfl)).1
    (hL₀.isEquivalence_map ((nerveMap F).app _ w) (hF _ hw))

/-- If `L ≫ h` is equivalent to `nerveMap Q ≫ L₀` and `L₀` inverts the components of a natural
transformation `ι ⋙ Q ⟶ 𝟭 D₀`, then `nerveMap ι ≫ L ≫ h` is equivalent to `L₀`. -/
private lemma exists_isEquivalence_nerveMap_comp_comp [Quasicategory X₀] {ι : D₀ ⥤ D}
    {Q : D ⥤ D₀} (η : ι ⋙ Q ⟶ 𝟭 D₀) (hη : ∀ a, ((nerve.edgeMk (η.app a)).map L₀).IsEquivalence)
    {h : X ⟶ X₀}
    (β : Edge ((ihomObj₀Equiv _ _).symm (L ≫ h)) ((ihomObj₀Equiv _ _).symm (nerveMap Q ≫ L₀)))
    (hβ : β.IsEquivalence) :
    ∃ β' : Edge ((ihomObj₀Equiv _ _).symm ((nerveMap ι ≫ L) ≫ h)) ((ihomObj₀Equiv _ _).symm L₀),
      β'.IsEquivalence := by
  obtain ⟨i⟩ := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨β.map ((pre (nerveMap ι)).app X₀), hβ.map _⟩
  obtain ⟨j⟩ := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨_, (η.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff L₀).2 hη⟩
  simp only [pre_app_app_ihomObj₀Equiv_symm] at i
  simp only [Functor.nerveMap_comp, TauCeti.nerveMap_id, Category.assoc, Category.id_comp] at j
  exact HomotopyCategory.nonempty_iso_mk_iff.1 ⟨eqToIso (by rw [Category.assoc]) ≪≫ i ≪≫ j⟩

/-- **Functors inverse up to marked natural transformations induce equivalent localizations.**
Let `ι : D₀ ⥤ D` and `Q : D ⥤ D₀` be functors between categories with classes of maps `W₀` and
`W`, such that `Q` sends `W` into `W₀`, with natural transformations `ι ⋙ Q ⟶ 𝟭 D₀` and
`Q ⋙ ι ⟶ 𝟭 D` whose components are in `W₀` and in `W`. Let `L₀` and `L` be localizations of the
nerves of `D₀` and `D` at `W₀` and `W`, with quasicategory targets. Then every map `g` between the
targets such that `L₀ ≫ g` is equivalent to `nerveMap ι ≫ L` is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_natTrans [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W₀ e.hom}) (hL : IsLocalization L {e | W e.hom})
    {ι : D₀ ⥤ D} {Q : D ⥤ D₀} (hQ : W ≤ W₀.inverseImage Q) (η : ι ⋙ Q ⟶ 𝟭 D₀)
    (hη : ∀ a, W₀ (η.app a)) (ε : Q ⋙ ι ⟶ 𝟭 D) (hε : ∀ b, W (ε.app b)) (g : X₀ ⟶ X)
    (α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)))
    (hα : α.IsEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  -- The functor `Q` induces a map `h` in the other direction, with `L ≫ h` equivalent to
  -- `nerveMap Q ≫ L₀`.
  obtain ⟨h, β, hβ⟩ :=
    hL.exists_factorization_up_to_equivalence _ (isEquivalence_map_nerveMap_comp hL₀ Q hQ)
  obtain ⟨β', hβ'⟩ := exists_isEquivalence_nerveMap_comp_comp η
    (fun a ↦ hL₀.isEquivalence_edgeMk_map (hη a)) β hβ
  obtain ⟨α', hα'⟩ := exists_isEquivalence_nerveMap_comp_comp ε
    (fun b ↦ hL.isEquivalence_edgeMk_map (hε b)) α hα
  -- Restriction along `L₀` and along `L` identifies `g ≫ h` and `h ≫ g` with the identities.
  obtain ⟨e₁, he₁⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (nonempty_iso_comp_id_of_isEquivalence hL₀ α hα β' hβ')
  obtain ⟨e₂, he₂⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (nonempty_iso_comp_id_of_isEquivalence hL β hβ α' hα')
  let g' : (⟨X₀, inferInstance⟩ : QCat.{max u v}) ⟶ ⟨X, inferInstance⟩ := ObjectProperty.homMk g
  let h' : (⟨X, inferInstance⟩ : QCat.{max u v}) ⟶ ⟨X₀, inferInstance⟩ := ObjectProperty.homMk h
  obtain ⟨η'⟩ := QCat.nonempty_iso_of_isEquivalence (f := g' ≫ h') (g := 𝟙 _) he₁
  obtain ⟨ε'⟩ := QCat.nonempty_iso_of_isEquivalence (f := h' ≫ g') (g := 𝟙 _) he₂
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit η'.symm ε', rfl⟩

/-- Functors `ι` and `Q` as in `SSet.IsLocalization.isCategoricalEquivalence_of_natTrans`, with
`ι` sending `W₀` into `W`, induce a categorical equivalence `g` of the localizations such that
`L₀ ≫ g` is equivalent to `nerveMap ι ≫ L`. -/
theorem exists_isCategoricalEquivalence_of_natTrans [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W₀ e.hom}) (hL : IsLocalization L {e | W e.hom})
    {ι : D₀ ⥤ D} {Q : D ⥤ D₀} (hι : W₀ ≤ W.inverseImage ι) (hQ : W ≤ W₀.inverseImage Q)
    (η : ι ⋙ Q ⟶ 𝟭 D₀) (hη : ∀ a, W₀ (η.app a)) (ε : Q ⋙ ι ⟶ 𝟭 D) (hε : ∀ b, W (ε.app b)) :
    ∃ g : X₀ ⟶ X,
      QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
        (ObjectProperty.homMk g) ∧
      ∃ α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)),
        α.IsEquivalence := by
  obtain ⟨g, α, hα⟩ :=
    hL₀.exists_factorization_up_to_equivalence _ (isEquivalence_map_nerveMap_comp hL ι hι)
  exact ⟨g, isCategoricalEquivalence_of_natTrans hL₀ hL hQ η hη ε hε g α hα, α, hα⟩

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
    (((Functor.FullyFaithful.ofFullyFaithful ι).whiskeringRight D₀).preimage
      (Functor.whiskerLeft ι ε)) (fun a ↦ by simpa using hε (ι.obj a)) ε hε g α hα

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
    hL₀.exists_factorization_up_to_equivalence _ (isEquivalence_map_nerveMap_comp hL ι le_rfl)
  exact ⟨g, isCategoricalEquivalence_of_resolution hL₀ hL hQ ε hε g α hα, α, hα⟩

end Resolution

end SSet.IsLocalization
