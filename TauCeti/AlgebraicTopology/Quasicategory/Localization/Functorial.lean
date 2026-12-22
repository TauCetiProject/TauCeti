/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Existence

/-!
# Functorial localizations of simplicial sets

For a simplicial set `C` and a set `W` of its edges, `SSet.localization C W` is a quasicategory with
a map `SSet.localization.ι W` from `C` that is a localization at `W`. It is the functorial inner
fibrant replacement of the simplicial set obtained from `C` by attaching a coherent isomorphism
along every edge of `W`.

Localizations at `W` are unique only up to a categorical equivalence, so a choice of one for every
pair `(C, W)` need not be compatible with maps. This choice is strictly functorial: a map `C ⟶ D`
sending `W` into a set `V` of edges of `D` induces a map `C.localization W ⟶ D.localization V` that
commutes with the maps from `C` and `D`, and these induced maps preserve identities and composites.
Consequently a diagram of simplicial sets with compatible sets of marked edges can be localized
objectwise to a diagram of quasicategories.

## Main declarations

* `SSet.localization C W`, `SSet.localization.ι W`: the localization of `C` at `W`, and the map to
  it from `C`; `SSet.localization.isLocalization_ι` is its universal property.
* `SSet.localization.map`: the induced maps, with `SSet.localization.map_id` and
  `SSet.localization.map_comp`.
* `SSet.localization.exists_extension_iff`: a map from `C` to a quasicategory extends strictly to
  the localization exactly when it sends `W` to equivalences.
* `SSet.localization.isCategoricalEquivalence_map_iff`: the map induced by `f : C ⟶ D` is a
  categorical equivalence exactly when the composite `C ⟶ D ⟶ D.localization V` is a localization
  at `W`.
* `SSet.localization.isCategoricalEquivalence_ι_iff`: for a quasicategory `C`, the map to the
  localization is a categorical equivalence exactly when `W` consists of equivalences, for instance
  when `W` is empty.
* `SSet.localizationDiagram`, `SSet.localizationDiagramι`: the objectwise localization of a diagram
  of simplicial sets, and the natural transformation to it.

## References

* R. Haugseng, [*Introduction to ∞-Categories*]
  (https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Haugseng-intro.pdf),
  Proposition 6.5.3 and Corollary 6.5.4.
* J. Lurie, *Higher Algebra*, Definition 1.3.4.1 and Remark 1.3.4.2.
-/

public section

universe v w u

open CategoryTheory Limits Simplicial

namespace SSet

variable {C D E : SSet.{u}}

/-- The localization of a simplicial set `C` at a set `W` of its edges, as a quasicategory
depending functorially on the pair `(C, W)`. -/
noncomputable def localization (C : SSet.{u}) (W : Set (C _⦋1⦌)) : SSet.{u} :=
  innerFibrantReplacement.obj (C.equivalenceAttachment W)

namespace localization

variable (W : Set (C _⦋1⦌))

instance : Quasicategory (C.localization W) :=
  inferInstanceAs (Quasicategory (innerFibrantReplacement.obj _))

/-- The map from a simplicial set to its localization at `W`. -/
noncomputable def ι : C ⟶ C.localization W :=
  equivalenceAttachment.ι W ≫ innerFibrantReplacementι.app _

instance : Mono (ι W) :=
  inferInstanceAs (Mono (equivalenceAttachment.ι W ≫ innerFibrantReplacementι.app _))

/-- **The map `C ⟶ C.localization W` is a localization at `W`.** -/
theorem isLocalization_ι : IsLocalization (ι W) W :=
  (equivalenceAttachment.isLocalization_ι W).comp_innerAnodyneExtensions
    (innerAnodyneExtensions_innerFibrantReplacementι_app _)

section Map

variable {W} {V : Set (D _⦋1⦌)} {U : Set (E _⦋1⦌)}

/-- A map of simplicial sets sending the marked edges to marked edges induces a map of
localizations. -/
noncomputable def map (f : C ⟶ D) (hf : ∀ w ∈ W, f.app _ w ∈ V) :
    C.localization W ⟶ D.localization V :=
  innerFibrantReplacement.map (equivalenceAttachment.map W f fun w ↦ hf w w.property)

/-- The induced map of localizations commutes with the maps from the original simplicial sets. -/
@[reassoc (attr := simp)]
lemma ι_map (f : C ⟶ D) (hf : ∀ w ∈ W, f.app _ w ∈ V) : ι W ≫ map f hf = f ≫ ι V := by
  let g := equivalenceAttachment.map W f fun w ↦ hf w w.property
  -- This is the statement with the definitions of `localization`, `ι` and `map` unfolded.
  have h : (equivalenceAttachment.ι W ≫ innerFibrantReplacementι.app _) ≫
      innerFibrantReplacement.map g =
        f ≫ equivalenceAttachment.ι V ≫ innerFibrantReplacementι.app _ := by
    rw [Category.assoc, ← innerFibrantReplacementι.naturality, Functor.id_map,
      equivalenceAttachment.ι_map_assoc]
  exact h

variable (W) in
/-- The identity induces the identity of the localization. -/
@[simp]
lemma map_id : map (V := W) (𝟙 C) (fun _ hw ↦ hw) = 𝟙 (C.localization W) :=
  (congrArg innerFibrantReplacement.map (equivalenceAttachment.map_id W)).trans
    (innerFibrantReplacement.map_id _)

/-- The map of localizations induced by a composite is the composite of the induced maps. -/
@[reassoc]
lemma map_comp (f : C ⟶ D) (g : D ⟶ E) (hf : ∀ w ∈ W, f.app _ w ∈ V)
    (hg : ∀ v ∈ V, g.app _ v ∈ U) :
    map (f ≫ g) (fun w hw ↦ hg _ (hf w hw)) = map f hf ≫ map g hg :=
  (congrArg innerFibrantReplacement.map (equivalenceAttachment.map_comp W f g
    (fun w ↦ hf w w.property) fun v ↦ hg v v.property)).trans
      (innerFibrantReplacement.map_comp _ _)

/-- The map of localizations induced by `f : C ⟶ D` is a categorical equivalence exactly when the
composite of `f` with the localization of `D` at `V` is a localization of `C` at `W`. -/
theorem isCategoricalEquivalence_map_iff (f : C ⟶ D) (hf : ∀ w ∈ W, f.app _ w ∈ V) :
    QCat.IsCategoricalEquivalence (X := ⟨C.localization W, inferInstance⟩)
      (Y := ⟨D.localization V, inferInstance⟩) (ObjectProperty.homMk (map f hf)) ↔
    IsLocalization (f ≫ ι V) W := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isLocalization_ι W).isCategoricalEquivalence_of_comp_eq h
    (ι_map f hf)⟩
  rw [← ι_map f hf]
  exact (IsLocalization.comp_iff h).2 (isLocalization_ι W)

end Map

/-- A map from `C` to a quasicategory extends to the localization of `C` at `W` if and only if it
sends every edge of `W` to an equivalence. The extension is strict, not only up to equivalence. -/
theorem exists_extension_iff [Quasicategory E] (f : C ⟶ E) :
    (∃ g : C.localization W ⟶ E, ι W ≫ g = f) ↔
      ∀ w ∈ W, ((Edge.mk' w).map f).IsEquivalence := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    exact isEquivalence_map_comp W (isLocalization_ι W).isIso_homotopyCategoryHomMk_map g
  · obtain ⟨g, rfl⟩ := (equivalenceAttachment.exists_extension_iff W f).2 fun w ↦ by
      simpa only [Edge.map_edge, Edge.mk'_edge] using
        (Edge.isEquivalence_mk'_edge_iff _).2 (h w w.property)
    have : HasLiftingProperty (innerFibrantReplacementι.app (C.equivalenceAttachment W))
        (terminal.from E) :=
      innerAnodyneExtensions_innerFibrantReplacementι_app _ _
        (mem_innerFibrations (terminal.from E))
    have sq : CommSq g (innerFibrantReplacementι.app (C.equivalenceAttachment W))
        (terminal.from E) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, (Category.assoc _ _ _).trans (congrArg _ sq.fac_left)⟩

/-- Every localization `f : C ⟶ D` at `W` with a quasicategory as target factors strictly as the
map to `C.localization W` followed by a categorical equivalence. -/
theorem exists_isCategoricalEquivalence_ι_comp_eq [Quasicategory D] {f : C ⟶ D}
    (hf : IsLocalization f W) :
    ∃ g : C.localization W ⟶ D, ι W ≫ g = f ∧
      QCat.IsCategoricalEquivalence (X := ⟨C.localization W, inferInstance⟩)
        (Y := ⟨D, inferInstance⟩) (ObjectProperty.homMk g) := by
  obtain ⟨g, hg⟩ := (exists_extension_iff W f).2 hf.isEquivalence_map
  exact ⟨g, hg, (isLocalization_ι W).isCategoricalEquivalence_of_comp_eq hf hg⟩

/-- For a quasicategory `C`, the map from `C` to its localization at `W` is a categorical
equivalence exactly when every edge of `W` is an equivalence. -/
theorem isCategoricalEquivalence_ι_iff [Quasicategory C] :
    QCat.IsCategoricalEquivalence (X := ⟨C, inferInstance⟩)
      (Y := ⟨C.localization W, inferInstance⟩) (ObjectProperty.homMk (ι W)) ↔
    ∀ w ∈ W, (Edge.mk' w).IsEquivalence := by
  refine ⟨fun h w hw ↦ (h.isEquivalence_map_iff _).1 ((isLocalization_ι W).isEquivalence_map w hw),
    fun h ↦ ?_⟩
  exact (isLocalization_id W fun w hw ↦ (h w hw).isIso_homotopyCategoryHomMk)
    |>.isCategoricalEquivalence_of_comp_eq (isLocalization_ι W) (Category.id_comp _)

variable (C) in
/-- For a quasicategory `C`, the map from `C` to its localization at the empty set of edges is a
categorical equivalence. -/
theorem isCategoricalEquivalence_ι_empty [Quasicategory C] :
    QCat.IsCategoricalEquivalence (X := ⟨C, inferInstance⟩)
      (Y := ⟨C.localization ∅, inferInstance⟩) (ObjectProperty.homMk (ι ∅)) :=
  (isCategoricalEquivalence_ι_iff ∅).2 (by simp)

end localization

section Diagram

variable {B : Type w} [Category.{v} B] (Φ : B ⥤ SSet.{u}) (M : ∀ b, Set ((Φ.obj b) _⦋1⦌))
  (hM : ∀ ⦃b b' : B⦄ (k : b ⟶ b'), ∀ e ∈ M b, (Φ.map k).app _ e ∈ M b')

/-- The objectwise localization of a diagram `Φ` of simplicial sets at sets `M b` of edges of
`Φ.obj b` that the maps of the diagram preserve. Its values are quasicategories. -/
@[expose, simps]
noncomputable def localizationDiagram : B ⥤ SSet.{u} where
  obj b := (Φ.obj b).localization (M b)
  map k := localization.map (Φ.map k) (hM k)
  map_id b := by simp
  map_comp k l := by
    simp only [Φ.map_comp]
    exact localization.map_comp _ _ (hM k) (hM l)

instance (b : B) : Quasicategory ((localizationDiagram Φ M hM).obj b) :=
  inferInstanceAs (Quasicategory ((Φ.obj b).localization (M b)))

/-- The natural transformation from a diagram of simplicial sets to its objectwise localization. -/
@[expose, simps]
noncomputable def localizationDiagramι : Φ ⟶ localizationDiagram Φ M hM where
  app b := localization.ι (M b)
  naturality _ _ k := (localization.ι_map (Φ.map k) (hM k)).symm

/-- Each component of the natural transformation from a diagram to its objectwise localization is a
localization at the marked edges. -/
theorem isLocalization_localizationDiagramι_app (b : B) :
    IsLocalization ((localizationDiagramι Φ M hM).app b) (M b) :=
  localization.isLocalization_ι (M b)

end Diagram

end SSet
