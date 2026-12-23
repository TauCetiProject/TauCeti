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
* `SSet.localization.isCategoricalEquivalence_map_iff`: the map induced by `f : C ⟶ D` is a
  categorical equivalence exactly when the composite `C ⟶ D ⟶ D.localization V` is a localization
  at `W`.
* `CategoryTheory.Functor.localizationDiagram`, `CategoryTheory.Functor.localizationDiagramι`: the
  objectwise localization of a diagram of simplicial sets, and the natural transformation to it.

The map `SSet.localization.ι W` is a monomorphism, so the results on monomorphic localizations in
`TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness` apply to it. A map from `C` to a
quasicategory extends strictly to `C.localization W` exactly when it sends `W` to equivalences
(`SSet.IsLocalization.exists_extension_iff`), and every other localization of `C` at `W` with a
quasicategory as target factors strictly through `SSet.localization.ι W`
(`SSet.IsLocalization.exists_isCategoricalEquivalence_comp_eq`).

## References

* R. Haugseng, [*Introduction to ∞-Categories*]
  (https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Haugseng-intro.pdf),
  Proposition 6.5.3 and Corollary 6.5.4.
* J. Lurie, *Higher Algebra*, Definition 1.3.4.1 and Remark 1.3.4.2.
-/

public section

universe v w u

open CategoryTheory Simplicial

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

/-- The inner fibrant replacement map from the simplicial set obtained from `C` by attaching a
coherent isomorphism along every edge of `W` to the localization of `C` at `W`. -/
private noncomputable def attachmentι : C.equivalenceAttachment W ⟶ C.localization W :=
  innerFibrantReplacementι.app _

private lemma innerAnodyneExtensions_attachmentι : innerAnodyneExtensions (attachmentι W) :=
  innerAnodyneExtensions_innerFibrantReplacementι_app _

private instance : Mono (attachmentι W) :=
  inferInstanceAs (Mono (innerFibrantReplacementι.app _))

/-- The map from a simplicial set to its localization at `W`. -/
noncomputable def ι : C ⟶ C.localization W :=
  equivalenceAttachment.ι W ≫ attachmentι W

private lemma ι_eq : ι W = equivalenceAttachment.ι W ≫ attachmentι W := rfl

instance : Mono (ι W) := by
  rw [ι_eq]
  infer_instance

/-- **The map `C ⟶ C.localization W` is a localization at `W`.** -/
theorem isLocalization_ι : IsLocalization (ι W) W :=
  (equivalenceAttachment.isLocalization_ι W).comp_innerAnodyneExtensions
    (innerAnodyneExtensions_attachmentι W)

section Map

variable {W} {V : Set (D _⦋1⦌)} {U : Set (E _⦋1⦌)}

/-- A map of simplicial sets sending the marked edges to marked edges induces a map of
localizations. -/
noncomputable def map (f : C ⟶ D) (hf : ∀ w ∈ W, f.app _ w ∈ V) :
    C.localization W ⟶ D.localization V :=
  innerFibrantReplacement.map (equivalenceAttachment.map W f fun w ↦ hf w w.property)

private lemma attachmentι_map (f : C ⟶ D) (hf : ∀ w ∈ W, f.app _ w ∈ V) :
    attachmentι W ≫ map f hf =
      equivalenceAttachment.map W f (fun w ↦ hf w w.property) ≫ attachmentι V :=
  (innerFibrantReplacementι.naturality _).symm

/-- The induced map of localizations commutes with the maps from the original simplicial sets. -/
@[reassoc (attr := simp)]
lemma ι_map (f : C ⟶ D) (hf : ∀ w ∈ W, f.app _ w ∈ V) : ι W ≫ map f hf = f ≫ ι V := by
  rw [ι_eq, ι_eq, Category.assoc, attachmentι_map, equivalenceAttachment.ι_map_assoc]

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
  rw [← ι_map f hf]
  exact (isLocalization_ι W).isCategoricalEquivalence_iff_isLocalization_comp _

end Map

end localization

end SSet

namespace CategoryTheory.Functor

open SSet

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

instance (b : B) : Quasicategory ((Φ.localizationDiagram M hM).obj b) :=
  inferInstanceAs (Quasicategory ((Φ.obj b).localization (M b)))

/-- The natural transformation from a diagram of simplicial sets to its objectwise localization. Its
component at `b` is `localization.ι (M b)`, a localization at `M b` by
`localization.isLocalization_ι`. -/
@[expose, simps]
noncomputable def localizationDiagramι : Φ ⟶ Φ.localizationDiagram M hM where
  app b := localization.ι (M b)
  naturality _ _ k := (localization.ι_map (Φ.map k) (hM k)).symm

end CategoryTheory.Functor
