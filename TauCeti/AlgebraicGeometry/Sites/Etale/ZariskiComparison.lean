/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Etale.LocalIso
public import TauCeti.AlgebraicGeometry.Sites.TopologyComparison
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.LocalIso
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# When étale sheaves are Zariski sheaves

For a scheme `Y`, the open subschemes form a dense subsite of the small étale site exactly
when every étale map to `Y` is a local isomorphism. Indeed, a covering by open subschemes
of the base supplies a local section through each point, and conversely.

In particular, for complete coefficient categories, restriction to opens is an equivalence
for a normal integral scheme with separably closed function field and for each of its closed
subschemes. The equivalence is given by `Y.etaleToZariskiPushforward A`.
This lets one pass from étale sheaves on normal models and their closed fibres to sheaves
on the underlying topological spaces. We use Mathlib's comparison lemma for dense subsites.

## References

* R. Huber, *Étale cohomology of henselian rings and cohomology of abstract Riemann surfaces
  of fields*, Lemma 2.4.
-/

public section

open CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u v w

variable {X Y : Scheme.{u}}

/-- A sieve of opens covers for the Zariski topology exactly when its image generates a
covering sieve for the étale topology. -/
@[simp]
theorem functorPushforward_opensToEtale_mem_iff (Y : Scheme.{u}) {U : Y.Opens} (R : Sieve U) :
    R.functorPushforward Y.opensToEtale ∈ Y.smallEtaleTopology (Y.opensToEtale.obj U) ↔
      R ∈ Opens.grothendieckTopology Y U := by
  constructor
  · intro h x hx
    obtain ⟨W, g, w, ⟨V, a, b, ha, rfl⟩, hw⟩ :=
      (mem_smallEtaleTopology_iff _).mp h ⟨x, hx⟩
    refine ⟨V, a, ha, ?_⟩
    -- `rw` cannot match `Comma.comp_left` through `Y.Etale` and `MorphismProperty.Over`.
    -- The underlying scheme of `Y.opensToEtale.obj V` is `V.toScheme`, so `b.left w` lies in V.
    erw [MorphismProperty.Comma.comp_left, Hom.comp_apply, opensToEtale_map_left] at hw
    have he : (b.left w).val = x :=
      (Y.homOfLE_apply a.le (b.left w)).symm.trans (congrArg Subtype.val hw)
    exact he ▸ (b.left w).property
  · exact fun h ↦ smallNisnevichTopology_le_smallEtaleTopology Y _
      ((coverPreserving_opensToEtale Y).cover_preserve h)

/-- The sieve of arrows to an étale object that factor through opens of the base covers
precisely when the structure map is a local isomorphism. -/
@[simp]
theorem Etale.coverByImage_opensToEtale_mem_iff (V : Y.Etale) :
    Sieve.coverByImage Y.opensToEtale V ∈ Y.smallEtaleTopology V ↔ IsLocalIso V.hom := by
  rw [mem_smallEtaleTopology_iff, V.hom.isLocalIso_iff_exists_section]
  refine forall_congr' fun x ↦ ?_
  constructor
  · rintro ⟨W, g, w, ⟨⟨U, a, b, rfl⟩⟩, hw⟩
    -- As above, `erw` unfolds `Y.Etale` to match composition in `MorphismProperty.Over`.
    erw [MorphismProperty.Comma.comp_left, Hom.comp_apply] at hw
    exact ⟨U, b.left, MorphismProperty.Over.w b, a.left w, hw⟩
  · rintro ⟨U, s, hs, u, hu⟩
    let g : Y.opensToEtale.obj U ⟶ V := MorphismProperty.Over.homMk s hs
    exact ⟨_, g, u, Presieve.in_coverByImage _ g, hu⟩

/-- The Zariski site is a dense subsite of the small étale site exactly when all étale
schemes over the base are local isomorphisms. -/
theorem isDenseSubsite_opensToEtale_iff (Y : Scheme.{u}) :
    Y.opensToEtale.IsDenseSubsite (Opens.grothendieckTopology Y) Y.smallEtaleTopology ↔
      ∀ V : Y.Etale, IsLocalIso V.hom := by
  constructor
  · intro h V
    exact V.coverByImage_opensToEtale_mem_iff.mp (h.isCoverDense'.is_cover V)
  · intro h
    exact { isCoverDense' := ⟨fun V ↦ V.coverByImage_opensToEtale_mem_iff.mpr (h V)⟩
            functorPushforward_mem_iff := fun {U R} ↦ Y.functorPushforward_opensToEtale_mem_iff R }

/-- If all local rings of `Y` are strictly henselian, restriction to opens gives an equivalence
between étale and Zariski sheaves on `Y`. -/
theorem isEquivalence_etaleToZariskiPushforward_of_isStrictlyHenselianLocalRing
    (Y : Scheme.{u}) (A : Type v) [Category.{w} A]
    [∀ U, HasLimitsOfShape (StructuredArrow U Y.opensToEtale.op) A]
    (h : ∀ y : Y, TauCeti.IsStrictlyHenselianLocalRing (Y.presheaf.stalk y)) :
    (Y.etaleToZariskiPushforward A).IsEquivalence := by
  have := Y.isDenseSubsite_opensToEtale_iff.mpr fun V ↦
    V.hom.isLocalIso_of_etale_of_isStrictlyHenselianLocalRing fun z ↦ h (V.hom z)
  infer_instance

/-- **Étale–Zariski comparison for maps surjective on stalks.** If `X` is normal
integral with separably closed function field and `i : Y ⟶ X` is surjective on stalks,
restriction to opens is an equivalence for sheaves on `Y`. Take `i` to be the identity for
`X` itself, or a closed immersion for a closed subscheme. -/
theorem Hom.isEquivalence_etaleToZariskiPushforward_of_isSepClosed_functionField
    (i : Y ⟶ X) [SurjectiveOnStalks i] [IsNormalScheme X] [IsIntegral X]
    [IsSepClosed X.functionField] (A : Type v) [Category.{w} A]
    [∀ U, HasLimitsOfShape (StructuredArrow U Y.opensToEtale.op) A] :
    (Y.etaleToZariskiPushforward A).IsEquivalence := by
  exact Y.isEquivalence_etaleToZariskiPushforward_of_isStrictlyHenselianLocalRing A
    i.isStrictlyHenselianLocalRing_stalk_of_isSepClosed_functionField

end AlgebraicGeometry.Scheme
