/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
public import TauCeti.CategoryTheory.Sites.CofinalSmallCovers

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.ObjectProperty.LimitsClosure
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Small covers by a cover-dense subsite

Mathlib's comparison lemma for a dense subsite `G : C ⥤ D`, in the form
`CategoryTheory.Functor.isEquivalence_of_isOneHypercoverDense`, makes restriction along `G` an
equivalence of categories of sheaves with values in a category with `w`-small limits, such as
`Type w`, once `G` is `1`-hypercover dense for `w`. For a fully faithful `G` into a category with
pullbacks, Mathlib's `CategoryTheory.Functor.IsOneHypercoverDense.of_hasPullbacks` reduces this
to every object of `D` having a `w`-small covering family by objects in the image of `G`.

For large sites, such as schemes over a base, the covering families provided by cover-density
are indexed by large types. If `K` has cofinal `w`-small covers, they can be refined to `w`-small
ones: the members of a cofinal `w`-small family that factor through the image of `G` already
cover.

A subsite given by small covering families need not have finite limits. If the ambient site is
locally `w`-small and has finite limits, such a subsite can be replaced by its closure under finite
limits, which is still essentially `w`-small.

## Main declarations

* `CategoryTheory.Functor.IsCoverDense.exists_ofArrows_mem`: every object of `D` has a `w`-small
  covering family by objects in the image of `G`.
* `CategoryTheory.Functor.isCoverDense_of_exists_ofArrows_mem`: conversely, `G` is cover-dense if
  every object of `D` has a covering family by objects in the image of `G`.
* `CategoryTheory.Functor.isOneHypercoverDense_of_hasCofinalSmallCovers`: a fully faithful dense
  subsite of a site with pullbacks and cofinal `w`-small covers is `1`-hypercover dense for `w`.
* `CategoryTheory.Functor.exists_isOneHypercoverDense_ι`: a locally `w`-small site with finite
  limits whose objects have `w`-small covering families by objects in the image of a functor from an
  essentially `w`-small category has a `1`-hypercover dense, essentially `w`-small full subcategory
  with finite limits, preserved by the inclusion.
-/

public section

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- If `K` has cofinal `w`-small covers and `G` is cover-dense, every object `X` of `D` has a
`w`-small covering family of morphisms `G.obj (U i) ⟶ X`: the members of a cofinal `w`-small
family that factor through the image of `G` cover `X`. -/
theorem IsCoverDense.exists_ofArrows_mem [K.HasCofinalSmallCovers.{w}] [G.IsCoverDense K]
    (X : D) : ∃ (ι : Type w) (U : ι → C) (f : ∀ i, G.obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ K X := by
  obtain ⟨ι, Y, f, h⟩ := GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem.{w}
    (J := K) X
  let ι' := { i // Sieve.coverByImage G X (f i) }
  let s (i : ι') : Presieve.CoverByImageStructure G (f i) := i.property.some
  refine ⟨ι', fun i ↦ (s i).obj, fun i ↦ (s i).map,
    K.superset_covering ?_ (h _ (G.is_cover_of_isCoverDense K X))⟩
  rintro _ _ ⟨_, a, _, ⟨i⟩, rfl⟩
  rw [← (s i).fac, ← Category.assoc]
  exact (Sieve.ofArrows _ _).downward_closed (Sieve.ofArrows_mk _ _ i) _

/-- A functor `G : C ⥤ D` is cover-dense if every object of `D` has a covering family by objects in
the image of `G`. -/
theorem isCoverDense_of_exists_ofArrows_mem
    (hG : ∀ X : D, ∃ (ι : Type*) (U : ι → C) (f : ∀ i, G.obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ K X) : G.IsCoverDense K where
  is_cover X :=
    have ⟨_, _, f, hf⟩ := hG X
    K.superset_covering (Sieve.ofArrows_le_iff.2 fun i ↦ Presieve.in_coverByImage _ (f i)) hf

/-- **Dense subsites with cofinal small covers are `1`-hypercover dense.** If `G` is fully
faithful and makes `C` a dense subsite of `D`, `D` has pullbacks and `K` has cofinal `w`-small
covers, then `G` is `1`-hypercover dense for `w`. Mathlib's
`CategoryTheory.Functor.isEquivalence_of_isOneHypercoverDense` then makes restriction along `G`
an equivalence for sheaves with values in `Type w`. -/
theorem isOneHypercoverDense_of_hasCofinalSmallCovers [G.IsDenseSubsite J K] [HasPullbacks D]
    [G.Full] [G.Faithful] [K.HasCofinalSmallCovers.{w}] : G.IsOneHypercoverDense.{w} J K :=
  have := IsDenseSubsite.isCoverDense J K G
  .of_hasPullbacks (IsCoverDense.exists_ofArrows_mem.{w} G K)

/-- **Small dense subsites with finite limits.** Let `D` be locally `w`-small with finite limits,
and let `G : C ⥤ D` be a functor from an essentially `w`-small category such that every object of
`D` has a `w`-small covering family by objects in the image of `G`. Then `D` has an essentially
`w`-small full subcategory with finite limits, preserved by the inclusion into `D`, which is
cover-dense and, for the induced topology, `1`-hypercover dense for `w`. -/
theorem exists_isOneHypercoverDense_ι [EssentiallySmall.{w} C] [LocallySmall.{w} D]
    [HasFiniteLimits D]
    (hG : ∀ X : D, ∃ (ι : Type w) (U : ι → C) (f : ∀ i, G.obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ K X) :
    ∃ (Q : ObjectProperty D) (_ : EssentiallySmall.{w} Q.FullSubcategory)
      (_ : HasFiniteLimits Q.FullSubcategory) (_ : PreservesFiniteLimits Q.ι)
      (_ : Q.ι.IsCoverDense K),
      Q.ι.IsOneHypercoverDense.{w} (Q.ι.inducedTopology K) K := by
  -- The closure of the image of `G` under finite limits.
  let Q := (G.essImage ⊔ .singleton (⊤_ D)).limitClosure WalkingCospan
  have hle : G.essImage ⊔ .singleton (⊤_ D) ≤ Q := ObjectProperty.le_limitsClosure _ _
  have hcover (X : D) : ∃ (ι : Type w) (U : ι → Q.FullSubcategory) (f : ∀ i, Q.ι.obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ K X :=
    have ⟨ι, U, f, hf⟩ := hG X
    ⟨ι, fun i ↦ ⟨G.obj (U i), hle _ (.inl (G.obj_mem_essImage _))⟩, f, hf⟩
  have hdense : Q.ι.IsCoverDense K := isCoverDense_of_exists_ofArrows_mem _ _ hcover
  let T : Q.FullSubcategory := ⟨⊤_ D, hle _ (.inr (by simp))⟩
  have hT : IsTerminal T := .isTerminalOfObj Q.ι _ terminalIsTerminal
  have := hT.hasTerminal
  have : PreservesLimit (Functor.empty.{0} Q.FullSubcategory) Q.ι :=
    preservesTerminal_of_iso _ (Q.ι.mapIso (terminalIsTerminal.uniqueUpToIso hT))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal Q.ι
  exact ⟨Q, inferInstance, hasFiniteLimits_of_hasTerminal_and_pullbacks,
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks _, hdense,
    .of_hasPullbacks hcover⟩

end CategoryTheory.Functor
