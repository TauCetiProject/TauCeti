/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.InverseImage
public import TauCeti.CategoryTheory.Adjunction.WeakSerre

/-!
# The sheaves pulled back from the small étale site

Let `X` be a scheme, `π_X : (Sch/X)_ét → X_ét` the comparison of the big and the small étale sites,
`ε : (Sch/X)_fppf → (Sch/X)_ét` the comparison of the big fppf and the big étale sites, and
`a_X = π_X ∘ ε`. Stacks compares étale and fppf cohomology (Stacks, Lemmas 59.100.5–59.100.7)
through two classes of sheaves:

* `A'_X`, the big étale sheaves of the form `π_X⁻¹ F` for an étale sheaf `F` on `X`, the essential
  image of `AlgebraicGeometry.Scheme.piXPullback X A`;
* `A_X`, the big fppf sheaves of the form `a_X⁻¹ F`, the essential image of
  `AlgebraicGeometry.Scheme.aXPullback X A`.

This file proves the properties of these classes that Stacks, Lemma 59.100.5 verifies for
Cohomology on Sites, Situation 21.30.1, and Lemma 21.30.2.

Both functors of `π_X` are exact, as used in the proof of Stacks, Lemma 59.99.4: the inverse
image `π_X⁻¹` preserves finite limits (`AlgebraicGeometry.Scheme.preservesFiniteLimits_piXPullback`)
and the direct image `π_{X,*}` preserves finite colimits
(`AlgebraicGeometry.Scheme.preservesFiniteColimits_piXPushforward`), in
`TauCeti/AlgebraicGeometry/Sites/Etale/BigComparison.lean`. As `π_X⁻¹` is moreover fully faithful,
`A'_X` is a weak Serre subcategory of the abelian big étale sheaves: it is closed under kernels,
cokernels and extensions (`AlgebraicGeometry.Scheme.isClosedUnderExtensions_essImage_piXPullback`).

The class `A'_X` consists of fppf sheaves
(`AlgebraicGeometry.Scheme.isSheaf_of_essImage_piXPullback`, Situation 21.30.1 (3), from Stacks,
Lemma 59.100.1). A big fppf sheaf lies in `A_X` exactly when its underlying big étale sheaf lies in
`A'_X` (`AlgebraicGeometry.Scheme.essImage_aXPullback_iff`, Lemma 21.30.2 (1)), as
`ε_* a_X⁻¹ F ≅ π_X⁻¹ F` (`AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback`) and the counit
`ε⁻¹ ε_* G ⟶ G` is an isomorphism. Both classes are stable under base change along any morphism
`f : T ⟶ X` (`AlgebraicGeometry.Scheme.essImage_piXPullback_overMapPullback` and
`AlgebraicGeometry.Scheme.essImage_aXPullback_overMapPullback`; Situation 21.30.1 (2) and
Lemma 21.30.2 (2)), by the compatibility of `π` and `a` with base change.

## Main declarations

* `AlgebraicGeometry.Scheme.isClosedUnderExtensions_essImage_piXPullback`: with Mathlib's closure of
  the essential image under the finite limits and colimits `π_X⁻¹` preserves, `A'_X` is a weak
  Serre subcategory.
* `AlgebraicGeometry.Scheme.isSheaf_of_essImage_piXPullback`: sheaves in `A'_X` are fppf sheaves.
* `AlgebraicGeometry.Scheme.essImage_aXPullback_iff`: `G ∈ A_X ↔ ε_* G ∈ A'_X`.
* `AlgebraicGeometry.Scheme.essImage_piXPullback_overMapPullback`,
  `AlgebraicGeometry.Scheme.essImage_aXPullback_overMapPullback`: stability under base change.

## References

* [Stacks Project, Lemma 59.99.4](https://stacks.math.columbia.edu/tag/0DDI).
* [Stacks Project, Lemma 59.100.5](https://stacks.math.columbia.edu/tag/0F0H).
* [Stacks Project, Section 21.30](https://stacks.math.columbia.edu/tag/0EZ1), *Comparing two
  topologies*, Situation 21.30.1 and Lemma 21.30.2.
-/

public section

universe v' u u'

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

/-! ### The class `A'_X` of sheaves `π_X⁻¹ F` -/

section PiX

variable (X : Scheme.{u}) (A : Type u') [Category.{v'} A] [Abelian A]
  [HasSheafify (smallEtaleTopology X) A] [HasSheafify (etaleTopology.over X) A]
  [HasColimitsOfSize.{u, u + 1} A] [AB5OfSize.{u, u + 1} A]
  [∀ F : X.Etaleᵒᵖ ⥤ A, (Etale.forget X).op.HasPointwiseRightKanExtension F]
  [(piXPushforward X A).IsRightAdjoint]

/- The inverse image `π_X⁻¹` is fully faithful (`fullyFaithfulPiXPullback`) and exact, so its
essential image `A'_X` is closed under kernels and cokernels, by
`CategoryTheory.Functor.isClosedUnderKernels_essImage` and
`CategoryTheory.Functor.isClosedUnderCokernels_essImage`. -/
example : (piXPullback X A).essImage.IsClosedUnderKernels ∧
    (piXPullback X A).essImage.IsClosedUnderCokernels :=
  ⟨inferInstance, inferInstance⟩

/-- **The sheaves `π_X⁻¹ F` are closed under extensions** (Stacks, Lemma 59.100.5): an extension of
`π_X⁻¹ F'` by `π_X⁻¹ F` on the big étale site of `X` is the inverse image of its restriction to the
small étale site. Together with the closure under kernels and cokernels, the essential image `A'_X`
of `π_X⁻¹` is a weak Serre subcategory of the abelian big étale sheaves. -/
instance isClosedUnderExtensions_essImage_piXPullback :
    (piXPullback X A).essImage.IsClosedUnderExtensions :=
  (piXAdjunction X A).isClosedUnderExtensions_essImage

end PiX

/-! ### Sheaves in `A'_X` are fppf sheaves -/

section Sheaf

variable {X : Scheme.{u}} {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
  [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory A FA]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
  [∀ T : Scheme.{u}, (piXPushforward T A).IsRightAdjoint]
  [∀ {T : Scheme.{u}} (f : T ⟶ X), (f.smallEtalePushforward A).IsRightAdjoint]
  [∀ (T : Scheme.{u}) (G : T.Etaleᵒᵖ ⥤ A), (Etale.forget T).op.HasPointwiseRightKanExtension G]
  [∀ T : Scheme.{u}, (smallEtaleTopology T).HasSheafCompose (CategoryTheory.forget A)]
  [(etaleTopology.over X).HasSheafCompose (CategoryTheory.forget A)]
  [ReflectsLimitsOfSize.{u, u + 1} (CategoryTheory.forget A)]

include FA CA

/-- **Sheaves in `A'_X` are fppf sheaves** (Cohomology on Sites, Situation 21.30.1 (3), by Stacks,
Lemma 59.100.1): a big étale sheaf isomorphic to `π_X⁻¹ F` is a sheaf for the big fppf topology. -/
theorem isSheaf_of_essImage_piXPullback {G : Sheaf (etaleTopology.over X) A}
    (hG : (piXPullback X A).essImage G) : Presheaf.IsSheaf (fppfTopology.over X) G.obj := by
  obtain ⟨F, ⟨e⟩⟩ := hG
  exact (Presheaf.isSheaf_of_iso_iff ((sheafToPresheaf _ A).mapIso e)).1
    (F.isSheaf_piXPullback_of_le fppfTopology_le_fpqcTopology)

variable [(aXPushforward X A).IsRightAdjoint] [HasWeakSheafify (fppfTopology.over X) A]

/-- **The class `A_X` of sheaves `a_X⁻¹ F` through `ε_*`** (Cohomology on Sites, Lemma 21.30.2 (1)).
A big fppf sheaf is isomorphic to `a_X⁻¹ F` for an étale sheaf `F` on `X` exactly when its
underlying big étale sheaf is isomorphic to `π_X⁻¹ F'` for an étale sheaf `F'` on `X`. Indeed
`ε_* a_X⁻¹ F ≅ π_X⁻¹ F` (Stacks, Lemma 59.100.1), and conversely a big fppf sheaf is the fppf
sheafification of its underlying étale sheaf, while `a_X⁻¹ = ε⁻¹ ∘ π_X⁻¹`. -/
theorem essImage_aXPullback_iff (G : Sheaf (fppfTopology.over X) A) :
    (aXPullback X A).essImage G ↔
      (piXPullback X A).essImage ((epsilonFppfEtalePushforward X A).obj G) := by
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    exact ⟨F, ⟨asIso (piXPullbackToAXPullback A F) ≪≫
      (epsilonFppfEtalePushforward X A).mapIso e⟩⟩
  · rintro ⟨F, ⟨e⟩⟩
    exact ⟨F, ⟨(aXPullbackIsoComp X A).app F ≪≫ (epsilonFppfEtalePullback X A).mapIso e ≪≫
      asIso ((epsilonFppfEtaleAdjunction X A).counit.app G)⟩⟩

end Sheaf

/-! ### Stability under base change -/

section BaseChange

variable {X T : Scheme.{u}} (f : T ⟶ X) (A : Type u') [Category.{v'} A]

/-- **`A'_X` is stable under base change** (Cohomology on Sites, Situation 21.30.1 (2)). For
`f : T ⟶ X`, the restriction along `f` of a big étale sheaf `π_X⁻¹ F` on `X`-schemes is
`π_T⁻¹ (f⁻¹ F)` on `T`-schemes. -/
theorem essImage_piXPullback_overMapPullback [(piXPushforward X A).IsRightAdjoint]
    [(piXPushforward T A).IsRightAdjoint] [(f.smallEtalePushforward A).IsRightAdjoint]
    {G : Sheaf (etaleTopology.over X) A} (hG : (piXPullback X A).essImage G) :
    (piXPullback T A).essImage ((etaleTopology.overMapPullback A f).obj G) := by
  obtain ⟨F, ⟨e⟩⟩ := hG
  exact ⟨(f.smallEtalePullback A).obj F, ⟨(piXPullbackBaseChangeIso A f).app F ≪≫
    (etaleTopology.overMapPullback A f).mapIso e⟩⟩

/-- **`A_X` is stable under base change** (Cohomology on Sites, Lemma 21.30.2 (2)). For
`f : T ⟶ X`, the restriction along `f` of a big fppf sheaf `a_X⁻¹ F` on `X`-schemes is
`a_T⁻¹ (f⁻¹ F)` on `T`-schemes. -/
theorem essImage_aXPullback_overMapPullback [(aXPushforward X A).IsRightAdjoint]
    [(aXPushforward T A).IsRightAdjoint] [(f.smallEtalePushforward A).IsRightAdjoint]
    {G : Sheaf (fppfTopology.over X) A} (hG : (aXPullback X A).essImage G) :
    (aXPullback T A).essImage ((fppfTopology.overMapPullback A f).obj G) := by
  obtain ⟨F, ⟨e⟩⟩ := hG
  exact ⟨(f.smallEtalePullback A).obj F, ⟨(aXPullbackBaseChangeIso A f).app F ≪≫
    (fppfTopology.overMapPullback A f).mapIso e⟩⟩

end BaseChange

/- The results apply to abelian sheaves with coefficients in `AddCommGrpCat.{u + 1}`, the
coefficients of big fppf cohomology. -/
example (X : Scheme.{u}) :
    PreservesFiniteLimits (piXPullback X AddCommGrpCat.{u + 1}) ∧
      PreservesFiniteColimits (piXPushforward X AddCommGrpCat.{u + 1}) ∧
      (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderKernels ∧
      (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderCokernels ∧
      (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderExtensions :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end AlgebraicGeometry.Scheme
