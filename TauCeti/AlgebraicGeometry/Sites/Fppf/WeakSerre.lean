/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.InverseImage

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

Stacks, Lemma 59.100.5 verifies for these classes properties (1)–(5) of Cohomology on Sites,
Situation 21.30.1, and Lemma 21.30.2 then describes `A_X`. This file proves property (3) and
Lemma 21.30.2 (1) and (2). Properties (1) and (2), that `A'_X` is a weak Serre subcategory of the
abelian big étale sheaves and is stable under base change, only involve the big étale site and are
proved in `TauCeti/AlgebraicGeometry/Sites/Etale/BigComparison.lean`
(`AlgebraicGeometry.Scheme.isClosedUnderExtensions_essImage_piXPullback`,
`AlgebraicGeometry.Scheme.essImage_piXPullback_overMapPullback`). Properties (4) and (5) are not
covered.

The class `A'_X` consists of fppf sheaves
(`AlgebraicGeometry.Scheme.isSheaf_of_essImage_piXPullback`, Situation 21.30.1 (3), from Stacks,
Lemma 59.100.1). A big fppf sheaf lies in `A_X` exactly when its underlying big étale sheaf lies in
`A'_X` (`AlgebraicGeometry.Scheme.essImage_aXPullback_iff`, Lemma 21.30.2 (1)), as
`ε_* a_X⁻¹ F ≅ π_X⁻¹ F` (`AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback`) and the counit
`ε⁻¹ ε_* G ⟶ G` is an isomorphism. The class `A_X` is stable under base change along any morphism
`f : T ⟶ X` (`AlgebraicGeometry.Scheme.essImage_aXPullback_overMapPullback`, Lemma 21.30.2 (2)), by
the compatibility of `a` with base change.

## Main declarations

* `AlgebraicGeometry.Scheme.isSheaf_of_essImage_piXPullback`: sheaves in `A'_X` are fppf sheaves.
* `AlgebraicGeometry.Scheme.essImage_aXPullback_iff`: `G ∈ A_X ↔ ε_* G ∈ A'_X`.
* `AlgebraicGeometry.Scheme.essImage_aXPullback_overMapPullback`: stability of `A_X` under base
  change.

## References

* [Stacks Project, Lemma 59.100.5](https://stacks.math.columbia.edu/tag/0F0H).
* [Stacks Project, Section 21.30](https://stacks.math.columbia.edu/tag/0EZ1), *Comparing two
  topologies*, Situation 21.30.1 and Lemma 21.30.2.
-/

public section

universe v' u u'

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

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
underlying big étale sheaf is isomorphic to `π_X⁻¹ F'` for an étale sheaf `F'` on `X`. -/
theorem essImage_aXPullback_iff (G : Sheaf (fppfTopology.over X) A) :
    (aXPullback X A).essImage G ↔
      (piXPullback X A).essImage ((epsilonFppfEtalePushforward X A).obj G) := by
  -- `ε_* a_X⁻¹ F ≅ π_X⁻¹ F` (Stacks, Lemma 59.100.1); conversely a big fppf sheaf is the fppf
  -- sheafification of its underlying étale sheaf, while `a_X⁻¹ = ε⁻¹ ∘ π_X⁻¹`.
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

/- The exactness of `π_X` and the weak Serre property of `A'_X` apply to abelian sheaves with
coefficients in `AddCommGrpCat.{u + 1}`, the coefficients of big fppf cohomology. -/
example (X : Scheme.{u}) :
    PreservesFiniteLimits (piXPullback X AddCommGrpCat.{u + 1}) ∧
      PreservesFiniteColimits (piXPushforward X AddCommGrpCat.{u + 1}) ∧
      (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderKernels ∧
      (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderCokernels ∧
      (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderExtensions :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end AlgebraicGeometry.Scheme
