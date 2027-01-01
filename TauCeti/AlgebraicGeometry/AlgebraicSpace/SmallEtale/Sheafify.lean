/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.LocallySmall
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.AffineSite
public import TauCeti.CategoryTheory.Sites.Pullback.OneHypercoverDense

-- The instances for `ModuleCat` and `Type u` are only used by the examples below.
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

/-!
# Sheafification and inverse images on the small étale site of an algebraic space

Let `F` be an algebraic space over `Scheme.{u}`. Its small étale site is a large category, but the
affine schemes étale over `F` form an essentially `u`-small dense subsite
(`TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.AffineSite`). Therefore presheaves on the
small étale site with values in `Type u`, `AddCommGrpCat.{u}`, `ModuleCat.{u} Λ` or
`CommRingCat.{u}` can be sheafified. Sheaves with values in a Grothendieck abelian category in which
presheaves on the affine étale site can be sheafified form a Grothendieck abelian category; in
particular there are enough injective abelian sheaves. These results and their proofs follow
Mathlib's for the small étale site of a scheme.

For the same reason, let `G` be a continuous functor from the small étale site of `F` to a locally
small site, and `A` a category with small limits and colimits such that presheaves on the target
with values in `A` can be sheafified. Then there is an inverse image functor along `G` on sheaves
with values in `A`, left adjoint to the direct image functor. It is left exact if `G` is
representably flat, small filtered colimits in `A` are exact and sheafification on the target is
left exact. For a morphism of algebraic spaces `F' ⟶ F`, the base change functor from the small
étale site of `F` to that of `F'` is such a functor `G`; the small étale sites are locally small by
`Spaces.AlgSpace.locallySmall_smallEtale`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.hasSheafify_smallEtaleTopology`: sheafification on the
  small étale site, for coefficients in which presheaves on the affine étale site can be sheafified,
  such as the concrete categories of `hasSheafify_smallEtaleAffineTopology`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.wEqualsLocallyBijective_smallEtaleTopology`: the
  morphisms inverted by sheafification are the locally bijective ones.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.isGrothendieckAbelian_sheaf_smallEtaleTopology`:
  sheaves on the small étale site form a Grothendieck abelian category, for coefficients in a
  Grothendieck abelian category in which presheaves on the affine étale site can be sheafified.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.isRightAdjoint_sheafPushforwardContinuous` and
  `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.preservesFiniteLimits_sheafPullback`: existence and
  left exactness of inverse images along a continuous functor from the small étale site.

## References

* `Mathlib/AlgebraicGeometry/Sites/AffineEtale.lean`, by Christian Merten and Joël Riou
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces.AlgSpace

universe u

variable (F : AlgSpace.{u})

/-- The small étale site of an algebraic space is locally small. -/
instance locallySmall_smallEtale : LocallySmall.{u} (SmallEtale F) :=
  locallySmall_of_faithful (MorphismProperty.Over.forget _ ⊤ F ⋙ Over.forget F)

/-! ### Sheafification -/

section Sheafify

variable {A : Type*} [Category* A] [HasLimitsOfSize.{u, u} A]

/-- Presheaves on the small étale site of `F` can be sheafified whenever presheaves on the affine
étale site can. -/
instance hasSheafify_smallEtaleTopology [HasSheafify (smallEtaleAffineTopology F) A] :
    HasSheafify (smallEtaleTopology F) A :=
  have : HasFiniteLimits A := hasFiniteLimits_of_hasLimitsOfSize.{u, u} A
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (smallEtaleAffineTopology F) (smallEtaleTopology F) (SmallEtaleAffine.toSmallEtale F)

/-- A morphism of presheaves on the small étale site of `F` becomes an isomorphism after
sheafification exactly when it is locally bijective, whenever this holds on the affine étale
site. -/
instance wEqualsLocallyBijective_smallEtaleTopology {FA : A → A → Type*} {CA : A → Type*}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
    [(smallEtaleAffineTopology F).WEqualsLocallyBijective A] :
    (smallEtaleTopology F).WEqualsLocallyBijective A :=
  .transport _ _ _ (Functor.IsDenseSubsite.coverPreserving (smallEtaleAffineTopology F) _
    (SmallEtaleAffine.toSmallEtale F))

end Sheafify

section Concrete

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (forget A)] [HasColimits A] [HasLimits A] [(forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (forget A)]

/-- Presheaves on the affine étale site of `F` can be sheafified, with values in a concrete category
whose forgetful functor preserves limits and filtered colimits and reflects isomorphisms. -/
instance hasSheafify_smallEtaleAffineTopology : HasSheafify (smallEtaleAffineTopology F) A :=
  hasSheafifyEssentiallySmallSite.{u} _ _

instance wEqualsLocallyBijective_smallEtaleAffineTopology :
    (smallEtaleAffineTopology F).WEqualsLocallyBijective A :=
  .ofEssentiallySmall (smallEtaleAffineTopology F)

end Concrete

section Abelian

variable {A : Type*} [Category* A] [Abelian A] [IsGrothendieckAbelian.{u} A]
  [HasSheafify (smallEtaleAffineTopology F) A]

instance isGrothendieckAbelian_sheaf_smallEtaleAffineTopology :
    IsGrothendieckAbelian.{u} (Sheaf (smallEtaleAffineTopology F) A) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall_of_hasSheafify _ _

/-- **Sheaves on the small étale site of an algebraic space form a Grothendieck abelian category**,
for coefficients in a Grothendieck abelian category in which presheaves on the affine étale site can
be sheafified. -/
instance isGrothendieckAbelian_sheaf_smallEtaleTopology :
    IsGrothendieckAbelian.{u} (Sheaf (smallEtaleTopology F) A) :=
  IsGrothendieckAbelian.of_equivalence (smallEtaleAffineSheafEquiv F A)

end Abelian

/-! ### Inverse images -/

section InverseImage

variable {F} {D : Type*} [Category* D] [LocallySmall.{u} D] (G : SmallEtale F ⥤ D)
  (A : Type*) [Category* A] (K : GrothendieckTopology D) [G.IsContinuous (smallEtaleTopology F) K]
  [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]

/-- **Existence of inverse images.** The direct image of sheaves along a continuous functor `G` from
the small étale site of `F` to a locally small site has a left adjoint, `G.sheafPullback`, if the
coefficient category `A` has small limits and colimits and presheaves on the target with values in
`A` can be sheafified. -/
instance isRightAdjoint_sheafPushforwardContinuous [HasWeakSheafify K A] :
    (G.sheafPushforwardContinuous A (smallEtaleTopology F) K).IsRightAdjoint :=
  Functor.isRightAdjoint_sheafPushforwardContinuous_of_isOneHypercoverDense.{u}
    (SmallEtaleAffine.toSmallEtale F) G A (smallEtaleAffineTopology F) (smallEtaleTopology F) K

/-- **Left exactness of inverse images.** The inverse image of sheaves along a continuous and
representably flat functor from the small étale site of `F` to a locally small site preserves finite
limits, if the coefficient category `A` has small limits and colimits and exact small filtered
colimits, and presheaves on the target with values in `A` have a left exact sheafification. -/
instance preservesFiniteLimits_sheafPullback [RepresentablyFlat G] [AB5OfSize.{u, u} A]
    [HasSheafify K A] :
    PreservesFiniteLimits (G.sheafPullback A (smallEtaleTopology F) K) :=
  Functor.preservesFiniteLimits_sheafPullback_of_exists_ofArrows_mem.{u}
    (SmallEtaleAffine.toSmallEtale F) G A (smallEtaleTopology F) K
    SmallEtaleAffine.exists_ofArrows_mem_smallEtaleTopology

end InverseImage

/-! ### Coefficient categories -/

section Coefficients

/- The structure sheaf takes values in commutative rings. -/
example : HasSheafify (smallEtaleTopology F) CommRingCat.{u} := inferInstance

example : HasSheafify (smallEtaleTopology F) (Type u) := inferInstance

/- Modules over a fixed ring form a category of coefficients with enough injective sheaves. -/
example (Λ : Type u) [Ring Λ] :
    IsGrothendieckAbelian.{u} (Sheaf (smallEtaleTopology F) (ModuleCat.{u} Λ)) := inferInstance

example : EnoughInjectives (Sheaf (smallEtaleTopology F) AddCommGrpCat.{u}) := inferInstance

/- Inverse images of sheaves of sets between small étale sites, for instance along a base change
functor, exist and preserve finite limits. -/
example {F' : AlgSpace.{u}} (G : SmallEtale F ⥤ SmallEtale F')
    [G.IsContinuous (smallEtaleTopology F) (smallEtaleTopology F')] [PreservesFiniteLimits G] :
    PreservesFiniteLimits
      (G.sheafPullback (Type u) (smallEtaleTopology F) (smallEtaleTopology F')) :=
  have := flat_of_preservesFiniteLimits G
  inferInstance

end Coefficients

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
