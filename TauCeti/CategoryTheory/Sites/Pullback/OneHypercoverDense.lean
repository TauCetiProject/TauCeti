/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
public import Mathlib.CategoryTheory.Sites.Pullback

import TauCeti.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
import TauCeti.CategoryTheory.Sites.Pullback
import TauCeti.CategoryTheory.Sites.Pullback.RepresentablyFlat

/-!
# Inverse images of sheaves on sites with an essentially small dense subsite

Let `G : (C, J) ⥤ (D, K)` be a continuous functor between sites. The inverse image of sheaves along
`G` is computed by colimits indexed by comma categories of `C`, which need not exist when `C` is
large. They can be replaced by small ones if `(C, J)` has a dense subsite `H : (C₀, J₀) ⥤ (C, J)`
with `C₀` essentially `w`-small, for which every object of `C` has a `w`-small `1`-hypercover by
objects of `C₀` (`CategoryTheory.Functor.IsOneHypercoverDense.{w}`). An example is the small étale
site of a scheme or of an algebraic space, with `C₀` the affine schemes étale over it. The inverse
image then exists if `D` is locally `w`-small, the coefficient category has `w`-small limits and
colimits, and presheaves on `D` can be sheafified.

If `C` is locally `w`-small and has finite limits, the inverse image is left exact when `G` is
representably flat, that is, when `G` preserves finite limits. This needs in addition that `w`-small
filtered colimits of coefficients are exact and that sheafification on `D` is left exact. Here it is
enough that every object of `C` has a `w`-small covering by objects of `C₀`. The category `C₀` may
not have finite limits, so the proof replaces it by the closure of its image under finite limits in
`C`, which is still essentially small (`CategoryTheory.Functor.exists_isOneHypercoverDense_ι`).

## Main declarations

* `CategoryTheory.Functor.isRightAdjoint_sheafPushforwardContinuous_of_isOneHypercoverDense`:
  existence of the inverse image.
* `CategoryTheory.Functor.preservesFiniteLimits_sheafPullback_of_exists_ofArrows_mem`: its left
  exactness.
-/

public section

universe w

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C₀ C D : Type*} [Category* C₀] [Category* C] [Category* D]
  (H : C₀ ⥤ C) (G : C ⥤ D) (A : Type*) [Category* A]
  (J₀ : GrothendieckTopology C₀) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [EssentiallySmall.{w} C₀] [LocallySmall.{w} D] [G.IsContinuous J K]

/-- **Existence of inverse images.** Let `G` be a continuous functor to a locally small site from
a site with an essentially small dense subsite `H`, for which every object has a small
`1`-hypercover by objects of the subsite. If `A` has small limits and colimits and presheaves on the
target with values in `A` can be sheafified, then the direct image of sheaves along `G` has a left
adjoint. -/
theorem isRightAdjoint_sheafPushforwardContinuous_of_isOneHypercoverDense
    [H.IsDenseSubsite J₀ J] [H.IsOneHypercoverDense.{w} J₀ J]
    [HasLimitsOfSize.{w, w} A] [HasColimitsOfSize.{w, w} A] [HasWeakSheafify K A] :
    (G.sheafPushforwardContinuous A J K).IsRightAdjoint :=
  have := isEquivalence_of_isOneHypercoverDense.{w} H J₀ J A
  have := isContinuous_comp H G J₀ J K
  have := isRightAdjoint_sheafPushforwardContinuous_of_essentiallySmall.{w} (H ⋙ G) A J₀ K
  isRightAdjoint_sheafPushforwardContinuous_of_isEquivalence G A J K J₀ H

/-- **Left exactness of inverse images.** Let `G` be a continuous and representably flat functor
between locally small sites, whose source `C` has finite limits. Suppose that every object of `C`
has a small covering by objects in the image of a functor `H` from an essentially small category.
Let `A` have small limits and colimits and exact small filtered colimits, and suppose that
presheaves on the target with values in `A` have a left exact sheafification. If the direct image of
sheaves along `G` has a left adjoint, then this inverse image preserves finite limits. -/
theorem preservesFiniteLimits_sheafPullback_of_exists_ofArrows_mem
    [LocallySmall.{w} C] [HasFiniteLimits C] [RepresentablyFlat G]
    (hH : ∀ X : C, ∃ (ι : Type w) (U : ι → C₀) (f : ∀ i, H.obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ J X)
    [HasLimitsOfSize.{w, w} A] [HasColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A]
    [HasSheafify K A] [(G.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    PreservesFiniteLimits (G.sheafPullback A J K) := by
  obtain ⟨Q, _, _, _, _, _⟩ := exists_isOneHypercoverDense_ι.{w} H J hH
  let JQ := Q.ι.inducedTopology J
  have : HasFiniteLimits A := hasFiniteLimits_of_hasLimitsOfSize.{w, w} A
  have := isEquivalence_of_isOneHypercoverDense.{w} Q.ι JQ J A
  have := isContinuous_comp Q.ι G JQ J K
  have := isRightAdjoint_sheafPushforwardContinuous_of_essentiallySmall.{w} (Q.ι ⋙ G) A JQ K
  have := flat_of_preservesFiniteLimits Q.ι
  have hcolim (X : Dᵒᵖ) : HasColimitsOfShape (CostructuredArrow (Q.ι ⋙ G).op X) A :=
    hasColimitsOfShape_of_essentiallySmall.{w} _ A
  have hexact (X : Dᵒᵖ) [IsFiltered (CostructuredArrow (Q.ι ⋙ G).op X)] :
      HasExactColimitsOfShape (CostructuredArrow (Q.ι ⋙ G).op X) A :=
    let e := equivSmallModel.{w} (CostructuredArrow (Q.ι ⋙ G).op X)
    have := IsFiltered.of_equivalence e
    .of_domain_equivalence A e.symm
  have := preservesFiniteLimits_sheafPullback_of_representablyFlat (A := A) (Q.ι ⋙ G) JQ K
  -- As restriction to `Q` is an equivalence, `G^*` is restriction followed by `(Q.ι ⋙ G)^*`.
  let R := Q.ι.sheafPushforwardContinuous A JQ J
  let e : R ⋙ (Q.ι ⋙ G).sheafPullback A JQ K ≅ G.sheafPullback A J K :=
    isoWhiskerLeft R (sheafPullbackComp' (Iso.refl (Q.ι ⋙ G)) A JQ J K).symm ≪≫
      (associator _ _ _).symm ≪≫
      isoWhiskerRight (asIso (Q.ι.sheafAdjunctionContinuous A JQ J).counit) _ ≪≫ leftUnitor _
  exact preservesFiniteLimits_of_natIso e

end CategoryTheory.Functor
