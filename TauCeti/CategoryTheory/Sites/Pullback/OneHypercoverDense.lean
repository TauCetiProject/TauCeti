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

import Mathlib.CategoryTheory.ObjectProperty.LimitsClosure
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import TauCeti.CategoryTheory.Sites.Pullback
import TauCeti.CategoryTheory.Sites.Pullback.RepresentablyFlat
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Inverse images of sheaves on sites with an essentially small dense subsite

Let `G : (C, J) ⥤ (D, K)` be a continuous functor between sites. The inverse image of sheaves along
`G` is computed by colimits indexed by comma categories of `C`, which need not exist when `C` is
large. They can be replaced by small ones if `(C, J)` has a dense subsite `H : (C₀, J₀) ⥤ (C, J)`
with `C₀` essentially `w`-small, for which every object of `C` has a `w`-small covering by objects
of `C₀` (`CategoryTheory.Functor.IsOneHypercoverDense.{w}`). An example is the small étale site of a
scheme or of an algebraic space, with `C₀` the affine schemes étale over it.

The inverse image is left exact if `G` is representably flat, for instance if `C` has finite limits
and `G` preserves them. The subsite `C₀` may not have finite limits, so the proof replaces it by its
closure under finite limits in `C`, which is still essentially small.

## Main declarations

* `CategoryTheory.Functor.isRightAdjoint_sheafPushforwardContinuous_of_isOneHypercoverDense`:
  existence of the inverse image.
* `CategoryTheory.Functor.preservesFiniteLimits_sheafPullback_of_isOneHypercoverDense`: its left
  exactness.
-/

public section

universe w

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C₀ C D : Type*} [Category* C₀] [Category* C] [Category* D]
  (H : C₀ ⥤ C) (G : C ⥤ D) (A : Type*) [Category* A]
  (J₀ : GrothendieckTopology C₀) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [EssentiallySmall.{w} C₀] [LocallySmall.{w} D] [H.IsOneHypercoverDense.{w} J₀ J]
  [G.IsContinuous J K]

include H J₀

/-- **Existence of inverse images.** Let `G` be a continuous functor from a site with an
essentially small dense subsite `H`, for which every object has a small covering by objects of the
subsite. If `A` has small limits and colimits and presheaves on the target with values in `A` can be
sheafified, then the direct image of sheaves along `G` has a left adjoint. -/
theorem isRightAdjoint_sheafPushforwardContinuous_of_isOneHypercoverDense
    [H.IsDenseSubsite J₀ J] [HasLimitsOfSize.{w, w} A] [HasColimitsOfSize.{w, w} A]
    [HasWeakSheafify K A] :
    (G.sheafPushforwardContinuous A J K).IsRightAdjoint :=
  have := isEquivalence_of_isOneHypercoverDense.{w} H J₀ J A
  have := isContinuous_comp H G J₀ J K
  have := isRightAdjoint_sheafPushforwardContinuous_of_essentiallySmall.{w} (H ⋙ G) A J₀ K
  isRightAdjoint_sheafPushforwardContinuous_of_isEquivalence G A J K J₀ H

/-- If `C` has finite limits, `H` can be replaced by the inclusion of a full subcategory of `C`
closed under finite limits. -/
private theorem exists_isOneHypercoverDense_ι [LocallySmall.{w} C] [HasFiniteLimits C] :
    ∃ (Q : ObjectProperty C) (_ : EssentiallySmall.{w} Q.FullSubcategory)
      (_ : HasFiniteLimits Q.FullSubcategory) (_ : PreservesFiniteLimits Q.ι)
      (_ : Q.ι.IsCoverDense J),
      Q.ι.IsOneHypercoverDense.{w} (Q.ι.inducedTopology J) J := by
  let Q := (H.essImage ⊔ .singleton (⊤_ C)).limitClosure WalkingCospan
  have hle : H.essImage ⊔ .singleton (⊤_ C) ≤ Q := ObjectProperty.le_limitsClosure _ _
  have hcover (X : C) : ∃ (ι : Type w) (U : ι → Q.FullSubcategory) (f : ∀ i, Q.ι.obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ J X :=
    let E := H.oneHypercoverDenseData J₀ J X
    ⟨E.I₀, fun i ↦ ⟨H.obj (E.X i), hle _ (.inl (H.obj_mem_essImage _))⟩, E.f, E.mem₀⟩
  have hdense : Q.ι.IsCoverDense J := ⟨fun X ↦
    have ⟨_, _, f, hf⟩ := hcover X
    J.superset_covering ((Sieve.ofArrows_le_iff).2 fun i ↦ Presieve.in_coverByImage _ (f i)) hf⟩
  let T : Q.FullSubcategory := ⟨⊤_ C, hle _ (.inr (by simp))⟩
  have hT : IsTerminal T := .isTerminalOfObj Q.ι _ terminalIsTerminal
  have := hT.hasTerminal
  have : PreservesLimit (Functor.empty.{0} Q.FullSubcategory) Q.ι :=
    preservesTerminal_of_iso _ (Q.ι.mapIso (terminalIsTerminal.uniqueUpToIso hT))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal Q.ι
  exact ⟨Q, inferInstance, hasFiniteLimits_of_hasTerminal_and_pullbacks,
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks _, hdense,
    .of_hasPullbacks hcover⟩

/-- **Left exactness of inverse images.** Let `G` be a continuous and representably flat functor
from a site with finite limits and an essentially small dense subsite `H`, for which every object
has a small covering by objects of the subsite. Then the inverse image of sheaves along `G`
preserves finite limits, for coefficients with small limits and colimits and exact small filtered
colimits. -/
theorem preservesFiniteLimits_sheafPullback_of_isOneHypercoverDense
    [LocallySmall.{w} C] [HasFiniteLimits C] [RepresentablyFlat G]
    [HasLimitsOfSize.{w, w} A] [HasColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A]
    [HasSheafify K A] [(G.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    PreservesFiniteLimits (G.sheafPullback A J K) := by
  obtain ⟨Q, _, _, _, _, _⟩ := exists_isOneHypercoverDense_ι.{w} H J₀ J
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
