/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Inner anodyne extensions: factorization and restriction

Every map of simplicial sets factors functorially as an inner anodyne extension followed by an
inner fibration, by Mathlib's small object argument for the inner horn inclusions. In particular
every simplicial set maps to a quasicategory by an inner anodyne extension.

Such a replacement does not change the functor quasicategories into a quasicategory: if
`i : A ⟶ B` is an inner anodyne extension and `p : E ⟶ S` is an inner fibration, then the
pullback-hom of `i` and `p` is a trivial fibration. For a quasicategory `E` over the point this
says that restriction `Fun(B, E) ⟶ Fun(A, E)` is a trivial fibration. These are the inner
analogues of `SSet.rlp_monomorphisms_pullbackObjObjπ` and `SSet.rlp_monomorphisms_pre_app`.

## Main results

* `SSet.hasFunctorialFactorization_innerAnodyneExtensions` and
  `SSet.isWeakFactorizationSystem_innerAnodyneExtensions`: the weak factorization system of inner
  anodyne extensions and inner fibrations.
* `SSet.innerAnodyneExtensions.rlp_monomorphisms_pullbackObjObjπ`: the pullback-hom of an inner
  anodyne extension and an inner fibration is a trivial fibration.
* `SSet.innerAnodyneExtensions.rlp_monomorphisms_pre_app`: restriction of functors to a
  quasicategory along an inner anodyne extension is a trivial fibration.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 2.3.2.5.
* J. Lurie, *Kerodon*, Section 4.1.4.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty

namespace SSet

/-- Every map of simplicial sets factors functorially as an inner anodyne extension followed by an
inner fibration. -/
instance hasFunctorialFactorization_innerAnodyneExtensions :
    HasFunctorialFactorization innerAnodyneExtensions.{u} innerFibrations.{u} :=
  -- Both classes are defined by lifting against the inner horn inclusions.
  inferInstanceAs (HasFunctorialFactorization innerHornInclusions.rlp.llp innerHornInclusions.rlp)

/-- Inner anodyne extensions and inner fibrations form a weak factorization system. -/
instance isWeakFactorizationSystem_innerAnodyneExtensions :
    IsWeakFactorizationSystem innerAnodyneExtensions.{u} innerFibrations.{u} where
  rlp := rlp_llp_rlp _
  llp := rfl

namespace innerAnodyneExtensions

variable {A B : SSet.{u}} {i : A ⟶ B}

/-- The pullback-hom of an inner anodyne extension `i` and an inner fibration `p` has the right
lifting property with respect to all monomorphisms. -/
lemma rlp_monomorphisms_pullbackObjObjπ (hi : innerAnodyneExtensions i) {E S : SSet.{u}}
    {p : E ⟶ S} [InnerFibration p] (sq₁₃ : internalHom.PullbackObjObj i p) :
    (monomorphisms SSet.{u}).rlp sq₁₃.π := by
  intro _ _ j (_ : Mono j)
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  exact innerAnodyneExtensions_pushoutObjObjι' sq₁₂ hi _ (mem_innerFibrations p)

/-- Restriction `Fun(B, E) ⟶ Fun(A, E)` along an inner anodyne extension `i : A ⟶ B`, for a
quasicategory `E`, has the right lifting property with respect to all monomorphisms. -/
lemma rlp_monomorphisms_pre_app (hi : innerAnodyneExtensions i) (E : SSet.{u})
    [Quasicategory E] : (monomorphisms SSet.{u}).rlp ((pre i).app E) :=
  hi.rlp_monomorphisms_pullbackObjObjπ
    (Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from E) terminalIsTerminal)

end innerAnodyneExtensions

end SSet
