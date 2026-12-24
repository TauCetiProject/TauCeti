/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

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
Consequently a homotopy between the restrictions of two maps `B ⟶ E` extends to `B`.

## Main results

* `SSet.hasFunctorialFactorization_innerAnodyneExtensions` and
  `SSet.isWeakFactorizationSystem_innerAnodyneExtensions`: the weak factorization system of inner
  anodyne extensions and inner fibrations.
* `SSet.innerFibrantReplacement`: a functorial replacement of simplicial sets by quasicategories,
  with the natural inner anodyne extension `SSet.innerFibrantReplacementι` to it.
* `SSet.innerAnodyneExtensions.rlp_monomorphisms_pullbackObjObjπ`: the pullback-hom of an inner
  anodyne extension and an inner fibration is a trivial fibration.
* `SSet.innerAnodyneExtensions.rlp_monomorphisms_pre_app`: restriction of functors to a
  quasicategory along an inner anodyne extension is a trivial fibration.
* `SSet.innerAnodyneExtensions.exists_homotopy`: homotopies of maps to a quasicategory extend along
  inner anodyne extensions.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 2.3.2.5.
* J. Lurie, *Kerodon*, Section 4.1.4.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty Simplicial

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

/-- The factorization of the natural transformation from the identity functor of `SSet` to the
constant functor at `⊤_ SSet` as an objectwise inner anodyne extension followed by an objectwise
inner fibration. -/
private noncomputable def innerFibrantReplacementData :
    MapFactorizationData (innerAnodyneExtensions.{u}.functorCategory SSet.{u})
      (innerFibrations.{u}.functorCategory SSet.{u})
      ((Functor.isTerminalConst SSet.{u} terminalIsTerminal).from (𝟭 SSet.{u})) :=
  ((functorialFactorizationData innerAnodyneExtensions.{u} innerFibrations.{u}).functorCategory
    SSet.{u}).factorizationData _

/-- A functorial replacement of simplicial sets by quasicategories: the middle object of the chosen
functorial factorization of `X ⟶ ⊤_ SSet` as an inner anodyne extension followed by an inner
fibration. -/
noncomputable def innerFibrantReplacement : SSet.{u} ⥤ SSet.{u} :=
  innerFibrantReplacementData.Z

/-- The natural map from a simplicial set to its functorial replacement by a quasicategory. -/
noncomputable def innerFibrantReplacementι : 𝟭 SSet.{u} ⟶ innerFibrantReplacement :=
  innerFibrantReplacementData.i

/-- The map from a simplicial set to its functorial replacement is an inner anodyne extension. -/
lemma innerAnodyneExtensions_innerFibrantReplacementι_app (X : SSet.{u}) :
    innerAnodyneExtensions (innerFibrantReplacementι.app X) :=
  innerFibrantReplacementData.hi X

instance (X : SSet.{u}) : Mono (innerFibrantReplacementι.app X) :=
  anodyneExtensions_le_monomorphisms _
    (innerAnodyneExtensions_le _ (innerAnodyneExtensions_innerFibrantReplacementι_app X))

instance (X : SSet.{u}) : Quasicategory (innerFibrantReplacement.obj X) :=
  (quasicategory_iff_of_isTerminal (innerFibrantReplacementData.p.app X) terminalIsTerminal).2
    ⟨innerFibrantReplacementData.hp X⟩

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

/-- Natural transformations of diagrams in a quasicategory extend along inner anodyne
extensions, between any two given extensions of the diagrams. -/
theorem exists_homotopy (hi : innerAnodyneExtensions i) {C : SSet.{u}} [Quasicategory C]
    {f g : B ⟶ C} (K : Homotopy (i ≫ f) (i ≫ g)) :
    ∃ H : Homotopy f g, i ▷ Δ[1] ≫ H.h = K.h := by
  have h (f : B ⟶ C) : (ihomObj₀Equiv A C).symm (i ≫ f) =
      ((pre i).app C).app _ ((ihomObj₀Equiv B C).symm f) :=
    (pre_app_app_ihomObj₀Equiv_symm i f).symm
  obtain ⟨e, he⟩ := exists_edge_map_eq_of_rlp_monomorphisms (hi.rlp_monomorphisms_pre_app C)
    (((ihomEdgeEquiv _ _).symm K).ofEq (h f) (h g))
  refine ⟨ihomEdgeEquiv f g e, ?_⟩
  have he' : ((pre i).app C).app _ e.edge = yonedaEquiv (curry K.h) :=
    (congrArg Edge.edge he).trans (ihomEdgeEquiv_symm_apply_edge _ _ K)
  rw [ihomEdgeEquiv_apply_h, ← uncurry_pre_app]
  refine (congrArg uncurry (yonedaEquiv.injective ?_)).trans (uncurry_curry K.h)
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, he']

end innerAnodyneExtensions

end SSet
