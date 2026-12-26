/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic

import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Contraction

/-!
# Pullback on cohomology as the Leray edge map

Let `g : Y ⟶ X` be a morphism of schemes, `N` a sheaf of modules on `Y` and `α : M ⟶ g_* N` a
morphism of sheaves of modules on `X`, with transpose `α♭ : g^* M ⟶ N`. Pulling back
cohomology along `g` and applying `α♭` is the map `Hⁿ(X, M) ⟶ Hⁿ(X, g_* N)` induced by `α`
followed by the edge map `Hⁿ(X, g_* N) ⟶ Hⁿ(Y, N)` of the Leray spectral sequence of the
underlying abelian sheaf of `N`
(`AlgebraicGeometry.Scheme.Hom.cohomologyMap_homEquiv_symm_cohomologyPullback`). Indeed, the
comparison `g⁻¹ M ⟶ g^* M` between the abelian inverse image and the module pullback
(`AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison`) is the transpose of the unit
`M ⟶ g_* g^* M` under the abelian adjunction `g⁻¹ ⊣ g_*`, so both maps are pullback of abelian
cohomology followed by the transpose of `α`
(`CategoryTheory.Sheaf.H.map_homEquiv_symm_pullback`).

In degree one the Leray edge map is injective, the first map of the five-term exact sequence
`0 ⟶ H¹(X, g_* N) ⟶ H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)`. So if `α` is an isomorphism, pullback
`H¹(X, M) ⟶ H¹(Y, g^* M)` is injective
(`AlgebraicGeometry.Scheme.Hom.cohomologyPullback_one_injective`). For the structure sheaves this
applies when `𝒪_X ≅ g_* 𝒪_Y`, that is, when `g` induces isomorphisms on functions over every open
of `X` (`AlgebraicGeometry.Scheme.Hom.cohomologyPullback_unit_one_injective`), for instance for a
modification of a normal integral scheme
(`TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`): pullback
`H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is then injective. This is the monotonicity on which
Lipman's resolution of two-dimensional schemes rests: the first cohomology of the structure sheaf
can only grow along modifications of a normal surface.

## Main results

* `AlgebraicGeometry.Scheme.Hom.cohomologyMap_homEquiv_symm_cohomologyPullback`: pullback on
  cohomology followed by a transpose `α♭` is the Leray edge map after `α`.
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_one_injective`: if `M ≅ g_* N`, pullback is
  injective on `H¹(X, M)`.
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_unit_one_injective`: if `𝒪_X ≅ g_* 𝒪_Y`,
  pullback is injective on the first cohomology of the structure sheaf.
* `TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`: the same for a
  modification with reduced source of a normal integral scheme.

## References

* [The Stacks Project, Lemma 21.14.5 (0732)](https://stacks.math.columbia.edu/tag/0732), the
  Leray spectral sequence and its edge maps.
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- **Pullback on cohomology is the Leray edge map.** For a morphism `α : M ⟶ g_* N` with
transpose `α♭ : g^* M ⟶ N`, pulling back a class of `Hⁿ(X, M)` along `g` and applying `α♭` is
the same as applying `α` and then the edge map `Hⁿ(X, g_* N) ⟶ Hⁿ(Y, N)` of the Leray spectral
sequence of the underlying abelian sheaf of `N`. -/
theorem cohomologyMap_homEquiv_symm_cohomologyPullback {M : X.Modules} {N : Y.Modules}
    (α : M ⟶ (Scheme.Modules.pushforward g).obj N) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M N).symm α) n
        (g.cohomologyPullback M n x) =
      CategoryTheory.Sheaf.H.lerayEdge
        ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
        ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
        ((toSheaf Y).obj N) n (cohomologyMap α n x) := by
  let adj := (Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let adjM := Scheme.Modules.pullbackPushforwardAdjunction g
  -- On abelian sheaves, the comparison followed by `α♭` is the transpose of `α` under `g⁻¹ ⊣ g_*`.
  have key : (adj.homEquiv _ _) ((g.toSheafPullbackComparison).app M ≫
      (toSheaf Y).map ((adjM.homEquiv M N).symm α)) = (toSheaf X).map α := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      ← g.toSheafPullbackComparison_unit]
    -- Pushforward of modules and pushforward of abelian sheaves agree on underlying abelian
    -- sheaves by definition: `toSheafPullbackComparison` is the mate of this identity.
    have hpf : ((Opens.map g.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map
          ((toSheaf Y).map ((adjM.homEquiv M N).symm α)) =
        (toSheaf X).map ((Scheme.Modules.pushforward g).map ((adjM.homEquiv M N).symm α)) := rfl
    rw [hpf]
    exact ((toSheaf X).map_comp _ _).symm.trans (congrArg (toSheaf X).map
      ((adjM.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)))
  have key' := (Equiv.eq_symm_apply (adj.homEquiv _ _)).mpr key
  have h := CategoryTheory.Sheaf.H.map_homEquiv_symm_pullback (F := (toSheaf Y).obj N) adj
    ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
      (AddCommGrpCat.of (ULift ℤ))).inv
    ((toSheaf X).map α) x
  rw [← key', CategoryTheory.Sheaf.H.map_comp_apply] at h
  rw [cohomologyPullback_apply, cohomologyMap_eq, cohomologyMap_eq]
  exact h

/-- **Pullback on first cohomology is injective when `M ≅ g_* N`.** If some `α : M ⟶ g_* N` is an
isomorphism, pullback `H¹(X, M) ⟶ H¹(Y, g^* M)` along `g` is injective: followed by the transpose
`α♭ : g^* M ⟶ N`, it is the isomorphism `H¹(X, M) ≅ H¹(X, g_* N)` induced by `α` followed by the
Leray edge map `H¹(X, g_* N) ⟶ H¹(Y, N)`, the first map of the five-term exact sequence. -/
theorem cohomologyPullback_one_injective {M : X.Modules} {N : Y.Modules}
    (α : M ⟶ (Scheme.Modules.pushforward g).obj N) [IsIso α] :
    Function.Injective (g.cohomologyPullback M 1) := by
  intro x y hxy
  have h := congrArg
    (cohomologyMap (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M N).symm α) 1) hxy
  simp only [cohomologyMap_homEquiv_symm_cohomologyPullback] at h
  -- `α` is an isomorphism, so it induces an injective map on cohomology.
  have hα : Function.Injective (cohomologyMap α 1) := by
    have h := (cohomologyAddEquivOfIso (asIso α) 1).injective
    have he : ⇑(cohomologyAddEquivOfIso (asIso α) 1) = cohomologyMap α 1 := funext fun z ↦ by
      simp only [cohomologyAddEquivOfIso_apply, cohomologyFunctor_map, asIso_hom]
      -- The bundled `AddCommGrpCat.ofHom` of an additive map applies as that map.
      rfl
    rwa [he] at h
  exact hα (CategoryTheory.Sheaf.H.lerayEdge_one_injective _ _ _ h)

/-- **Pullback is injective on the first cohomology of the structure sheaf when `𝒪_X ≅ g_* 𝒪_Y`.**
If `g : Y ⟶ X` induces isomorphisms `Γ(X, U) ≅ Γ(Y, g ⁻¹ U)` on functions over every open, then
pullback `H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X)` is injective; here `g^* 𝒪_X ≅ 𝒪_Y`. -/
theorem cohomologyPullback_unit_one_injective (hg : ∀ U, IsIso (g.app U)) :
    Function.Injective (g.cohomologyPullback (SheafOfModules.unit X.ringCatSheaf) 1) :=
  -- The instance lives in the category of sheaves of modules over `X.ringCatSheaf`, so it is
  -- passed explicitly.
  @cohomologyPullback_one_injective _ _ g _ _
    (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)
    (g.isIso_unitToPushforwardObjUnit_of_isIso_app hg)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **The first cohomology of the structure sheaf grows along modifications of a normal integral
scheme.** If `X` is a normal integral scheme and `g : Y ⟶ X` is a modification from a reduced
scheme, then `𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so
pullback `H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective. -/
theorem cohomologyPullback_unit_one_injective [IsReduced Y] [IsIntegral X] [IsNormalScheme X]
    (g : Y ⟶ X) [IsModification g] :
    Function.Injective (g.cohomologyPullback (SheafOfModules.unit X.ringCatSheaf) 1) :=
  have := isContraction g
  g.cohomologyPullback_unit_one_injective fun _ ↦ inferInstance

end TauCeti.AlgebraicGeometry.IsModification
