/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Leray
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback

import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# Pullback on cohomology as the Leray edge map

Let `g : Y ⟶ X` be a morphism of schemes, `N` a sheaf of modules on `Y` and `α : M ⟶ g_* N` a
morphism of sheaves of modules on `X`, with transpose `α♭ : g^* M ⟶ N`. Pulling back
cohomology along `g` and applying `α♭` is the map `Hⁿ(X, M) ⟶ Hⁿ(X, g_* N)` induced by `α`
followed by the edge map `Hⁿ(X, g_* N) ⟶ Hⁿ(Y, N)` of the Leray spectral sequence of the
underlying abelian sheaf of `N`, `AlgebraicGeometry.Scheme.Hom.lerayEdge`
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
of `X` (`AlgebraicGeometry.Scheme.Hom.cohomologyPullback_unit_one_injective`): pullback
`H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is then injective.

## Main results

* `AlgebraicGeometry.Scheme.Hom.cohomologyMap_homEquiv_symm_cohomologyPullback`: pullback on
  cohomology followed by a transpose `α♭` is the Leray edge map after `α`.
* `AlgebraicGeometry.Scheme.Hom.lerayEdge_apply`: the Leray edge map is pullback followed by the
  counit `g^* g_* N ⟶ N`. In degree zero it is the identity of `Γ(Y, N)`
  (`AlgebraicGeometry.Scheme.Hom.cohomologyZeroEquiv_lerayEdge`), and it is semilinear over global
  functions (`AlgebraicGeometry.Scheme.Hom.lerayEdge_smul`). Over `Spec R`, this is bundled as
  `AlgebraicGeometry.Scheme.Hom.lerayEdgeBaseLinear`.
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_one_injective`: if `M ≅ g_* N`, pullback is
  injective on `H¹(X, M)`.
* `AlgebraicGeometry.Scheme.Hom.cohomologyPullback_unit_one_injective`: if `𝒪_X ≅ g_* 𝒪_Y`,
  pullback is injective on the first cohomology of the structure sheaf.

## References

* [The Stacks Project, Lemma 21.14.5 (0732)](https://stacks.math.columbia.edu/tag/0732), the
  Leray spectral sequence and its edge maps.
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
      g.lerayEdge N n (cohomologyMap α n x) := by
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
  rw [cohomologyPullback_apply, cohomologyMap_eq, cohomologyMap_eq, lerayEdge_eq]
  exact h

/-- Pullback on cohomology is the map induced by the adjunction unit `E ⟶ g_* g^* E`
followed by the Leray edge map. -/
theorem cohomologyPullback_eq_lerayEdge_cohomologyMap_unit (E : X.Modules) (n : ℕ)
    (x : Cohomology E n) :
    g.cohomologyPullback E n x = g.lerayEdge ((Modules.pullback g).obj E) n
      (cohomologyMap ((pullbackPushforwardAdjunction g).unit.app E) n x) := by
  have h := g.cohomologyMap_homEquiv_symm_cohomologyPullback
    (M := E) (N := (Modules.pullback g).obj E)
    ((pullbackPushforwardAdjunction g).unit.app E) n x
  rwa [(pullbackPushforwardAdjunction g).homEquiv_symm_unit E, cohomologyMap_id,
    AddMonoidHom.id_apply] at h

/-- The Leray edge map `Hⁿ(X, g_* N) ⟶ Hⁿ(Y, N)` is pullback along `g` followed by the map induced
by the counit `g^* g_* N ⟶ N`. -/
lemma lerayEdge_apply (N : Y.Modules) (n : ℕ)
    (x : Cohomology ((Scheme.Modules.pushforward g).obj N) n) :
    g.lerayEdge N n x =
      cohomologyMap ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app N) n
        (g.cohomologyPullback ((Scheme.Modules.pushforward g).obj N) n x) := by
  have h := g.cohomologyMap_homEquiv_symm_cohomologyPullback
    (𝟙 ((Scheme.Modules.pushforward g).obj N)) n x
  rw [Adjunction.homEquiv_symm_id] at h
  exact (h.trans (congrArg (g.lerayEdge N n) (DFunLike.congr_fun (cohomologyMap_id _ n) x))).symm

/-- In degree zero, under the identifications of `H⁰` with global sections, the Leray edge map
`H⁰(X, g_* N) ⟶ H⁰(Y, N)` is the identity of `Γ(Y, N)`. -/
@[simp]
theorem cohomologyZeroEquiv_lerayEdge (N : Y.Modules)
    (x : Cohomology ((Scheme.Modules.pushforward g).obj N) 0) :
    cohomologyZeroEquiv N (g.lerayEdge N 0 x) =
      cohomologyZeroEquiv ((Scheme.Modules.pushforward g).obj N) x := by
  rw [lerayEdge_apply, cohomologyZeroEquiv_cohomologyMap]
  exact (congrArg _ (g.cohomologyZeroEquiv_cohomologyPullback _ x)).trans
    (g.pullbackPushforwardAdjunction_counit_app_app_pullbackSections N ⊤ _)

/-- The Leray edge map `Hⁿ(X, g_* N) ⟶ Hⁿ(Y, N)` is semilinear over global functions along
`g^♯`. -/
lemma lerayEdge_smul (N : Y.Modules) (n : ℕ) (r : Γ(X, ⊤))
    (x : Cohomology ((Scheme.Modules.pushforward g).obj N) n) :
    g.lerayEdge N n (r • x) = g.appTop r • g.lerayEdge N n x := by
  rw [lerayEdge_apply, lerayEdge_apply, cohomologyPullback_smul, ← coe_cohomologyMapLinear,
    _root_.map_smul]

/-- For a morphism over `Spec R`, the Leray edge map is `R`-linear. -/
noncomputable def lerayEdgeBaseLinear (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [g.IsOver (Spec (.of R))]
    (N : Y.Modules) (n : ℕ) :
    Cohomology ((Scheme.Modules.pushforward g).obj N) n →ₗ[R] Cohomology N n where
  toFun := g.lerayEdge N n
  map_add' := map_add _
  map_smul' r x := by
    rw [base_smul_cohomology, base_smul_cohomology, g.lerayEdge_smul,
      g.appTop_baseRingToGlobalSections, RingHom.id_apply]

/-- The linear Leray edge map has the underlying additive edge map. -/
@[simp]
lemma lerayEdgeBaseLinear_apply (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [g.IsOver (Spec (.of R))]
    (N : Y.Modules) (n : ℕ) (x : Cohomology ((Scheme.Modules.pushforward g).obj N) n) :
    g.lerayEdgeBaseLinear R N n x = g.lerayEdge N n x :=
  (rfl)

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
  exact lerayEdge_comp_cohomologyMap_one_injective α h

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
