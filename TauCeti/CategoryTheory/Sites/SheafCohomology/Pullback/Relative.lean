/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative

/-!
# Pullback of relative sheaf cohomology

Let `pb : Sheaf J Ab ⥤ Sheaf K Ab` be an exact additive functor between categories of abelian
sheaves on sites `(C, J)` and `(D, K)`, and `c : ℤ[u(-)] ⟶ pb ℤ[-]` a natural comparison of free
abelian sheaves along a functor `u : C ⥤ D`, as for the pullback
`CategoryTheory.Sheaf.H'.pullback` of cohomology over objects. For a morphism `i : U ⟶ V` of `C`,
the relative cohomology `Hⁿ(V, U; G) = Extⁿ(ℤ_{V,U}, G)` is `Ext` out of the cokernel `ℤ_{V,U}`
of `ℤ_U ⟶ ℤ_V` (`CategoryTheory.Sheaf.relativeH'`).

A commutative square `i' ≫ b = a ≫ u(i)` from a morphism `i' : U' ⟶ V'` of `D` to `u(i)` induces
a map of relative free sheaves `ℤ_{V',U'} ⟶ pb ℤ_{V,U}`, the map of cokernels induced by
`ℤ[a] ≫ c_U` and `ℤ[b] ≫ c_V` (`TauCeti.CategoryTheory.relativeFreeYonedaSheafToPullback`).
Applying `pb` to a class and precomposing with this map gives the pullback

`Hⁿ(V, U; G) →+ Hⁿ(V', U'; pb G)`

(`CategoryTheory.Sheaf.relativeH'.pullback`). It is compatible with the long exact sequences of
the pairs: with the maps `Hⁿ(V, U; G) ⟶ Hⁿ(V, G)` forgetting the subobject
(`CategoryTheory.Sheaf.relativeH'.toH'_pullback`) and, when `i` and `i'` are monomorphisms, with
the connecting maps `Hⁿ(U, G) ⟶ Hⁿ⁺¹(V, U; G)` (`CategoryTheory.Sheaf.relativeH'.pullback_δ`),
where the absolute groups are pulled back along `b` and `a` by `CategoryTheory.Sheaf.H'.pullback`.
For a morphism of sites, the pullback in degree zero is the unit `G(V) ⟶ (u^* G)(u(V))` of the
adjunction `u^* ⊣ u_*` on sections vanishing along `i`, followed by restriction along `b`
(`CategoryTheory.Sheaf.relativeH'.coe_relativeExtZeroEquiv_pullback_sheafPullback`).

For the site of open subsets of a topological space and the inverse image along a continuous map
`f`, the square from `f⁻¹ W ∖ f⁻¹ S ⟶ f⁻¹ W` to the image of `W ∖ S ⟶ W` gives the pullback
`Hⁿ_S(W, G) ⟶ Hⁿ_{f⁻¹ S}(f⁻¹ W, f⁻¹ G)` of cohomology with supports in a closed subset `S`.

## Main declarations

* `TauCeti.CategoryTheory.relativeFreeYonedaSheafToPullback`: the comparison
  `ℤ_{V',U'} ⟶ pb ℤ_{V,U}` of relative free sheaves;
* `CategoryTheory.Sheaf.relativeH'.pullback`: the pullback `Hⁿ(V, U; G) →+ Hⁿ(V', U'; pb G)`;
* `CategoryTheory.Sheaf.relativeH'.pullback_naturality`: naturality in the coefficient sheaf;
* `CategoryTheory.Sheaf.relativeH'.map_pullback` and `relativeH'.pullback_map`: compatibility with
  the maps `TauCeti.RelativeExt.map` induced by morphisms of pairs on either side;
* `CategoryTheory.Sheaf.relativeH'.toH'_pullback` and `relativeH'.pullback_δ`: compatibility with
  the long exact sequences of the pairs.
-/

public section

open CategoryTheory Abelian Limits Opposite

universe w v u₁ u₂

namespace TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  (pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v})
  {u : C ⥤ D} (c : u ⋙ freeYonedaSheafFunctor K ⟶ freeYonedaSheafFunctor J ⋙ pb)
  {U V : C} (i : U ⟶ V) {U' V' : D} (i' : U' ⟶ V') (a : U' ⟶ u.obj U) (b : V' ⟶ u.obj V)

noncomputable section

variable [pb.PreservesZeroMorphisms]

/-- The comparison `ℤ_{V',U'} ⟶ pb ℤ_{V,U}` of relative free sheaves induced by a commutative
square `i' ≫ b = a ≫ u(i)`: the map of cokernels induced by `ℤ[b] ≫ c_V : ℤ[V'] ⟶ pb ℤ[V]`. -/
def relativeFreeYonedaSheafToPullback (w : i' ≫ b = a ≫ u.map i) :
    relativeFreeYonedaSheaf K i' ⟶ pb.obj (relativeFreeYonedaSheaf J i) :=
  cokernel.desc _ ((freeYonedaSheafFunctor K).map b ≫ c.app V ≫ pb.map (cokernel.π _)) <| by
    rw [← Sheaf.H'.map_comp_app_comp_map_of_comm_assoc pb c a b i i' w, ← pb.map_comp,
      cokernel.condition, pb.map_zero, comp_zero, comp_zero]

variable (w : i' ≫ b = a ≫ u.map i)

/-- On `ℤ[V']`, the comparison of relative free sheaves is `ℤ[V'] ⟶ ℤ[u(V)] ⟶ pb ℤ[V]` followed by
the image under `pb` of `ℤ[V] ⟶ ℤ_{V,U}`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_relativeFreeYonedaSheafToPullback :
    cokernel.π _ ≫ relativeFreeYonedaSheafToPullback pb c i i' a b w =
      (freeYonedaSheafFunctor K).map b ≫ c.app V ≫ pb.map (cokernel.π _) :=
  cokernel.π_desc _ _ _

/-- The morphism from the short complex `ℤ_{U'} ⟶ ℤ_{V'} ⟶ ℤ_{V',U'}` of `i'` to the image under
`pb` of the short complex `ℤ_U ⟶ ℤ_V ⟶ ℤ_{V,U}` of `i`, induced by a commutative square
`i' ≫ b = a ≫ u(i)`. -/
private def relativeFreeYonedaSequenceToPullback :
    relativeCokernelSequence (freeYonedaSheafFunctor K) i' ⟶
      (relativeCokernelSequence (freeYonedaSheafFunctor J) i).map pb where
  τ₁ := (freeYonedaSheafFunctor K).map a ≫ c.app U
  τ₂ := (freeYonedaSheafFunctor K).map b ≫ c.app V
  τ₃ := relativeFreeYonedaSheafToPullback pb c i i' a b w
  comm₁₂ := Sheaf.H'.map_comp_app_comp_map_of_comm pb c a b i i' w
  comm₂₃ := (Category.assoc _ _ _).trans
    (cokernel_π_relativeFreeYonedaSheafToPullback pb c i i' a b w).symm

section map

/-- Precomposing the comparison with a map of relative free sheaves on `D` is the comparison for
the composite square. -/
@[reassoc (attr := simp)]
lemma relativeCokernelMap_comp_relativeFreeYonedaSheafToPullback {U'' V'' : D}
    (i'' : U'' ⟶ V'') (a' : U'' ⟶ U') (b' : V'' ⟶ V') (w' : i'' ≫ b' = a' ≫ i') :
    relativeCokernelMap (freeYonedaSheafFunctor K) i'' i' a' b' w' ≫
        relativeFreeYonedaSheafToPullback pb c i i' a b w =
      relativeFreeYonedaSheafToPullback pb c i i'' (a' ≫ a) (b' ≫ b)
        (by rw [reassoc_of% w', w, Category.assoc]) :=
  (cancel_epi (cokernel.π _)).1 (by simp)

/-- Following the comparison by the image under `pb` of a map of relative free sheaves on `C` is
the comparison for the composite square. -/
@[reassoc (attr := simp)]
lemma relativeFreeYonedaSheafToPullback_comp_map_relativeCokernelMap {U₀ V₀ : C}
    (i₀ : U₀ ⟶ V₀) (a₀ : U₀ ⟶ U) (b₀ : V₀ ⟶ V) (w₀ : i₀ ≫ b₀ = a₀ ≫ i) (a : U' ⟶ u.obj U₀)
    (b : V' ⟶ u.obj V₀) (w : i' ≫ b = a ≫ u.map i₀) :
    relativeFreeYonedaSheafToPullback pb c i₀ i' a b w ≫
        pb.map (relativeCokernelMap (freeYonedaSheafFunctor J) i₀ i a₀ b₀ w₀) =
      relativeFreeYonedaSheafToPullback pb c i i' (a ≫ u.map a₀) (b ≫ u.map b₀)
        (by rw [reassoc_of% w, ← Functor.map_comp, w₀, Functor.map_comp, Category.assoc]) := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  have h := c.naturality b₀
  dsimp only [Functor.comp_map] at h
  simp only [cokernel_π_relativeFreeYonedaSheafToPullback_assoc, Category.assoc,
    cokernel_π_relativeFreeYonedaSheafToPullback, Functor.map_comp]
  rw [← pb.map_comp, cokernel_π_relativeCokernelMap, pb.map_comp, reassoc_of% h]

end map

end

end TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf.relativeH'

open TauCeti TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  (pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}) [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  {u : C ⥤ D} (c : u ⋙ freeYonedaSheafFunctor K ⟶ freeYonedaSheafFunctor J ⋙ pb)
  (G : Sheaf J AddCommGrpCat.{v})
  {U V : C} (i : U ⟶ V) {U' V' : D} (i' : U' ⟶ V') (a : U' ⟶ u.obj U) (b : V' ⟶ u.obj V)
  (w : i' ≫ b = a ≫ u.map i)

noncomputable section

/-- The pullback `Hⁿ(V, U; G) →+ Hⁿ(V', U'; pb G)` of relative cohomology along an exact additive
functor `pb` and a natural comparison `c : ℤ[u(-)] ⟶ pb ℤ[-]` of free abelian sheaves, for a
commutative square `i' ≫ b = a ≫ u(i)`: a class in `Extⁿ(ℤ_{V,U}, G)` is sent to its image under
`pb`, precomposed with the comparison `ℤ_{V',U'} ⟶ pb ℤ_{V,U}`. -/
def pullback (n : ℕ) : G.relativeH' i n →+ (pb.obj G).relativeH' i' n :=
  pb.mapExtPrecomp (relativeFreeYonedaSheafToPullback pb c i i' a b w) G n

/-- The pullback of relative cohomology is the map on `Ext` groups induced by `pb` and the
comparison `ℤ_{V',U'} ⟶ pb ℤ_{V,U}`. -/
lemma pullback_eq_mapExtPrecomp (n : ℕ) :
    pullback pb c G i i' a b w n =
      pb.mapExtPrecomp (relativeFreeYonedaSheafToPullback pb c i i' a b w) G n :=
  (rfl)

/-! By definition `G.relativeH' i n` is an `Ext` group and `pullback` is `mapExtPrecomp`, so the
lemmas on `mapExtPrecomp` are applied as terms to classes in `G.relativeH' i n`. -/

/-- The defining formula of `pullback`. -/
lemma pullback_apply {n : ℕ} (x : G.relativeH' i n) :
    pullback pb c G i i' a b w n x =
      (Ext.mk₀ (relativeFreeYonedaSheafToPullback pb c i i' a b w)).comp
        (x.mapExactFunctor pb) (zero_add n) :=
  pb.mapExtPrecomp_apply _ x

/-- The pullback of relative cohomology is natural in the coefficient sheaf. -/
lemma pullback_naturality {G₁ G₂ : Sheaf J AddCommGrpCat.{v}} (f : G₁ ⟶ G₂) {n : ℕ}
    (x : G₁.relativeH' i n) :
    pullback pb c G₂ i i' a b w n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (pullback pb c G₁ i i' a b w n x).comp (Ext.mk₀ (pb.map f)) (add_zero n) :=
  pb.mapExtPrecomp_comp_mk₀ _ x f

/-- In degree zero, the pullback sends the class of a map `g : ℤ_{V,U} ⟶ G` to the composite
`ℤ_{V',U'} ⟶ pb ℤ_{V,U} ⟶ pb G`. -/
@[simp]
lemma addEquiv₀_pullback (x : G.relativeH' i 0) :
    Ext.addEquiv₀ (pullback pb c G i i' a b w 0 x) =
      relativeFreeYonedaSheafToPullback pb c i i' a b w ≫ pb.map (Ext.addEquiv₀ x) :=
  pb.addEquiv₀_mapExtPrecomp _ x

section map

/-- Restricting the pullback along a morphism of pairs in `D` is pulling back along the composite
square. -/
lemma map_pullback {U'' V'' : D} (i'' : U'' ⟶ V'') (a' : U'' ⟶ U') (b' : V'' ⟶ V')
    (w' : i'' ≫ b' = a' ≫ i') {n : ℕ} (x : G.relativeH' i n) :
    RelativeExt.map (freeYonedaSheafFunctor K) (pb.obj G) i' i'' a' b' w' n
        (pullback pb c G i i' a b w n x) =
      pullback pb c G i i'' (a' ≫ a) (b' ≫ b) (by rw [reassoc_of% w', w, Category.assoc]) n x := by
  rw [RelativeExt.map_apply, pullback_eq_mapExtPrecomp, pullback_eq_mapExtPrecomp]
  refine (pb.mk₀_comp_mapExtPrecomp _ _ x).trans ?_
  rw [relativeCokernelMap_comp_relativeFreeYonedaSheafToPullback]

/-- Pulling back after the map induced by a morphism of pairs in `C` is pulling back along the
composite square. -/
lemma pullback_map {U₀ V₀ : C} (i₀ : U₀ ⟶ V₀) (a₀ : U₀ ⟶ U) (b₀ : V₀ ⟶ V)
    (w₀ : i₀ ≫ b₀ = a₀ ≫ i) (a : U' ⟶ u.obj U₀) (b : V' ⟶ u.obj V₀)
    (w : i' ≫ b = a ≫ u.map i₀) {n : ℕ} (x : G.relativeH' i n) :
    pullback pb c G i₀ i' a b w n
        (RelativeExt.map (freeYonedaSheafFunctor J) G i i₀ a₀ b₀ w₀ n x) =
      pullback pb c G i i' (a ≫ u.map a₀) (b ≫ u.map b₀)
        (by rw [reassoc_of% w, ← Functor.map_comp, w₀, Functor.map_comp, Category.assoc]) n x := by
  rw [RelativeExt.map_apply, pullback_eq_mapExtPrecomp, pullback_eq_mapExtPrecomp]
  refine (pb.mapExtPrecomp_mk₀_comp _ _ x).trans ?_
  rw [relativeFreeYonedaSheafToPullback_comp_map_relativeCokernelMap]

end map

section sequence

/-- The pullback of relative cohomology is compatible with the maps `Hⁿ(V, U; G) ⟶ Hⁿ(V, G)` of
the long exact sequences of the pairs, the absolute cohomology being pulled back along `b`. -/
lemma toH'_pullback {n : ℕ} (x : G.relativeH' i n) :
    toH' (pb.obj G) i' n (pullback pb c G i i' a b w n x) =
      H'.pullback pb c G n b (toH' G i n x) := by
  apply ((pb.obj G).H'AddEquivExt n V').injective
  have hx : (toH' G i n x : Ext ((freeYonedaSheafFunctor J).obj V) G n) =
      (Ext.mk₀ (cokernel.π ((freeYonedaSheafFunctor J).map i))).comp x (zero_add n) :=
    H'AddEquivExt_toH' G i x
  rw [H'AddEquivExt_toH', H'.pullback_eq_mapExtPrecomp]
  -- The right-hand side is read as an extension through `H'AddEquivExt`, which is the identity.
  refine (pb.mk₀_comp_mapExtPrecomp _ _ x).trans (Eq.trans ?_
    ((congrArg (pb.mapExtPrecomp ((freeYonedaSheafFunctor K).map b ≫ c.app V) G n) hx).trans
      (pb.mapExtPrecomp_mk₀_comp _ _ x)).symm)
  rw [cokernel_π_relativeFreeYonedaSheafToPullback, Category.assoc]

/-- The pullback of relative cohomology is compatible with the connecting maps
`Hⁿ(U, G) ⟶ Hⁿ⁺¹(V, U; G)` of the long exact sequences of the pairs, the absolute cohomology being
pulled back along `a`. -/
lemma pullback_δ [Mono i] [Mono i'] {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : G.H' n₀ U) :
    pullback pb c G i i' a b w n₁ (δ G i h x) =
      δ (pb.obj G) i' h (H'.pullback pb c G n₀ a x) := by
  have hS := cokernelSequence_shortExact ((freeYonedaSheafFunctor J).map i)
  have hS' := cokernelSequence_shortExact ((freeYonedaSheafFunctor K).map i')
  let φ := relativeFreeYonedaSequenceToPullback pb c i i' a b w
  -- `δ` and `H'.pullback` are not unfolded by `change`, so they are rewritten by their formulas
  -- as terms; rewriting would retype the class `x` between `H'` and `Ext`.
  refine (congrArg (pullback pb c G i i' a b w n₁) (δ_apply G i h x)).trans
    ((pullback_apply pb c G i i' a b w _).trans (Eq.trans ?_
      ((δ_apply (pb.obj G) i' h _).trans (congrArg (fun y ↦ hS'.extClass.comp
        ((pb.obj G).H'AddEquivExt n₀ U' y) h) (H'.pullback_apply pb c G n₀ a x))).symm))
  -- `Hⁿ(U, G)` is `Ext` out of `ℤ_U`, the first term of the short exact sequence of `i`, only up
  -- to unfolding; restate the class with that source so that the `Ext` lemmas below apply.
  change Ext (relativeCokernelSequence (freeYonedaSheafFunctor J) i).X₁ G n₀ at x
  -- The comparison `relativeFreeYonedaSheafToPullback` and `ℤ[a] ≫ c_U` are the components `τ₃`
  -- and `τ₁` of the morphism of short complexes `φ`, and `H'AddEquivExt` is the identity.
  change (Ext.mk₀ φ.τ₃).comp ((hS.extClass.comp x h).mapExactFunctor pb) (zero_add n₁) =
    hS'.extClass.comp ((Ext.mk₀ φ.τ₁).comp (x.mapExactFunctor pb) (zero_add n₀)) h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact hS'.mk₀_τ₃_comp_extClass_comp (hS.map_of_exact pb) φ h (x.mapExactFunctor pb)

end sequence

end

end CategoryTheory.Sheaf.relativeH'

namespace CategoryTheory.Sheaf.relativeH'

open TauCeti TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  (G : Sheaf J AddCommGrpCat.{v})
  {U V : C} (i : U ⟶ V) {U' V' : D} (i' : U' ⟶ V') (a : U' ⟶ u.obj U) (b : V' ⟶ u.obj V)
  (w : i' ≫ b = a ≫ u.map i)

/-- For a morphism of sites `u`, the pullback of relative cohomology in degree zero, read on
sections vanishing along `i` and `i'`, is the unit `G(V) ⟶ (u^* G)(u(V))` of the adjunction
`u^* ⊣ u_*` followed by restriction along `b : V' ⟶ u(V)`. -/
lemma coe_relativeExtZeroEquiv_pullback_sheafPullback (x : G.relativeH' i 0) :
    ((freeYonedaSheafSections K).relativeExtZeroEquiv _ i'
        (pullback (u.sheafPullback AddCommGrpCat.{v} J K)
          (u.freeYonedaSheafToSheafPullback J K) G i i' a b w 0 x) :
        ((u.sheafPullback AddCommGrpCat.{v} J K).obj G).obj.obj (op V')) =
      ((u.sheafPullback AddCommGrpCat.{v} J K).obj G).obj.map b.op
        (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).unit.app G).hom.app (op V)
          ((freeYonedaSheafSections J).relativeExtZeroEquiv G i x : G.obj.obj (op V))) := by
  have h := H'.cohomologyZeroSectionsEquiv_pullback_sheafPullback (K := K) u G b (toH' G i 0 x)
  rw [cohomologyZeroSectionsEquiv_apply, cohomologyZeroSectionsEquiv_apply,
    ← toH'_pullback _ _ G i i' a b w] at h
  rw [← freeYonedaSheafSectionsEquiv_addEquiv₀_toH', ← freeYonedaSheafSectionsEquiv_addEquiv₀_toH']
  -- The goal is `h` read through `H'AddEquivExt`, which is the identity.
  exact h

end CategoryTheory.Sheaf.relativeH'

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]

/-- On sections vanishing along a morphism, the comparison of relative free sheaves followed
by inverse image of a sheaf morphism is the adjunction unit followed by restriction. -/
lemma coe_relativeHomEquiv_relativeFreeYonedaSheafToPullback_comp_map
    (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
    (G : Sheaf J AddCommGrpCat.{v})
    {U V : C} (i : U ⟶ V) {U' V' : D} (i' : U' ⟶ V')
    (a : U' ⟶ u.obj U) (b : V' ⟶ u.obj V) (w : i' ≫ b = a ≫ u.map i)
    (g : relativeFreeYonedaSheaf J i ⟶ G) :
    ((freeYonedaSheafSections K).relativeHomEquiv i' _
        (relativeFreeYonedaSheafToPullback (u.sheafPullback AddCommGrpCat.{v} J K)
          (u.freeYonedaSheafToSheafPullback J K) i i' a b w ≫
            (u.sheafPullback AddCommGrpCat.{v} J K).map g) :
        ((u.sheafPullback AddCommGrpCat.{v} J K).obj G).obj.obj (op V')) =
      ((u.sheafPullback AddCommGrpCat.{v} J K).obj G).obj.map b.op
        (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).unit.app G).hom.app (op V)
          ((freeYonedaSheafSections J).relativeHomEquiv i G g : G.obj.obj (op V))) := by
  rw [FreeSheafSections.coe_relativeHomEquiv_apply,
    FreeSheafSections.coe_relativeHomEquiv_apply,
    cokernel_π_relativeFreeYonedaSheafToPullback_assoc, ← Functor.map_comp,
    freeYonedaSheafSections_equiv, freeYonedaSheafSections_equiv,
    freeYonedaSheafSectionsEquiv_naturality_left,
    freeYonedaSheafSectionsEquiv_naturality_right]
  -- The unit is valued in `u_* u^* G` over `V`, whereas the restricted section is in
  -- `u^* G` over `u(V)`; `erw` unfolds evaluation of the continuous pushforward.
  erw [Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app,
    Functor.sheafAdjunctionContinuous_unit_app_hom_app_freeYonedaSheafSectionsEquiv J K u
      (cokernel.π _ ≫ g)]

end CategoryTheory.Functor
