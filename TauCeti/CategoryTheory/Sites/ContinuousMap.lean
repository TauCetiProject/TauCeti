/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Subobject.MonoOver
public import Mathlib.Topology.Category.TopCat.Yoneda
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.CategoryTheory.Sites.VTopology
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.CategoryTheory.Sites.LocallyInjective
import TauCeti.Topology.Spectral.CompactOpenCovered

/-!
# Descent of continuous maps

Let `F : C ⥤ TopCat` be a functor, which gives an underlying space to each object of `C`, and let
`T` be a topological space. This file shows that the presheaf `X ↦ C(F X, T)`, which is Mathlib's
`ContinuousMap.yonedaPresheaf F T`, is a sheaf for a Grothendieck topology whose covering sieves
induce quotient maps, and in particular for the v-topology. For perfectoid spaces, this is the
v-sheaf attached to the topological space `T`.

Mathlib's `equalizerCondition_yonedaPresheaf` treats covers by a single map and assumes that `F`
preserves the pullbacks. Here covers are arbitrary, and points only have to lift to pullbacks.

If `G` is a topological group, then `X ↦ C(F X, G)` is a sheaf of groups under the same conditions,
functorial in `G` for continuous homomorphisms.

## Main definitions

* `ContinuousMap.yonedaSheaf F T hT`: the sheaf of sets `X ↦ C(F X, T)`, for a topological space
  `T`.
* `ContinuousMap.yonedaGrpPresheaf F G`: the presheaf of groups `X ↦ C(F X, G)`.
* `ContinuousMap.yonedaGrpSheaf F G hG`: the sheaf of groups `X ↦ C(F X, G)`.
* `ContinuousMap.yonedaGrpSheafMap`: the morphism of sheaves of groups given by a continuous
  homomorphism. It is a monomorphism if the homomorphism is injective
  (`ContinuousMap.mono_yonedaGrpSheafMap`).
* `ContinuousMap.yonedaGrpSheafIso`: the isomorphism of sheaves of groups given by an isomorphism of
  topological groups.
* `ContinuousMap.yonedaGrpSheafSubgroupSubtype hF H`: the monomorphism from `X ↦ C(F X, H)` to
  `X ↦ C(F X, G)`, for a subgroup `H` of `G`.
* `ContinuousMap.yonedaGrpSheafSubgroupLevels hF hmono`: a monotone family of subgroups of `G`, as a
  functor to the monomorphisms to `X ↦ C(F X, G)`.

## Main results

* `ContinuousMap.eq_of_forall_comp_map_eq`: two continuous maps from `F V` are equal if they are
  equal on a covering sieve of `V`.
* `ContinuousMap.isSheaf_yonedaPresheaf`: the presheaf is a sheaf for `J`, if each `J`-covering
  sieve on `X` induces a quotient map to `F X` from the disjoint union of the spaces of its arrows,
  and if two points with the same image in `F X` come from a point over both.
* `ContinuousMap.isSheaf_vTopology_yonedaPresheaf`: the presheaf is a sheaf for the v-topology, if
  all underlying spaces are locally spectral, all underlying maps are locally spectral and
  generalizing, points lift as above, and v-covers have pullbacks and are stable under base change.

## References

* P. Scholze, *Étale cohomology of diamonds*, §10, the paragraph before Definition 10.12.
-/

public section

universe w w' v u

open CategoryTheory Topology TauCeti

namespace ContinuousMap

variable {C : Type u} [Category.{v} C] {F : C ⥤ TopCat.{w}}

/-- **Descent of continuous maps.** Let `J` be a Grothendieck topology on a category `C` with an
underlying space functor `F : C ⥤ TopCat`. Suppose that for each `J`-covering sieve on `X`, the map
to `F X` from the disjoint union of the underlying spaces of its arrows is a quotient map. Suppose
also that points `y` of `F Y` and `z` of `F Z` with the same image in `F X` come from a point of an
object over `Y` and `Z`, for example of the pullback. Then `X ↦ C(F X, T)` is a `J`-sheaf for every
topological space `T`. -/
theorem isSheaf_yonedaPresheaf {J : GrothendieckTopology C}
    (hquot : ∀ ⦃X : C⦄, ∀ S ∈ J X,
      IsQuotientMap fun y : Σ f : S.arrows.uncurry, F.obj f.val.1 ↦ F.map y.1.val.2 y.2)
    (hlift : ∀ ⦃X Y Z : C⦄ (f : Y ⟶ X) (g : Z ⟶ X) (y : F.obj Y) (z : F.obj Z),
      F.map f y = F.map g z → ∃ (W : C) (p : W ⟶ Y) (q : W ⟶ Z) (t : F.obj W),
        p ≫ f = q ≫ g ∧ F.map p t = y ∧ F.map q t = z)
    (T : Type w') [TopologicalSpace T] :
    Presheaf.IsSheaf J (yonedaPresheaf F T) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  let a (f : S.arrows.uncurry) : C(F.obj f.val.1, T) := x f.val.2 f.property
  let π : C(Σ f : S.arrows.uncurry, F.obj f.val.1, F.obj X) := .sigma fun f ↦ (F.map f.val.2).hom
  have hπ : IsQuotientMap π := hquot S hS
  have ha : Function.FactorsThrough (ContinuousMap.sigma a) π := by
    rintro ⟨f, y⟩ ⟨g, z⟩ hyz
    obtain ⟨W, p, q, t, hpq, rfl, rfl⟩ := hlift f.val.2 g.val.2 y z hyz
    exact ContinuousMap.congr_fun (hx p q f.property g.property hpq) t
  refine ⟨hπ.lift (.sigma a) ha, fun Y f hf ↦ ContinuousMap.ext fun y ↦ ?_, fun b hb ↦ ?_⟩
  · exact ContinuousMap.congr_fun (hπ.lift_comp (.sigma a) ha) ⟨⟨⟨Y, f⟩, hf⟩, y⟩
  · apply (ContinuousMap.cancel_right hπ.surjective).1
    refine .trans ?_ (hπ.lift_comp (.sigma a) ha).symm
    exact ContinuousMap.ext fun ⟨f, y⟩ ↦ ContinuousMap.congr_fun (hb f.val.2 f.property) y

/-- **Continuous maps form a v-sheaf.** Let `C` be a category with an underlying space functor
`F : C ⥤ TopCat`, such that all underlying spaces are locally spectral and all underlying maps are
locally spectral and generalizing. Suppose that v-covers have pullbacks and are stable under base
change, and that points `y` of `F Y` and `z` of `F Z` with the same image in `F X` come from a point
of an object over `Y` and `Z`. Then `X ↦ C(F X, T)` is a sheaf for the v-topology, for every
topological space `T`. -/
theorem isSheaf_vTopology_yonedaPresheaf [F.vPrecoverage.HasPullbacks]
    [F.vPrecoverage.IsStableUnderBaseChange] (hF : ∀ X, IsLocallySpectralSpace (F.obj X))
    (hmap : ∀ ⦃X Y : C⦄ (f : Y ⟶ X), IsLocallySpectralMap (F.map f))
    (hgen : ∀ ⦃X Y : C⦄ (f : Y ⟶ X), GeneralizingMap (F.map f))
    (hlift : ∀ ⦃X Y Z : C⦄ (f : Y ⟶ X) (g : Z ⟶ X) (y : F.obj Y) (z : F.obj Z),
      F.map f y = F.map g z → ∃ (W : C) (p : W ⟶ Y) (q : W ⟶ Z) (t : F.obj W),
        p ≫ f = q ≫ g ∧ F.map p t = y ∧ F.map q t = z)
    (T : Type w') [TopologicalSpace T] :
    Presheaf.IsSheaf F.vTopology (yonedaPresheaf F T) :=
  isSheaf_yonedaPresheaf (fun X _ hS ↦
    isQuotientMap_sigma_of_isCompactOpenCovered (hF X) (fun _ ↦ hF _) (fun _ ↦ hmap _)
      (fun _ ↦ hgen _) fun U hUo hUc ↦
        Functor.mem_vPrecoverage_iff.1 (Functor.mem_vTopology_iff.1 hS) ⟨U, hUo⟩ hUc) hlift T

variable (F) in
/-- The sheaf of sets `X ↦ C(F X, T)`, for a topological space `T`, if the presheaf
`ContinuousMap.yonedaPresheaf F T` is a sheaf. -/
@[expose, simps]
def yonedaSheaf {J : GrothendieckTopology C} (T : Type w') [TopologicalSpace T]
    (hT : Presheaf.IsSheaf J (yonedaPresheaf F T)) : Sheaf J (Type (max w w')) where
  obj := yonedaPresheaf F T
  property := hT

/-- Restriction along `a` in `yonedaSheaf F T hT` is precomposition with `F a`. -/
@[simp]
theorem yonedaSheaf_obj_map_apply {J : GrothendieckTopology C} {T : Type w'} [TopologicalSpace T]
    (hT : Presheaf.IsSheaf J (yonedaPresheaf F T)) {X Y : Cᵒᵖ} (a : X ⟶ Y)
    (f : C(F.obj X.unop, T)) :
    (yonedaSheaf F T hT).obj.map a f = f.comp (F.map a.unop).hom :=
  (rfl)

/-- **Continuous maps are equal if they are equal locally.** Let `X ↦ C(F X, T)` be a separated
presheaf, for example a sheaf. Two continuous maps from `F V` to `T` are equal if their composites
with `F f` are equal for all `f` in a covering sieve of `V`. -/
theorem eq_of_forall_comp_map_eq {J : GrothendieckTopology C} {T : Type w'} [TopologicalSpace T]
    (hT : Presheaf.IsSeparated J (yonedaPresheaf F T)) {V : C} {S : Sieve V} (hS : S ∈ J V)
    {φ ψ : C(F.obj V, T)}
    (h : ∀ ⦃W : C⦄ (f : W ⟶ V), S f → φ.comp (F.map f).hom = ψ.comp (F.map f).hom) : φ = ψ :=
  -- Restriction along `f` in `yonedaPresheaf F T` is, by definition, composition with `F.map f`.
  hT V S hS φ ψ h

section Group

variable (F) (G H : Type w') [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {J : GrothendieckTopology C}

/-- The presheaf of groups `X ↦ C(F X, G)`, for a topological group `G`, with pointwise
multiplication. Its underlying presheaf of sets is `ContinuousMap.yonedaPresheaf F G`. -/
@[expose, simps obj]
def yonedaGrpPresheaf : Cᵒᵖ ⥤ GrpCat.{max w w'} where
  obj X := .of C(F.obj X.unop, G)
  map f := GrpCat.ofHom (compMonoidHom' (F.map f.unop).hom)

/-- The sheaf of groups `X ↦ C(F X, G)`, for a topological group `G`, if the presheaf of sets
`X ↦ C(F X, G)` is a sheaf. -/
@[expose, simps]
def yonedaGrpSheaf (hG : Presheaf.IsSheaf J (yonedaPresheaf F G)) :
    Sheaf J GrpCat.{max w w'} where
  obj := yonedaGrpPresheaf F G
  property := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat) hG

variable {F G H}

/-- Restriction along `a` in `yonedaGrpPresheaf F G` is precomposition with `F a`. -/
@[simp]
theorem yonedaGrpPresheaf_map_apply {X Y : Cᵒᵖ} (a : X ⟶ Y) (f : C(F.obj X.unop, G))
    (y : F.obj Y.unop) :
    DFunLike.coe (F := C(F.obj Y.unop, G)) ((yonedaGrpPresheaf F G).map a f) y =
      f (F.map a.unop y) :=
  (rfl)

/-- Restriction along `a` in `yonedaGrpSheaf F G hG` is precomposition with `F a`. -/
@[simp]
theorem yonedaGrpSheaf_obj_map_apply (hG : Presheaf.IsSheaf J (yonedaPresheaf F G)) {X Y : Cᵒᵖ}
    (a : X ⟶ Y) (f : C(F.obj X.unop, G)) (y : F.obj Y.unop) :
    DFunLike.coe (F := C(F.obj Y.unop, G)) ((yonedaGrpSheaf F G hG).obj.map a f) y =
      f (F.map a.unop y) :=
  yonedaGrpPresheaf_map_apply a f y

/-- The morphism of sheaves of groups from `X ↦ C(F X, G)` to `X ↦ C(F X, H)` given by composition
with a continuous homomorphism `φ : G → H`. -/
def yonedaGrpSheafMap (hG : Presheaf.IsSheaf J (yonedaPresheaf F G))
    (hH : Presheaf.IsSheaf J (yonedaPresheaf F H)) (φ : G →ₜ* H) :
    yonedaGrpSheaf F G hG ⟶ yonedaGrpSheaf F H hH where
  hom :=
    { app X := GrpCat.ofHom (MonoidHom.compLeftContinuous (F.obj X.unop) (φ : G →* H) φ.continuous)
      naturality _ _ _ := rfl }

/-- The morphism `yonedaGrpSheafMap hG hH φ` is postcomposition with `φ` on sections. -/
@[simp]
theorem yonedaGrpSheafMap_hom_app_apply (hG : Presheaf.IsSheaf J (yonedaPresheaf F G))
    (hH : Presheaf.IsSheaf J (yonedaPresheaf F H)) (φ : G →ₜ* H) (X : Cᵒᵖ)
    (f : C(F.obj X.unop, G)) (x : F.obj X.unop) :
    DFunLike.coe (F := C(F.obj X.unop, H)) ((yonedaGrpSheafMap hG hH φ).hom.app X f) x = φ (f x) :=
  (rfl)

/-- The identity homomorphism induces the identity morphism. -/
@[simp]
theorem yonedaGrpSheafMap_id (hG : Presheaf.IsSheaf J (yonedaPresheaf F G)) :
    yonedaGrpSheafMap hG hG (ContinuousMonoidHom.id G) = 𝟙 (yonedaGrpSheaf F G hG) :=
  (rfl)

/-- The morphism induced by a composite of homomorphisms is the composite of the induced
morphisms. -/
@[reassoc]
theorem yonedaGrpSheafMap_comp {K : Type w'} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hG : Presheaf.IsSheaf J (yonedaPresheaf F G)) (hH : Presheaf.IsSheaf J (yonedaPresheaf F H))
    (hK : Presheaf.IsSheaf J (yonedaPresheaf F K)) (φ : G →ₜ* H) (ψ : H →ₜ* K) :
    yonedaGrpSheafMap hG hK (ψ.comp φ) =
      yonedaGrpSheafMap hG hH φ ≫ yonedaGrpSheafMap hH hK ψ :=
  (rfl)

/-- An isomorphism of topological groups `e : G ≃ₜ* H` induces an isomorphism from the sheaf of
groups `X ↦ C(F X, G)` to `X ↦ C(F X, H)`. -/
@[expose, simps]
def yonedaGrpSheafIso (hG : Presheaf.IsSheaf J (yonedaPresheaf F G))
    (hH : Presheaf.IsSheaf J (yonedaPresheaf F H)) (e : G ≃ₜ* H) :
    yonedaGrpSheaf F G hG ≅ yonedaGrpSheaf F H hH where
  hom := yonedaGrpSheafMap hG hH e.toContinuousMonoidHom
  inv := yonedaGrpSheafMap hH hG e.symm.toContinuousMonoidHom
  hom_inv_id := by
    rw [← yonedaGrpSheafMap_comp, ← yonedaGrpSheafMap_id]
    congr
    ext x
    simp
  inv_hom_id := by
    rw [← yonedaGrpSheafMap_comp, ← yonedaGrpSheafMap_id]
    congr
    ext x
    simp

/-- Composition with an injective continuous homomorphism is a monomorphism of sheaves. -/
theorem mono_yonedaGrpSheafMap (hG : Presheaf.IsSheaf J (yonedaPresheaf F G))
    (hH : Presheaf.IsSheaf J (yonedaPresheaf F H)) {φ : G →ₜ* H} (hφ : Function.Injective φ) :
    Mono (yonedaGrpSheafMap hG hH φ) :=
  Sheaf.mono_of_injective _ fun X f g hfg ↦ ContinuousMap.ext fun x ↦ hφ <|
    (yonedaGrpSheafMap_hom_app_apply hG hH φ X f x).symm.trans <|
      (ContinuousMap.congr_fun hfg x).trans (yonedaGrpSheafMap_hom_app_apply hG hH φ X g x)

section Subgroup

variable (hF : ∀ (T : Type w') [TopologicalSpace T], Presheaf.IsSheaf J (yonedaPresheaf F T))

/-- The inclusion of the sheaf of groups `X ↦ C(F X, H)` into `X ↦ C(F X, G)`, for a subgroup `H` of
a topological group `G`. -/
abbrev yonedaGrpSheafSubgroupSubtype (H : Subgroup G) :
    yonedaGrpSheaf F H (hF H) ⟶ yonedaGrpSheaf F G (hF G) :=
  yonedaGrpSheafMap (hF H) (hF G) (ContinuousMonoidHom.subgroupSubtype H)

instance mono_yonedaGrpSheafSubgroupSubtype (H : Subgroup G) :
    Mono (yonedaGrpSheafSubgroupSubtype hF H) :=
  mono_yonedaGrpSheafMap _ _ H.subtype_injective

/-- For subgroups `H ≤ H'` of `G`, the inclusion of `X ↦ C(F X, H)` into `X ↦ C(F X, H')` is a
monomorphism. -/
instance mono_yonedaGrpSheafMap_subgroupInclusion {H H' : Subgroup G} (h : H ≤ H')
    (h₁ : Presheaf.IsSheaf J (yonedaPresheaf F H)) (h₂ : Presheaf.IsSheaf J (yonedaPresheaf F H')) :
    Mono (yonedaGrpSheafMap h₁ h₂ (ContinuousMonoidHom.subgroupInclusion h)) :=
  mono_yonedaGrpSheafMap _ _ fun x y hxy ↦ Subgroup.inclusion_injective h <| by
    simpa only [ContinuousMonoidHom.subgroupInclusion_apply] using hxy

/-- A monotone family of subgroups `H j` of `G`, as a functor to the monomorphisms to
`X ↦ C(F X, G)`. -/
@[expose, simps]
def yonedaGrpSheafSubgroupLevels {ι : Type*} [Preorder ι] {H : ι → Subgroup G}
    (hmono : Monotone H) : ι ⥤ MonoOver (yonedaGrpSheaf F G (hF G)) where
  obj j := .mk (yonedaGrpSheafSubgroupSubtype hF (H j))
  map a := MonoOver.homMk
    (yonedaGrpSheafMap (hF _) (hF _) (ContinuousMonoidHom.subgroupInclusion (hmono a.le))) <| by
    simp [← yonedaGrpSheafMap_comp]

end Subgroup

end Group

end ContinuousMap
