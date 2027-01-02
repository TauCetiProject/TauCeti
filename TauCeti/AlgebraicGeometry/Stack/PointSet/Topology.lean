/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Immersion
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf.SchemeMap
public import TauCeti.AlgebraicGeometry.Stack.PointSet.OfHom
import TauCeti.AlgebraicGeometry.Stack.DeligneMumford
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct
import TauCeti.Topology.Maps.OpenQuotient

/-!
# The topological space of an algebraic stack

The set of points `|X| = SchPseudofunctor.pointSet X` of an algebraic stack carries a topology for
which every smooth atlas `h_U ⟶ X` induces a quotient map `U → |X|` (Stacks, Lemma 100.4.7 (04XL)
and Definition 100.4.8 (04Y8)). Here it is defined without choosing an atlas: a subset of `|X|` is
open if its inverse image under `U → |X|` is open for every morphism `h_U ⟶ X` from a scheme. A
smooth atlas then induces an open quotient map, so the topology is the quotient topology of any one
atlas, and any two atlases give the same topology.

The definition makes sense for every pseudofunctor `X` on schemes, and `|X|` is functorial in `X`,
with 2-isomorphic morphisms inducing the same map. For the stack of an algebraic space `F` it gives
the topological space `|F| = Spaces.pointSet F`, and for the stack of a scheme `U` that of `U`.

Openness on points is proved for every morphism `f : X ⟶ Y` which is representable by algebraic
spaces and whose base changes are étale locally universally open: the inverse image in a scheme `T`
over `Y` of the image of an open subset of `|X|` is the image of an open subset of a scheme `W` that
is open over `T` and surjective onto `T ×_Y X`. The same argument shows that a morphism whose base
changes are covered in this way by closed morphisms of schemes is closed on points.

An immersion `f : X ⟶ Y` induces a homeomorphism of `|X|` onto a locally closed subset of `|Y|`
when `Y` has a smooth atlas, for instance when `Y` is an algebraic stack, and a closed immersion or
an open immersion of arbitrary stacks in groupoids induces a closed or open embedding (Stacks, Lemma
100.9.6). For an immersion, the base change of `f` along a smooth atlas `h_U ⟶ Y` is an
immersion of schemes `V ⟶ U`, and the square formed by `V → U`, `|X| → |Y|` and the two open
quotient maps `V → |X|`, `U → |Y|` transfers the topological properties of `V → U` to `|f|`.

## Main definitions

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.instTopologicalSpacePointSet`: the topology of `|X|`.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.points`: the topological space `|X|`, with
  `SchPseudofunctor.points.map` the continuous map induced by a morphism.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.homeomorphOfStack`,
  `TauCeti.AlgebraicGeometry.SchPseudofunctor.schemeHomeomorphPointSet`: agreement with the
  topological space of an algebraic space and of a scheme.

## Main results

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.pointSetMap_surjective_iff`: a morphism representable
  by algebraic spaces is surjective exactly when it is surjective on points.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.subsingleton_pointSet`,
  `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.surjectiveOnPoints_of_subsingleton`: surjective
  morphisms and stacks with at most one point.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.isOpenMap_pointSetMap`: étale locally universally open
  morphisms are open on points.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.exists_chart_twoFiberProduct`,
  `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.exists_chart_twoFiberProduct_ofScheme`: étale
  charts of base changes to schemes, with points over given points of the two factors.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.exists_chart_twoFiberProduct_of_point`: every
  point of the source of a morphism representable by algebraic spaces lies on an étale chart of a
  base change to a scheme.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.isOpenQuotientMap`: a smooth atlas induces an open
  quotient map on points.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.topologicalSpace_eq_coinduced`: the topology of `|X|` is
  the quotient topology of any smooth atlas.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.isOpenQuotientMap_pointSetMap_fst`: this persists after
  every base change `Y ⟶ X` of the atlas.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsOpenImmersion.isOpenEmbedding_pointSetMap`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsClosedImmersion.isClosedEmbedding_pointSetMap`:
  open and closed immersions are open and closed embeddings on points.
* `StackInGroupoids.Hom.IsImmersion.isClosedImmersion_iff_isClosed_range_pointSetMap`:
  an immersion is closed exactly when its image on points is closed.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsImmersion.isEmbedding_pointSetMap`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsImmersion.isLocallyClosed_range_pointSetMap`:
  an immersion into a stack with a smooth atlas is an embedding on points with locally closed image.

## References

* [Stacks Project, Lemma 100.4.5](https://stacks.math.columbia.edu/tag/04XJ)
* [Stacks Project, Lemma 100.4.7](https://stacks.math.columbia.edu/tag/04XL)
* [Stacks Project, Definition 100.4.8](https://stacks.math.columbia.edu/tag/04Y8)
* [Stacks Project, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite Topology
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids

universe u

variable {X Y Z : SchPseudofunctor.{u}} {U : Scheme.{u}}

/-! ### The topology -/

/-- The topology on the points of `X`: a set is open if its inverse image in every scheme `U` with a
morphism `h_U ⟶ X` is open. By `SmoothAtlas.topologicalSpace_eq_coinduced`, for an algebraic stack
this is the quotient topology of any smooth atlas (Stacks, Definition 100.4.8 (04Y8)). -/
instance instTopologicalSpacePointSet (X : SchPseudofunctor.{u}) : TopologicalSpace X.pointSet :=
  ⨆ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X),
    .coinduced (pointSetOfHom a) inferInstance

theorem isOpen_pointSet_iff {W : Set X.pointSet} :
    IsOpen W ↔ ∀ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X),
      IsOpen (pointSetOfHom a ⁻¹' W) := by
  unfold instTopologicalSpacePointSet
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A set of points of `X` is closed exactly when its inverse image in every scheme `U` with a
morphism `h_U ⟶ X` is closed. -/
theorem isClosed_pointSet_iff {W : Set X.pointSet} :
    IsClosed W ↔ ∀ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X),
      IsClosed (pointSetOfHom a ⁻¹' W) := by
  simp only [← isOpen_compl_iff, isOpen_pointSet_iff, Set.preimage_compl]

@[continuity, fun_prop]
theorem continuous_pointSetOfHom (a : (ofScheme U).toSchPseudofunctor ⟶ X) :
    Continuous (pointSetOfHom a) :=
  continuous_def.2 fun _ hW ↦ isOpen_pointSet_iff.1 hW U a

/-- A function on `|X|` is continuous if and only if its composite with `U → |X|` is continuous for
every morphism `h_U ⟶ X` from a scheme. -/
theorem continuous_pointSet_iff {S : Type*} [TopologicalSpace S] {f : X.pointSet → S} :
    Continuous f ↔ ∀ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X),
      Continuous (f ∘ pointSetOfHom a) :=
  ⟨fun hf _ a ↦ hf.comp (continuous_pointSetOfHom a), fun hf ↦ continuous_def.2 fun _ hW ↦
    isOpen_pointSet_iff.2 fun U a ↦ hW.preimage (hf U a)⟩

@[continuity, fun_prop]
theorem continuous_pointSetMap (f : X ⟶ Y) : Continuous (pointSetMap f) :=
  continuous_pointSet_iff.2 fun _ a ↦ by
    simpa only [Function.comp_def, pointSetMap_pointSetOfHom] using continuous_pointSetOfHom (a ≫ f)

/-- A morphism whose components are equivalences induces a homeomorphism on points. -/
def pointSetHomeomorphOfIsEquivalence (f : X ⟶ Y) [∀ S, (f.app S).toFunctor.IsEquivalence] :
    X.pointSet ≃ₜ Y.pointSet where
  toFun := pointSetMap f
  invFun := pointSetMap f.equivalenceOfIsEquivalence.inv
  left_inv p := by
    have h := congrFun (pointSetMap_eq_of_iso f.equivalenceOfIsEquivalence.unit) p
    rw [pointSetMap_id] at h
    exact (h.trans (congrFun (pointSetMap_comp _ _) p)).symm
  right_inv p := by
    have h := congrFun (pointSetMap_eq_of_iso f.equivalenceOfIsEquivalence.counit) p
    rw [pointSetMap_id] at h
    exact (congrFun (pointSetMap_comp _ _) p).symm.trans h
  continuous_toFun := continuous_pointSetMap _
  continuous_invFun := continuous_pointSetMap _

@[simp]
theorem coe_pointSetHomeomorphOfIsEquivalence (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] :
    ⇑(pointSetHomeomorphOfIsEquivalence f) = pointSetMap f :=
  (rfl)

@[simp]
theorem coe_pointSetHomeomorphOfIsEquivalence_symm (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] :
    ⇑(pointSetHomeomorphOfIsEquivalence f).symm = pointSetMap f.equivalenceOfIsEquivalence.inv :=
  (rfl)

end TauCeti.AlgebraicGeometry.SchPseudofunctor

/-! ### Algebraic spaces and schemes -/

namespace TauCeti.AlgebraicGeometry.Spaces.pointSet

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

/-- The topological space of the stack of an fppf sheaf `F`, for instance an algebraic space, is
that of `F`. -/
def homeomorphOfStack (F : Sheaf Scheme.fppfTopology.{u} (Type u)) :
    (ofSheaf F).toSchPseudofunctor.pointSet ≃ₜ pointSet F.obj where
  toEquiv := ofStackEquiv F
  continuous_toFun := continuous_pointSet_iff.2 fun U a ↦ by
    obtain ⟨α, rfl⟩ := exists_ofSheafMap_eq (F := Scheme.fppfTopology.yoneda.obj U) a
    exact (continuous_ofHom α.hom).congr fun u ↦ (ofStackEquiv_pointSetOfHom α u).symm
  continuous_invFun := continuous_iff.2 fun U a ↦ by
    let α : Scheme.fppfTopology.yoneda.obj U ⟶ F := ⟨a⟩
    refine (continuous_pointSetOfHom (X := (ofSheaf F).toSchPseudofunctor) (U := U)
      (ofSheafMap α)).congr fun u ↦ ?_
    exact ((ofStackEquiv F).symm_apply_eq.2 (ofStackEquiv_pointSetOfHom α u).symm).symm

@[simp]
theorem homeomorphOfStack_apply {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (p : (ofSheaf F).toSchPseudofunctor.pointSet) : homeomorphOfStack F p = ofStackEquiv F p :=
  (rfl)

end TauCeti.AlgebraicGeometry.Spaces.pointSet

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids

universe u

variable {X Y Z : SchPseudofunctor.{u}} {U : Scheme.{u}}

/-- The topological space of the stack of a scheme `U` is that of `U`. -/
def schemeHomeomorphPointSet (U : Scheme.{u}) : U ≃ₜ (ofScheme U).toSchPseudofunctor.pointSet where
  toEquiv := schemeEquivPointSet U
  continuous_toFun := (continuous_pointSetOfHom (𝟙 _)).congr pointSetOfHom_id
  continuous_invFun := continuous_pointSet_iff.2 fun V a ↦ by
    obtain ⟨g, rfl⟩ := exists_ofSheafMap_yoneda_map_eq a
    exact g.continuous.congr fun v ↦
      ((schemeEquivPointSet U).symm_apply_eq.2 (pointSetOfHom_ofSheafMap_yoneda_map g v)).symm

@[simp]
theorem coe_schemeHomeomorphPointSet (U : Scheme.{u}) :
    ⇑(schemeHomeomorphPointSet U) = schemeEquivPointSet U :=
  (rfl)

/-! ### Surjective and open morphisms -/

/-- A morphism of fppf sheaves is surjective on points exactly when the morphism of their stacks
is. -/
theorem pointSetMap_ofSheafMap_surjective_iff {F G : Sheaf Scheme.fppfTopology.{u} (Type u)}
    {α : F ⟶ G} : Function.Surjective (pointSetMap (X := (ofSheaf F).toSchPseudofunctor)
      (Y := (ofSheaf G).toSchPseudofunctor) (ofSheafMap α)) ↔
        Spaces.SurjectiveOnPoints α.hom := by
  have h := funext (Spaces.pointSet.ofStackEquiv_pointSetMap α)
  refine (Equiv.comp_surjective _ (Spaces.pointSet.ofStackEquiv G)).symm.trans ?_
  rw [Spaces.SurjectiveOnPoints.iff_surjective_map,
    ← (Spaces.pointSet.ofStackEquiv F).surjective.of_comp_iff]
  exact iff_of_eq (congrArg _ h)

/-- A morphism of schemes is surjective exactly when the morphism of stacks is surjective on
points. -/
@[simp]
theorem pointSetMap_ofSchemeMap_surjective_iff {V : Scheme.{u}} {g : U ⟶ V} :
    Function.Surjective (pointSetMap (ofSchemeMap g)) ↔ Function.Surjective g :=
  pointSetMap_ofSheafMap_surjective_iff.trans
    (Spaces.SurjectiveOnPoints.yoneda_map_iff.trans (surjective_iff g))

/-- **Surjectivity on points**. A morphism `f : X ⟶ Y` representable by
algebraic spaces is surjective, meaning that its base changes to schemes are, exactly when it is
surjective on points. -/
theorem pointSetMap_surjective_iff {f : X ⟶ Y} (hf : IsRepresentableBySpaces f) :
    Function.Surjective (pointSetMap f) ↔ RepresentableProperty Spaces.SurjectiveOnPoints f := by
  constructor
  · refine fun h ↦ (representableProperty_iff _ f).2 ⟨hf, fun T y F φ α _ hα ↦ ?_⟩
    have h' := (pointSetMap_fst_surjective y h).comp
      (pointSetMap_bijective_of_isEquivalence φ).surjective
    rw [← pointSetMap_comp, hα] at h'
    exact pointSetMap_ofSheafMap_surjective_iff.1 h'
  · intro h q
    obtain ⟨T, y, t, rfl⟩ := exists_pointSetOfHom_eq q
    obtain ⟨F, φ, α, -, -, hα, hs⟩ := (representableProperty_iff_forall_exists f).1 h y
    obtain ⟨r, hr⟩ := pointSetMap_ofSheafMap_surjective_iff.2 hs (schemeEquivPointSet T t)
    have hr' : pointSetMap (twoFiberProduct.fst.{u + 1, u} y f) (pointSetMap φ r) =
        schemeEquivPointSet T t :=
      (congrFun (pointSetMap_comp φ _) r).symm.trans
        ((congrArg (fun g ↦ pointSetMap g r) hα).trans hr)
    refine ⟨_, (pointSetMap_fst_eq_pointSetMap_snd y f (pointSetMap φ r)).symm.trans ?_⟩
    rw [hr', pointSetMap_schemeEquivPointSet]

/-- If there is a surjective morphism `p : X ⟶ Y` from a stack with at most one point, for instance
from the spectrum of a field, then `|Y|` has at most one point. -/
theorem _root_.TauCeti.AlgebraicGeometry.RepresentableProperty.subsingleton_pointSet
    [Subsingleton X.pointSet] {p : X ⟶ Y}
    (hp : RepresentableProperty Spaces.SurjectiveOnPoints p) : Subsingleton Y.pointSet :=
  ((pointSetMap_surjective_iff hp.isRepresentableBySpaces).2 hp).subsingleton

/-- If `|Y|` has at most one point, every morphism `f : X ⟶ Y` representable by algebraic spaces
from a stack with a point is surjective. -/
theorem _root_.TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.surjectiveOnPoints_of_subsingleton
    [Subsingleton Y.pointSet] [Nonempty X.pointSet] {f : X ⟶ Y} (hf : IsRepresentableBySpaces f) :
    RepresentableProperty Spaces.SurjectiveOnPoints f :=
  (pointSetMap_surjective_iff hf).1 (Function.surjective_to_subsingleton _)

/-- A smooth atlas is surjective on points. -/
theorem _root_.TauCeti.AlgebraicGeometry.SmoothAtlas.pointSetOfHom_surjective
    {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) :
    Function.Surjective (pointSetOfHom a) :=
  pointSetOfHom_surjective_iff.2
    ((pointSetMap_surjective_iff ha.surjective.isRepresentableBySpaces).2 ha.surjective)

/-- **Images on points through a cover of a base change.** Let `f : X ⟶ Y` be a morphism,
`y : h_T ⟶ Y` a morphism from a scheme, and `W` a scheme over `T ×_Y X` which is surjective on
points, with structure map `h : W ⟶ T`. Then the inverse image in `T` of the image of `S ⊆ |X|` is
the image under `h` of the inverse image of `S` in `W`. -/
theorem preimage_pointSetOfHom_image_pointSetMap {f : X ⟶ Y} {T W : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ Y) (h : W ⟶ T)
    (ψ : (ofScheme W).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f)
    (hψ : Function.Surjective (pointSetMap ψ))
    (e : ψ ≫ twoFiberProduct.fst.{u + 1, u} y f ≅ ofSheafMap (Scheme.fppfTopology.yoneda.map h))
    (S : Set X.pointSet) :
    pointSetOfHom y ⁻¹' (pointSetMap f '' S) =
      h '' (pointSetOfHom (ψ ≫ twoFiberProduct.snd.{u + 1, u} y f) ⁻¹' S) := by
  have hfst (w : W) : pointSetMap (twoFiberProduct.fst.{u + 1, u} y f) (pointSetOfHom ψ w) =
      schemeEquivPointSet T (h w) := by
    rw [pointSetMap_pointSetOfHom, pointSetOfHom_eq_of_iso e]
    exact pointSetOfHom_ofSheafMap_yoneda_map h w
  ext t
  rw [Set.mem_preimage, ← pointSetMap_schemeEquivPointSet, ← Set.mem_preimage,
    ← image_pointSetMap_fst_preimage_snd]
  constructor
  · rintro ⟨r, hr, hrt⟩
    obtain ⟨w, rfl⟩ := pointSetOfHom_surjective_iff.2 hψ r
    refine ⟨w, ?_, (schemeEquivPointSet T).injective ((hfst w).symm.trans hrt)⟩
    rwa [Set.mem_preimage, pointSetMap_pointSetOfHom] at hr
  · rintro ⟨w, hw, rfl⟩
    refine ⟨pointSetOfHom ψ w, ?_, hfst w⟩
    rwa [Set.mem_preimage, pointSetMap_pointSetOfHom]

/-- If the base change `U ×_Y X ⟶ U` of `f : X ⟶ Y` along `a : h_U ⟶ Y` is represented by a morphism
of schemes `g : V ⟶ U`, then the inverse image under `U → |Y|` of the image of `f` is the image
of `g`. -/
theorem preimage_pointSetOfHom_range_pointSetMap {f : X ⟶ Y}
    {a : (ofScheme U).toSchPseudofunctor ⟶ Y} {V : Scheme.{u}}
    {g : V ⟶ U}
    {φ : (ofScheme V).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} a f}
    [∀ S, (φ.app S).toFunctor.IsEquivalence]
    (hφ : φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} a f =
      ofSheafMap (Scheme.fppfTopology.yoneda.map g)) :
    pointSetOfHom a ⁻¹' Set.range (pointSetMap f) = Set.range g := by
  simpa only [Set.image_univ, Set.preimage_univ] using preimage_pointSetOfHom_image_pointSetMap a g
    φ (pointSetMap_bijective_of_isEquivalence φ).surjective (eqToIso hφ) .univ

/-- **A criterion for openness on points.** Let `f : X ⟶ Y` be a morphism such that for every scheme
`T` over `Y` there are a scheme `W` over `T ×_Y X`, surjective on points, whose structure map
`h : W ⟶ T` is open. Then `f` is open on points: the inverse image in `T` of the image of `S ⊆ |X|`
is the image under `h` of the inverse image of `S` in `W`. -/
theorem isOpenMap_pointSetMap_of_forall_exists {f : X ⟶ Y}
    (H : ∀ ⦃T : Scheme.{u}⦄ (y : (ofScheme T).toSchPseudofunctor ⟶ Y),
      ∃ (W : Scheme.{u}) (h : W ⟶ T)
        (ψ : (ofScheme W).toSchPseudofunctor ⟶
          Stack.twoFiberProduct.{u + 1, u} y f),
        IsOpenMap h ∧ Function.Surjective (pointSetMap ψ) ∧
          Nonempty (ψ ≫ twoFiberProduct.fst.{u + 1, u} y f ≅
            ofSheafMap (Scheme.fppfTopology.yoneda.map h))) :
    IsOpenMap (pointSetMap f) := by
  refine fun S hS ↦ isOpen_pointSet_iff.2 fun T y ↦ ?_
  obtain ⟨W, h, ψ, hh, hψ, ⟨e⟩⟩ := H y
  rw [preimage_pointSetOfHom_image_pointSetMap y h ψ hψ e]
  exact hh _ (hS.preimage (continuous_pointSetOfHom _))

/-- **A criterion for closedness on points.** Let `f : X ⟶ Y` be a morphism such that for every
scheme `T` over `Y` there are a scheme `W` over `T ×_Y X`, surjective on points, whose structure map
`h : W ⟶ T` is closed. Then `f` is closed on points. -/
theorem isClosedMap_pointSetMap_of_forall_exists {f : X ⟶ Y}
    (H : ∀ ⦃T : Scheme.{u}⦄ (y : (ofScheme T).toSchPseudofunctor ⟶ Y),
      ∃ (W : Scheme.{u}) (h : W ⟶ T)
        (ψ : (ofScheme W).toSchPseudofunctor ⟶
          Stack.twoFiberProduct.{u + 1, u} y f),
        IsClosedMap h ∧ Function.Surjective (pointSetMap ψ) ∧
          Nonempty (ψ ≫ twoFiberProduct.fst.{u + 1, u} y f ≅
            ofSheafMap (Scheme.fppfTopology.yoneda.map h))) :
    IsClosedMap (pointSetMap f) := by
  refine fun S hS ↦ isClosed_pointSet_iff.2 fun T y ↦ ?_
  obtain ⟨W, h, ψ, hh, hψ, ⟨e⟩⟩ := H y
  rw [preimage_pointSetOfHom_image_pointSetMap y h ψ hψ e]
  exact hh _ (hS.preimage (continuous_pointSetOfHom _))

/-- A morphism representable by algebraic spaces whose base changes to schemes are étale locally
universally open, for instance a smooth morphism, is open on points. -/
theorem isOpenMap_pointSetMap {f : X ⟶ Y}
    (hf : RepresentableProperty (Spaces.EtaleLocal @UniversallyOpen) f) :
    IsOpenMap (pointSetMap f) := by
  have : (Spaces.EtaleLocal @UniversallyOpen.{u}).RespectsIso := Spaces.EtaleLocal.respectsIso _
  refine isOpenMap_pointSetMap_of_forall_exists fun T y ↦ ?_
  obtain ⟨F, φ, α, -, _, hα, hs⟩ := (representableProperty_iff_forall_exists f).1 hf y
  obtain ⟨W, V, w, b, h, hw, hb, hwb, hh⟩ := Spaces.EtaleLocal.iff_exists_square.1 hs
  obtain ⟨b, rfl⟩ := yoneda.map_surjective b
  have : Etale b := MorphismProperty.relative_map_iff.1 hb
  let w' : Scheme.fppfTopology.yoneda.obj W ⟶ F := ⟨w⟩
  let ψ : (ofScheme W).toSchPseudofunctor ⟶ (ofSheaf F).toSchPseudofunctor := ofSheafMap w'
  have hhb : w' ≫ α = Scheme.fppfTopology.yoneda.map (h ≫ b) :=
    Sheaf.hom_ext (hwb.trans (yoneda.map_comp h b).symm)
  refine ⟨W, h ≫ b, ψ ≫ φ, ?_, ?_, ⟨?_⟩⟩
  · exact (h ≫ b).isOpenMap
  · rw [pointSetMap_comp]
    refine (pointSetMap_bijective_of_isEquivalence φ).surjective.comp ?_
    refine pointSetMap_ofSheafMap_surjective_iff.2
      (Spaces.SurjectiveOnPoints.iff_surjective_map.2 fun p ↦ ?_)
    obtain ⟨x, rfl⟩ := hw.ofHom_surjective p
    exact ⟨Spaces.pointSet.ofHom (𝟙 _) x, by simp [w']⟩
  · exact (α_ _ _ _) ≪≫ whiskerLeftIso ψ (eqToIso hα) ≪≫ (ofSheafMapComp w' α).symm ≪≫
      eqToIso (congrArg ofSheafMap hhb)

/-- **Étale charts of a base change.** Let `f : X ⟶ Y` be representable by algebraic spaces and let
`y : h_T ⟶ Y` be a morphism from a scheme. Some étale chart `W` of `T ×_Y X` has a point over every
pair of points of `T` and `X` with the same image in `Y`. -/
theorem _root_.TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.exists_chart_twoFiberProduct
    {f : X ⟶ Y} (hf : IsRepresentableBySpaces f) {T : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ Y) :
    ∃ (W : Scheme.{u})
      (ψ : (ofScheme W).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} y f)
      (h : W ⟶ T), RepresentableProperty Spaces.IsEtaleSpace ψ ∧
        ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} y f =
          ofSheafMap (Scheme.fppfTopology.yoneda.map h) ∧
        ∀ (t : T) (p : X.pointSet), pointSetOfHom y t = pointSetMap f p →
          ∃ w : W, h w = t ∧
            pointSetOfHom (ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} y f) w = p := by
  obtain ⟨W, ψ, hψ⟩ := ((isRepresentableBySpaces_iff f).1 hf y).exists_etaleAtlas
  obtain ⟨h, e⟩ := exists_ofSheafMap_yoneda_map_eq
    (ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} y f)
  refine ⟨W, ψ, h, hψ.etale, e, fun t p htp ↦ ?_⟩
  obtain ⟨r, hr₁, hr₂⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq y f
    (p := schemeEquivPointSet T t) (q := p) (by rw [pointSetMap_schemeEquivPointSet, htp])
  obtain ⟨w, rfl⟩ := hψ.smoothAtlas.pointSetOfHom_surjective r
  rw [pointSetMap_pointSetOfHom] at hr₁ hr₂
  exact ⟨w, pointSetOfHom_ofSheafMap_yoneda_map_eq_iff.1
    ((congrArg (pointSetOfHom · w) e.symm).trans hr₁), hr₂⟩

/-- Every point of `X` lies on an étale chart of a base change of `f`. -/
theorem
    _root_.TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.exists_chart_twoFiberProduct_of_point
    {f : X ⟶ Y} (hf : IsRepresentableBySpaces f) (p : X.pointSet) :
    ∃ (T : Scheme.{u}) (y : (ofScheme T).toSchPseudofunctor ⟶ Y) (W : Scheme.{u}) (h : W ⟶ T)
      (ψ : (ofScheme W).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} y f) (w : W),
      RepresentableProperty Spaces.IsEtaleSpace ψ ∧
        ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} y f =
            ofSheafMap (Scheme.fppfTopology.yoneda.map h) ∧
          pointSetOfHom (ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} y f) w = p := by
  obtain ⟨T, y, t, ht⟩ := exists_pointSetOfHom_eq (pointSetMap f p)
  obtain ⟨W, ψ, h, hψ, e, hW⟩ := hf.exists_chart_twoFiberProduct y
  obtain ⟨w, -, hw⟩ := hW t p ht
  exact ⟨T, y, W, h, ψ, w, hψ, e, hw⟩

/-- **Étale charts of a fibre product of schemes over a stack.** Let `a : h_U ⟶ Y` and `b : h_V ⟶ Y`
be morphisms from schemes, with `b` representable by algebraic spaces. Some étale chart `W` of
`U ×_Y V` has a point over every pair of points of `U` and `V` with the same image in `Y`. -/
theorem
    _root_.TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.exists_chart_twoFiberProduct_ofScheme
    {V : Scheme.{u}} {b : (ofScheme V).toSchPseudofunctor ⟶ Y} (hb : IsRepresentableBySpaces b)
    (a : (ofScheme U).toSchPseudofunctor ⟶ Y) :
    ∃ (W : Scheme.{u})
      (ψ : (ofScheme W).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} a b)
      (s : W ⟶ U) (t : W ⟶ V), RepresentableProperty Spaces.IsEtaleSpace ψ ∧
        ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a b =
          ofSheafMap (Scheme.fppfTopology.yoneda.map s) ∧
        ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a b =
          ofSheafMap (Scheme.fppfTopology.yoneda.map t) ∧
        ∀ (x : U) (v : V), pointSetOfHom a x = pointSetOfHom b v → ∃ w : W, s w = x ∧ t w = v := by
  obtain ⟨W, ψ, s, hψ, hs, hW⟩ := hb.exists_chart_twoFiberProduct a
  obtain ⟨t, ht⟩ := exists_ofSheafMap_yoneda_map_eq
    (ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a b)
  refine ⟨W, ψ, s, t, hψ, hs, ht, fun x v hxv ↦ ?_⟩
  obtain ⟨w, hsw, hw⟩ := hW x (schemeEquivPointSet V v)
    (hxv.trans (pointSetMap_schemeEquivPointSet b v).symm)
  exact ⟨w, hsw, pointSetOfHom_ofSheafMap_yoneda_map_eq_iff.1
    ((congrArg (pointSetOfHom · w) ht.symm).trans hw)⟩

/-- A smooth morphism representable by algebraic spaces is open on points. -/
theorem isOpenMap_pointSetMap_of_smooth {f : X ⟶ Y}
    (hf : RepresentableProperty (Spaces.EtaleLocal @Smooth) f) : IsOpenMap (pointSetMap f) :=
  isOpenMap_pointSetMap (hf.of_le (Spaces.EtaleLocal.mono fun _ _ g hg ↦
    have : Smooth g := hg
    inferInstance))

end TauCeti.AlgebraicGeometry.SchPseudofunctor

/-! ### Smooth atlases -/

namespace TauCeti.AlgebraicGeometry.SmoothAtlas

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids SchPseudofunctor

universe u

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}
  {a : (ofScheme U).toSchPseudofunctor ⟶ X}

/-- **Smooth atlases remain open quotient maps after base change.** For a smooth atlas `h_U ⟶ X` and
any morphism `f : Y ⟶ X`, the projection `Y ×_X U ⟶ Y` induces an open quotient map on points. -/
theorem isOpenQuotientMap_pointSetMap_fst (ha : SmoothAtlas a) (f : Y ⟶ X) :
    IsOpenQuotientMap (pointSetMap (twoFiberProduct.fst.{u + 1, u} f a)) :=
  ⟨(pointSetMap_surjective_iff (ha.surjective.isRepresentableBySpaces.baseChange f)).2
      (ha.surjective.baseChange f), continuous_pointSetMap _,
    isOpenMap_pointSetMap_of_smooth (ha.smooth.baseChange f)⟩

/-- Smooth atlases remain open quotient maps after base change, written as the second projection:
for a smooth atlas `h_U ⟶ X` and any morphism `f : Y ⟶ X`, the projection `U ×_X Y ⟶ Y` induces an
open quotient map on points. -/
theorem isOpenQuotientMap_pointSetMap_snd (ha : SmoothAtlas a) (f : Y ⟶ X) :
    IsOpenQuotientMap (pointSetMap (twoFiberProduct.snd.{u + 1, u} a f)) :=
  ⟨(pointSetMap_surjective_iff (ha.surjective.isRepresentableBySpaces.baseChange_snd f)).2
      (ha.surjective.baseChange_snd f), continuous_pointSetMap _,
    isOpenMap_pointSetMap_of_smooth (ha.smooth.baseChange_snd f)⟩

/-- **A smooth atlas induces an open quotient map `U → |X|`** (Stacks, Lemma 100.4.7 (04XL)). -/
@[stacks 04XL]
theorem isOpenQuotientMap (ha : SmoothAtlas a) : IsOpenQuotientMap (pointSetOfHom a) := by
  refine ⟨ha.pointSetOfHom_surjective, continuous_pointSetOfHom a, ?_⟩
  have h : pointSetOfHom a = pointSetMap a ∘ schemeHomeomorphPointSet U := by
    ext u
    rw [Function.comp_apply, coe_schemeHomeomorphPointSet, pointSetMap_schemeEquivPointSet]
  rw [h]
  exact (isOpenMap_pointSetMap_of_smooth ha.smooth).comp (schemeHomeomorphPointSet U).isOpenMap

/-- The topology of `|X|` is the quotient topology of any smooth atlas `h_U ⟶ X` (Stacks, Definition
100.4.8 (04Y8)). In particular the quotient topologies of two atlases agree. -/
@[stacks 04Y8]
theorem topologicalSpace_eq_coinduced (ha : SmoothAtlas a) :
    instTopologicalSpacePointSet X = .coinduced (pointSetOfHom a) inferInstance :=
  ha.isOpenQuotientMap.isQuotientMap.eq_coinduced

/-- **Independence of the atlas**: two smooth atlases of `X` induce the same quotient topology. -/
theorem coinduced_eq_coinduced (ha : SmoothAtlas a) {V : Scheme.{u}}
    {b : (ofScheme V).toSchPseudofunctor ⟶ X} (hb : SmoothAtlas b) :
    TopologicalSpace.coinduced (pointSetOfHom a) inferInstance =
      .coinduced (pointSetOfHom b) inferInstance :=
  ha.topologicalSpace_eq_coinduced.symm.trans hb.topologicalSpace_eq_coinduced

/-- A set of points of `X` is open exactly when its inverse image in one smooth atlas is. -/
theorem isOpen_iff (ha : SmoothAtlas a) {W : Set X.pointSet} :
    IsOpen W ↔ IsOpen (pointSetOfHom a ⁻¹' W) :=
  ha.isOpenQuotientMap.isQuotientMap.isOpen_preimage.symm

end TauCeti.AlgebraicGeometry.SmoothAtlas

/-! ### Immersions -/

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.Hom

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

variable {X Y : StackInGroupoids.{u}} {f : Hom X Y}

/-- An open immersion of stacks in groupoids is an open embedding on points. -/
theorem IsOpenImmersion.isOpenEmbedding_pointSetMap (hf : f.IsOpenImmersion) :
    IsOpenEmbedding (pointSetMap f) := by
  refine .of_continuous_injective_isOpenMap (continuous_pointSetMap f)
    hf.isImmersion.pointSetMap_injective (isOpenMap_pointSetMap_of_forall_exists fun T y ↦ ?_)
  obtain ⟨U, g, φ, _, hφ, hg⟩ := (isOpenImmersion_iff f).1 hf y
  exact ⟨U, g, φ, g.isOpenEmbedding.isOpenMap,
    (pointSetMap_bijective_of_isEquivalence φ).surjective, ⟨eqToIso hφ⟩⟩

/-- **A closed immersion of stacks in groupoids is a closed embedding on points** (Stacks, Lemma
100.9.6, for closed immersions). -/
theorem IsClosedImmersion.isClosedEmbedding_pointSetMap (hf : f.IsClosedImmersion) :
    IsClosedEmbedding (pointSetMap f) := by
  refine .of_continuous_injective_isClosedMap (continuous_pointSetMap f)
    hf.isImmersion.pointSetMap_injective (isClosedMap_pointSetMap_of_forall_exists fun T y ↦ ?_)
  obtain ⟨U, g, φ, _, hφ, hg⟩ := (isClosedImmersion_iff f).1 hf y
  exact ⟨U, g, φ, g.isClosedEmbedding.isClosedMap,
    (pointSetMap_bijective_of_isEquivalence φ).surjective, ⟨eqToIso hφ⟩⟩

/-- An immersion is a closed immersion exactly when its image on points is closed. -/
theorem IsImmersion.isClosedImmersion_iff_isClosed_range_pointSetMap (hf : f.IsImmersion) :
    f.IsClosedImmersion ↔ IsClosed (Set.range (pointSetMap f)) := by
  refine ⟨fun h ↦ h.isClosedEmbedding_pointSetMap.isClosed_range,
    fun h ↦ (isClosedImmersion_iff f).mpr fun T a ↦ ?_⟩
  obtain ⟨U, g, φ, hE, hφ, hg⟩ := (isImmersion_iff f).mp hf a
  refine ⟨U, g, φ, hE, hφ, _root_.AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion g ?_⟩
  rw [← preimage_pointSetOfHom_range_pointSetMap hφ]
  exact h.preimage (continuous_pointSetOfHom a)

variable {U : Scheme.{u}} {a : (ofScheme U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor}

/-- **An immersion into a stack with a smooth atlas has locally closed image on points** (Stacks,
Lemma 100.9.6). In particular this holds for immersions into algebraic stacks. -/
theorem IsImmersion.isLocallyClosed_range_pointSetMap (hf : f.IsImmersion) (ha : SmoothAtlas a) :
    IsLocallyClosed (Set.range (pointSetMap f)) := by
  obtain ⟨V, g, φ, _, hφ, hg⟩ := (isImmersion_iff f).1 hf a
  rw [← ha.isOpenQuotientMap.isLocallyClosed_preimage_iff,
    preimage_pointSetOfHom_range_pointSetMap hφ]
  exact g.isLocallyClosed_range

/-- **An immersion into a stack with a smooth atlas is an embedding on points** (Stacks, Lemma
100.9.6): `|X|` is homeomorphic to the image of `|f|`, which is locally closed by
`IsImmersion.isLocallyClosed_range_pointSetMap`. In particular this holds for immersions into
algebraic stacks. -/
theorem IsImmersion.isEmbedding_pointSetMap (hf : f.IsImmersion) (ha : SmoothAtlas a) :
    IsEmbedding (pointSetMap f) := by
  obtain ⟨V, g, φ, _, hφ, hg⟩ := (isImmersion_iff f).1 hf a
  -- The square `V → U → |Y|`, `V → |X| → |Y|` has open quotient maps as vertical sides: `V → |X|`
  -- is the base change `U ×_Y X ⟶ X` of the atlas, read through `h_V ≃ U ×_Y X`.
  let p := pointSetOfHom (φ ≫ Stack.twoFiberProduct.snd.{u + 1, u} a f)
  have hp : IsOpenQuotientMap p := by
    have h : p = pointSetMap (Stack.twoFiberProduct.snd.{u + 1, u} a f) ∘
        ((schemeHomeomorphPointSet V).trans (pointSetHomeomorphOfIsEquivalence φ)) := by
      ext v
      simp only [p, Function.comp_apply, Homeomorph.trans_apply, coe_schemeHomeomorphPointSet,
        coe_pointSetHomeomorphOfIsEquivalence, pointSetMap_schemeEquivPointSet,
        ← pointSetMap_pointSetOfHom]
    rw [h]
    exact (ha.isOpenQuotientMap_pointSetMap_snd f).comp (Homeomorph.isOpenQuotientMap _)
  have hcomm : pointSetMap f ∘ p = pointSetOfHom a ∘ g := by
    ext v
    have hfst : pointSetMap (Stack.twoFiberProduct.fst.{u + 1, u} a f) (pointSetOfHom φ v) =
        schemeEquivPointSet U (g v) := by
      rw [pointSetMap_pointSetOfHom, hφ]
      exact pointSetOfHom_ofSheafMap_yoneda_map g v
    simp only [Function.comp_apply, p, ← pointSetMap_pointSetOfHom,
      ← pointSetMap_fst_eq_pointSetMap_snd, hfst, pointSetMap_schemeEquivPointSet]
  have hrange := preimage_pointSetOfHom_range_pointSetMap hφ
  refine isEmbedding_of_isOpenQuotientMap_of_isInducing g (pointSetMap f) p (pointSetOfHom a)
    hcomm g.isEmbedding.isInducing hp.isQuotientMap ha.isOpenQuotientMap
    hf.pointSetMap_injective ?_
  rintro u ⟨_, ⟨v, rfl⟩, hu⟩
  exact hrange.le ⟨p v, (congrFun hcomm v).trans hu⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom

/-! ### The topological space -/

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry

universe u

variable {X Y Z : SchPseudofunctor.{u}}

/-- The topological space of points `|X|` of a stack. For an algebraic stack `X` the topology is the
quotient topology of any smooth atlas (Stacks, Definition 100.4.8 (04Y8)). -/
def points (X : SchPseudofunctor.{u}) : TopCat.{u + 1} :=
  .of X.pointSet

/-- The points of `X`, with their topology, are those of `X.points`. -/
def pointsHomeomorph (X : SchPseudofunctor.{u}) : X.points ≃ₜ X.pointSet :=
  .refl _

namespace points

/-- The continuous map `|X| → |Y|` induced by a morphism `f : X ⟶ Y`. -/
def map (f : X ⟶ Y) : X.points ⟶ Y.points :=
  TopCat.ofHom ⟨pointSetMap f, continuous_pointSetMap f⟩

@[simp]
theorem pointsHomeomorph_map (f : X ⟶ Y) (p : X.points) :
    Y.pointsHomeomorph (map f p) = pointSetMap f (X.pointsHomeomorph p) :=
  (rfl)

@[simp]
theorem map_id (X : SchPseudofunctor.{u}) : map (𝟙 X) = 𝟙 X.points := by
  ext p
  exact congrFun (pointSetMap_id X) p

@[simp]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g := by
  ext p
  exact congrFun (pointSetMap_comp f g) p

/-- 2-isomorphic morphisms induce the same map on topological spaces. -/
theorem map_eq_of_iso {f g : X ⟶ Y} (e : f ≅ g) : map f = map g := by
  ext p
  exact congrFun (pointSetMap_eq_of_iso e) p

end points

end TauCeti.AlgebraicGeometry.SchPseudofunctor
