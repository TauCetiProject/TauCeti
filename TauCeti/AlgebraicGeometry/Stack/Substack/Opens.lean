/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Opens
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Opens
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
public import TauCeti.AlgebraicGeometry.Stack.Substack
import TauCeti.AlgebraicGeometry.Stack.Monomorphism.FieldValuedPoint
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct

/-!
# Open substacks and open sets of points

The open substacks of a stack in groupoids `X` correspond to the open subsets of its topological
space `|X| = SchPseudofunctor.pointSet X` (Stacks, Lemma 100.9.12). The open substack of `W ⊆ |X|`
has as objects over a scheme `T` those `x ∈ X(T)` for which the induced map `T → |X|` lands in `W`;
its inverse image under `x : h_T ⟶ X` is the open subscheme of `T` which is the inverse image of
`W`. The open subset of an open substack `Z` is the image of `|Z| → |X|`.

For the stack of an algebraic space this is the correspondence `Spaces.opensEquiv` between open
subspaces and open sets of points.

The correspondence holds for every stack in groupoids. If `X` is an algebraic stack, then so are its
open substacks (`IsAlgebraicStack.toStack_of_isLocallyClosed`).

## Main definitions

* `TauCeti.AlgebraicGeometry.Substack.ofOpens W`: the open substack of `X` with set of points `W`.
* `TauCeti.AlgebraicGeometry.Substack.opensEquiv X`: the order isomorphism between the open subsets
  of `|X|` and the open substacks of `X`.

## Main results

* `TauCeti.AlgebraicGeometry.Substack.ofOpens_comap`: the open substack of the inverse image of `W`
  under `|Y| → |X|` is the inverse image of the open substack of `W`.
* `TauCeti.AlgebraicGeometry.Substack.isOpen_ofLocus_iff`: a substack defined by a pointwise
  condition is open exactly when the condition is open on the base of every object.
* `TauCeti.AlgebraicGeometry.Substack.comap_ofOpens_eq_ofMono`: the inverse image of the
  open substack of `W` in a scheme.
* `TauCeti.AlgebraicGeometry.Substack.IsOpen.prop_iff`: an open substack is determined by its
  points.
* `TauCeti.AlgebraicGeometry.Substack.ofOpens_prop_iff_mem_opensSubfunctor`: agreement with the open
  subspaces of an algebraic space.

## References

* [Stacks Project, Chapter 100, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite TopologicalSpace
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

variable {X Y : StackInGroupoids.{u}}

/-! ### The open substack of an open set of points -/

/-- The open substack of `X` attached to an open subset `W` of `|X|`: its objects over `T` are the
`x ∈ X(T)` whose associated map `T → |X|` has image in `W`. -/
def ofOpens (W : Opens X.toSchPseudofunctor.pointSet) : Substack X :=
  ofLocus (fun _ x ↦ pointSetOfObj x ⁻¹' W) (fun _ _ _ e ↦ by rw [pointSetOfObj_eq_of_iso e])
    (fun _ _ g x ↦ Set.ext fun t ↦ by simp only [Set.mem_preimage, pointSetOfObj_map_obj])

/-- The open substack of `W` is the substack of the pointwise condition given by the inverse images
of `W`. So the results on `Substack.ofLocus` apply to it. -/
theorem ofOpens_eq_ofLocus (W : Opens X.toSchPseudofunctor.pointSet) :
    ofOpens W = ofLocus (fun _ x ↦ pointSetOfObj x ⁻¹' W)
      (fun _ _ _ e ↦ by rw [pointSetOfObj_eq_of_iso e])
      (fun _ _ g x ↦ Set.ext fun t ↦ by simp only [Set.mem_preimage, pointSetOfObj_map_obj]) :=
  (rfl)

/-- An object belongs to the open substack of `W` when its associated map lands in `W`. -/
@[simp]
theorem ofOpens_prop_iff {W : Opens X.toSchPseudofunctor.pointSet} {T : Scheme.{u}}
    {x : X.toSchPseudofunctor.obj (.mk (op T))} :
    (ofOpens W).prop _ x ↔ ∀ t : T, pointSetOfObj x t ∈ W := by
  simp only [ofOpens, ofLocus_prop_iff, Set.eq_univ_iff_forall, Set.mem_preimage, SetLike.mem_coe]

/-- An object over the spectrum of a field belongs to the open substack of `W` exactly when the
point it represents lies in `W`. -/
theorem ofOpens_prop_iff_toPoint_mem {W : Opens X.toSchPseudofunctor.pointSet} {K : Type u}
    [Field K] {x : X.toSchPseudofunctor.obj (.mk (op (Spec (.of K))))} :
    (ofOpens W).prop _ x ↔ FieldValuedObject.toPoint ⟨K, x⟩ ∈ W := by
  simp only [ofOpens_prop_iff, pointSetOfObj_Spec, forall_const]

@[simp]
theorem ofOpens_le_iff {W W' : Opens X.toSchPseudofunctor.pointSet} :
    ofOpens W ≤ ofOpens W' ↔ W ≤ W' := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ ofLocus_le_ofLocus_iff.2 fun _ _ ↦ Set.preimage_mono h⟩
  induction p using pointSetInductionOn with | _ x =>
  exact ofOpens_prop_iff_toPoint_mem.1 (le_iff.1 h x.obj (ofOpens_prop_iff_toPoint_mem.2 hp))

@[simp]
theorem ofOpens_inj {W W' : Opens X.toSchPseudofunctor.pointSet} :
    ofOpens W = ofOpens W' ↔ W = W' := by
  simp only [le_antisymm_iff, ofOpens_le_iff]

/-- The open substack attached to the inverse image of `W` under `|Y| → |X|` is the inverse image of
the open substack of `W`: the correspondence between open subsets and open substacks is natural. -/
theorem ofOpens_comap (f : Y.Hom X) (W : Opens X.toSchPseudofunctor.pointSet) :
    ofOpens (W.comap ⟨pointSetMap f, continuous_pointSetMap f⟩) = (ofOpens W).comap f := by
  refine Substack.ext fun T y ↦ ?_
  rw [comap_prop_iff, ofOpens_prop_iff, ofOpens_prop_iff]
  exact forall_congr' fun t ↦ iff_of_eq (congrArg (· ∈ W) (pointSetMap_pointSetOfObj f y t))

/-- The inverse image of the open substack of `W` under a morphism from a scheme `T` is the open
subscheme of `T` which is the inverse image of `W`. -/
theorem comap_ofOpens_eq_ofMono (W : Opens X.toSchPseudofunctor.pointSet) {T : Scheme.{u}}
    (y : (ofScheme T).Hom X) (V : T.Opens)
    (hV : (V : Set T) = pointSetOfHom (X := X.toSchPseudofunctor) y ⁻¹' W) :
    (ofOpens W).comap y = ofMono V.ι :=
  comap_ofLocus_eq_ofMono _ _ _ y V <| hV.trans <| Set.ext fun t ↦ by
    simp [pointSetOfObj_app_obj]

/-- The substack attached to an open set of points is open. -/
theorem isOpen_ofOpens (W : Opens X.toSchPseudofunctor.pointSet) : (ofOpens W).IsOpen :=
  isOpen_ofLocus _ _ _ fun _ x ↦ W.isOpen.preimage <| by
    rw [pointSetOfObj_def]
    exact continuous_pointSetOfHom _

/-- The set of points of the open substack of `W` is `W`. -/
@[simp]
theorem range_pointSetMap_ofOpens_ι (W : Opens X.toSchPseudofunctor.pointSet) :
    Set.range (pointSetMap (ofOpens W).ι) = W := by
  ext p
  induction p using pointSetInductionOn with | _ x =>
  have h := (((ofOpens W).isOpen_iff.1 (isOpen_ofOpens W)).isImmersion.isMonomorphism
    ).toPoint_mem_range_pointSetMap_iff x
  rw [h, essImage_ι_app_iff]
  exact ofOpens_prop_iff_toPoint_mem

/-! ### Open substacks are determined by their points -/

/-- An open substack `Z` of `X` is determined by its points: an object `x` of `X` over `T` belongs
to `Z` exactly when the image of `T → |X|` lies in that of `|Z|`. -/
theorem IsOpen.prop_iff {Z : Substack X} (hZ : Z.IsOpen) {T : Scheme.{u}}
    {x : X.toSchPseudofunctor.obj (.mk (op T))} :
    Z.prop _ x ↔ ∀ t : T, pointSetOfObj x t ∈ Set.range (pointSetMap Z.ι) := by
  refine ⟨fun hx t ↦ ?_, fun h ↦ ?_⟩
  · let z : Z.toStack.toSchPseudofunctor.obj (.mk (op T)) := ⟨x, hx⟩
    exact ⟨pointSetOfObj z t, pointSetMap_pointSetOfObj Z.ι z t⟩
  · -- The base change of `Z` along `x` is a surjective open immersion, hence an isomorphism.
    let y : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (yonedaEquiv T X).inverse.obj x
    obtain ⟨U, g, φ, _, hφ, hg⟩ :=
      (StackInGroupoids.Hom.isOpenImmersion_iff Z.ι).1 (Z.isOpen_iff.1 hZ) y
    have : IsIso g := by
      refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (eq_top_iff.2 fun t _ ↦ ?_)
      have ht : schemeEquivPointSet T t ∈
          Set.range (pointSetMap (Stack.twoFiberProduct.fst.{u + 1, u} y Z.ι)) := by
        rw [range_pointSetMap_fst, Set.mem_preimage, pointSetMap_schemeEquivPointSet]
        have ht := h t
        rwa [pointSetOfObj_def] at ht
      obtain ⟨r, hr⟩ := ht
      obtain ⟨r, rfl⟩ := (pointSetMap_bijective_of_isEquivalence φ).surjective r
      obtain ⟨v, rfl⟩ := (schemeEquivPointSet U).surjective r
      refine ⟨v, (schemeEquivPointSet T).injective ?_⟩
      rw [← hr, ← pointSetOfHom_ofSheafMap_yoneda_map, ← hφ, pointSetMap_schemeEquivPointSet]
      exact (pointSetMap_pointSetOfHom _ _ v).symm
    -- The inverse of `g` is an object of `T ×_X Z` over `T` which lies over the identity of `T`.
    have hcomap : (Z.comap y).prop _ ((ofScheme.objEquiv T T).symm (𝟙 T)) := by
      let w := (φ.app (.mk (op T))).toFunctor.obj ((ofScheme.objEquiv U T).symm (inv g))
      have hw : w.fst = (ofScheme.objEquiv T T).symm (𝟙 T) := by
        have h' := congrArg (fun m ↦ (m.app (.mk (op T))).toFunctor.obj
          ((ofScheme.objEquiv U T).symm (inv g))) hφ
        -- The left-hand side of `h'` is the component at `T` of the composite of `φ` with the first
        -- projection of the fibre product, which sends an object to its first component.
        simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
          Stack.twoFiberProduct.fst_app_toFunctor] at h'
        refine Eq.trans h' ((ofScheme.objEquiv T T).injective ?_)
        rw [ofScheme.objEquiv_ofSheafMap_yoneda_map_app_toFunctor_obj, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, IsIso.inv_hom_id]
      rw [← hw, comap_prop_iff]
      exact (Z.prop _).prop_of_iso w.iso.symm w.snd.property
    refine (Z.prop _).prop_of_iso ?_ ((comap_prop_iff y Z _).1 hcomap)
    rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv]
    exact (yonedaEquiv T X).counitIso.app x

/-- A substack defined by a pointwise condition is open exactly when the condition is open on the
base of every object. -/
@[simp]
theorem isOpen_ofLocus_iff
    {U : ∀ ⦃T : Scheme.{u}⦄, X.toSchPseudofunctor.obj (.mk (op T)) → Set T}
    {hiso : ∀ ⦃T : Scheme.{u}⦄ {x y : X.toSchPseudofunctor.obj (.mk (op T))},
      (x ≅ y) → U x = U y}
    {hmap : ∀ ⦃T T' : Scheme.{u}⦄ (g : T' ⟶ T) (x : X.toSchPseudofunctor.obj (.mk (op T))),
      U ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹' U x} :
    (ofLocus U hiso hmap).IsOpen ↔
      ∀ ⦃T : Scheme.{u}⦄ (x : X.toSchPseudofunctor.obj (.mk (op T))), _root_.IsOpen (U x) := by
  refine ⟨fun h T x ↦ ?_, isOpen_ofLocus U hiso hmap⟩
  -- `U x` is the inverse image of the open set of points of the substack.
  have hU : U x = pointSetOfObj x ⁻¹' Set.range (pointSetMap (ofLocus U hiso hmap).ι) := by
    ext t
    rw [← ofLocus_prop_map_fromSpecResidueField_iff U hiso hmap, h.prop_iff]
    simp only [pointSetOfObj_map_obj, Scheme.fromSpecResidueField_apply, forall_const,
      Set.mem_preimage]
  rw [hU, pointSetOfObj_def]
  exact (Hom.IsOpenImmersion.isOpenEmbedding_pointSetMap ((isOpen_iff _).1 h)).isOpen_range.preimage
    (continuous_pointSetOfHom _)

/-- **Open substacks are open subsets** (Stacks, Lemma 100.9.12): the open subsets of `|X|`
correspond to the open substacks of `X`. An open substack `Z` corresponds to the image of `|Z|` in
`|X|`. -/
def opensEquiv (X : StackInGroupoids.{u}) :
    Opens X.toSchPseudofunctor.pointSet ≃o {Z : Substack X // Z.IsOpen} where
  toFun W := ⟨ofOpens W, isOpen_ofOpens W⟩
  invFun Z := ⟨Set.range (pointSetMap Z.val.ι),
    (Hom.IsOpenImmersion.isOpenEmbedding_pointSetMap
      (Z.val.isOpen_iff.1 Z.property)).isOpen_range⟩
  left_inv W := Opens.ext (range_pointSetMap_ofOpens_ι W)
  right_inv Z := Subtype.ext <| Substack.ext fun _ _ ↦
    ofOpens_prop_iff.trans Z.property.prop_iff.symm
  map_rel_iff' := ofOpens_le_iff

@[simp]
theorem coe_opensEquiv_apply (W : Opens X.toSchPseudofunctor.pointSet) :
    (opensEquiv X W : Substack X) = ofOpens W :=
  (rfl)

@[simp]
theorem coe_opensEquiv_symm_apply (Z : {Z : Substack X // Z.IsOpen}) :
    ((opensEquiv X).symm Z : Set X.toSchPseudofunctor.pointSet) =
      Set.range (pointSetMap Z.val.ι) :=
  (rfl)

/-! ### Algebraic spaces -/

/-- **Agreement with algebraic spaces.** Let `W` be an open set of points of an fppf sheaf `F`, for
instance an algebraic space. A section of `F` belongs to the open substack of `W` exactly when it
belongs to the open subspace of `W`. -/
theorem ofOpens_prop_iff_mem_opensSubfunctor {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (W : Opens (Spaces.pointSet F.obj)) {T : Scheme.{u}}
    (M : (ofSheaf F).toSchPseudofunctor.obj (.mk (op T))) :
    (ofOpens (X := ofSheaf F)
      (W.comap ⟨Spaces.pointSet.homeomorphOfStack F, Homeomorph.continuous _⟩)).prop _ M ↔
        ofSheaf.objEquiv F T M ∈ (Spaces.opensSubfunctor W).obj (op T) := by
  rw [ofOpens_prop_iff, Spaces.mem_opensSubfunctor_iff]
  refine forall_congr' fun t ↦ iff_of_eq (congrArg (· ∈ W) ?_)
  exact (Spaces.pointSet.homeomorphOfStack_apply _).trans
    (Spaces.pointSet.ofStackEquiv_pointSetOfObj M t)

end TauCeti.AlgebraicGeometry.Substack
