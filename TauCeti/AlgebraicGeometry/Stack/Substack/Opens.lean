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
import TauCeti.AlgebraicGeometry.Sites.Fpqc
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
* `TauCeti.AlgebraicGeometry.Substack.comap_ofOpens_eq_ofOpenImmersion`: the inverse image of the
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
def ofOpens (W : Opens X.toSchPseudofunctor.pointSet) : Substack X where
  prop S x := ∀ t : S.as.unop, pointSetOfObj (U := S.as.unop) x t ∈ W
  isClosedUnderMapObj := ⟨fun {S S' x} hx g t ↦ by
    have h := hx (g.as.unop t)
    rwa [← pointSetOfObj_map_obj] at h⟩
  isClosedUnderIsomorphisms := ⟨fun _ ↦ ⟨fun e hx t ↦ by
    rw [← pointSetOfObj_eq_of_iso e]
    exact hx t⟩⟩
  isLocal := ⟨fun {T x R} hR h t ↦ by
    obtain ⟨V, g, hg, v, rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR t
    rw [← pointSetOfObj_map_obj]
    exact h g hg v⟩

/-- An object belongs to the open substack of `W` when its associated map lands in `W`. -/
@[simp]
theorem ofOpens_prop_iff {W : Opens X.toSchPseudofunctor.pointSet} {T : Scheme.{u}}
    {x : X.toSchPseudofunctor.obj (.mk (op T))} :
    (ofOpens W).prop _ x ↔ ∀ t : T, pointSetOfObj x t ∈ W :=
  Iff.rfl

/-- An object over the spectrum of a field belongs to the open substack of `W` exactly when the
point it represents lies in `W`. -/
theorem ofOpens_prop_iff_toPoint_mem {W : Opens X.toSchPseudofunctor.pointSet} {K : Type u}
    [Field K] {x : X.toSchPseudofunctor.obj (.mk (op (Spec (.of K))))} :
    (ofOpens W).prop _ x ↔ FieldValuedObject.toPoint ⟨K, x⟩ ∈ W := by
  simp only [ofOpens_prop_iff, pointSetOfObj_spec, forall_const]

@[simp]
theorem ofOpens_le_iff {W W' : Opens X.toSchPseudofunctor.pointSet} :
    ofOpens W ≤ ofOpens W' ↔ W ≤ W' := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ le_iff.2 fun T x hx t ↦ h (hx t)⟩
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
theorem comap_ofOpens_eq_ofOpenImmersion (W : Opens X.toSchPseudofunctor.pointSet) {T : Scheme.{u}}
    (y : (ofScheme T).Hom X) (V : T.Opens)
    (hV : (V : Set T) = pointSetOfHom (X := X.toSchPseudofunctor) y ⁻¹' W) :
    (ofOpens W).comap y = ofOpenImmersion V.ι := by
  refine Substack.ext fun S M ↦ ?_
  rw [comap_prop_iff, ofOpens_prop_iff, ofOpenImmersion_prop_iff]
  have h : (∀ s : S, pointSetOfObj ((y.app (.mk (op S))).toFunctor.obj M) s ∈ W) ↔
      Set.range (ofScheme.objEquiv T S M) ⊆ V := by
    rw [hV, Set.range_subset_iff]
    exact forall_congr' fun s ↦ iff_of_eq (congrArg (· ∈ W) (pointSetOfObj_app_obj y M s))
  rw [h]
  refine ⟨fun hM ↦ ⟨IsOpenImmersion.lift V.ι _ (by simpa using hM),
    IsOpenImmersion.lift_fac _ _ _⟩, ?_⟩
  rintro ⟨g, hg⟩ _ ⟨s, rfl⟩
  rw [← hg]
  exact (g s).property

/-- The open substack of the stack of `S` given by an open immersion `j` is the range of the
morphism of stacks induced by `j`. -/
theorem ofOpenImmersion_eq_range {U S : Scheme.{u}} (j : U ⟶ S) [IsOpenImmersion j] :
    ofOpenImmersion j = range (X := ofScheme S) (Y := ofScheme U)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map j))
      (isOpenImmersion_ofSheafMap_yoneda_map j).isImmersion.isFiberwiseFullyFaithful := by
  refine Substack.ext fun T M ↦ ?_
  rw [ofOpenImmersion_prop_iff, ofScheme.objEquiv_def]
  exact (range_ofSheafMap_prop_iff (Scheme.fppfTopology.yoneda.map j) _ M).symm

/-- A substack is open as soon as its inverse images in schemes are open subschemes. -/
theorem isOpen_of_forall_comap_eq {Z : Substack X}
    (H : ∀ ⦃T : Scheme.{u}⦄ (y : (ofScheme T).Hom X), ∃ V : T.Opens,
      Z.comap y = ofOpenImmersion V.ι) : Z.IsOpen := by
  refine Z.isOpen_iff.2 ((StackInGroupoids.Hom.isOpenImmersion_iff _).2 fun T y ↦ ?_)
  obtain ⟨V, hV⟩ := H y
  obtain ⟨e, he, ⟨i⟩⟩ := range_eq_range_iff.1 <|
    (ofOpenImmersion_eq_range V.ι).symm.trans (hV.symm.trans (range_twoFiberProduct_fst y Z).symm)
  exact ⟨V.toScheme, V.ι, e, fun S ↦ (Hom.isFiberwiseEquiv_iff e).1 he S.as.unop,
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete i, inferInstance⟩

/-- The substack attached to an open set of points is open. -/
theorem isOpen_ofOpens (W : Opens X.toSchPseudofunctor.pointSet) : (ofOpens W).IsOpen :=
  isOpen_of_forall_comap_eq fun _ y ↦
    ⟨⟨_, W.isOpen.preimage (continuous_pointSetOfHom (X := X.toSchPseudofunctor) y)⟩,
      comap_ofOpens_eq_ofOpenImmersion W y _ rfl⟩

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
        refine Eq.trans h' ((ofScheme.objEquiv T T).injective ?_)
        rw [Equiv.apply_symm_apply, ofScheme.objEquiv_def]
        refine (ofSheaf.objEquiv_ofSheafMap_app_toFunctor_obj _ _ _).trans ?_
        rw [ofSheaf.objEquiv_ofScheme_objEquiv_symm]
        exact IsIso.inv_hom_id g
      rw [← hw, comap_prop_iff]
      exact (Z.prop _).prop_of_iso w.iso.symm w.snd.property
    refine (Z.prop _).prop_of_iso ?_ ((comap_prop_iff y Z _).1 hcomap)
    rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv]
    exact (yonedaEquiv T X).counitIso.app x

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
  right_inv Z := Subtype.ext (Substack.ext fun _ _ ↦ Z.property.prop_iff.symm)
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
