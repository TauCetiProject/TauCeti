/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Comma
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.FundamentalGroupoid
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Localization
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.PiZero
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
import TauCeti.CategoryTheory.Comma.Groupoid
import TauCeti.CategoryTheory.Groupoid.ConnectedComponents
import TauCeti.Topology.Homotopy.HomotopyEquiv.PathComponent
import TauCeti.Topology.Homotopy.MappingPath.Lift

/-!
# Checks for the comparison of comma categories with homotopy fibres

* For the identity functor both comparisons are maps between contractible spaces, hence weak
  homotopy equivalences.
* For the inclusion of `0` into the ordered category `0 < 1`, the category of arrows out of `1` is
  empty while the homotopy fibre over `1` is contractible. So the comparison is not a weak homotopy
  equivalence for every functor, and Quillen's Theorem B needs its hypothesis.
* For a subgroup `H` of a group `G`, seen as an inclusion of categories with one object, the arrows
  out of the object of `G` are the elements of `G`, on which `H` acts by left multiplication. The
  classifying space of this category is homotopy equivalent to the discrete space `G ⧸ H`, the
  component of `v`, which is the right coset `H v`, corresponding to the left coset `v⁻¹ H`. Its
  components are contractible. The comparison is a bijection on path components: every point of the
  homotopy fibre is joined to the image of some `v`, and the images of `v` and `w` are joined
  exactly when `v⁻¹ H = w⁻¹ H`.
-/

public section

open CategoryTheory TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

universe v u

-- In this namespace `classifyingSpace` alone would be the classifying space of a topological group.
namespace TauCeti.Examples.ClassifyingSpaceComma

/-! ### The identity functor -/

section Identity

variable {D : Type (max u v)} [Category.{v} D] (d : D)

/-- The homotopy fibre of `B(𝟭 D)` is the space of paths to a point, which is contractible. -/
instance : ContractibleSpace (MappingPathFiber (𝟭 D).classifyingSpaceMap.hom (vertex d)) := by
  rw [Functor.classifyingSpaceMap_id, TopCat.hom_id]
  infer_instance

/-- For the identity functor, the comparison for arrows to `d` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber_id :
    ((𝟭 D).costructuredArrowToHomotopyFiber d).IsWeakHomotopyEquivalence :=
  have : ContractibleSpace (CategoryTheory.classifyingSpace (CostructuredArrow (𝟭 D) d)) :=
    Limits.IsTerminal.contractibleSpace_classifyingSpace
      (CostructuredArrow.mkIdTerminal (S := 𝟭 D) (Y := d))
  ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _

/-- For the identity functor, the comparison for arrows from `d` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_structuredArrowToHomotopyFiber_id :
    ((𝟭 D).structuredArrowToHomotopyFiber d).IsWeakHomotopyEquivalence :=
  have : ContractibleSpace (CategoryTheory.classifyingSpace (StructuredArrow d (𝟭 D))) :=
    Limits.IsInitial.contractibleSpace_classifyingSpace
      (StructuredArrow.mkIdInitial (T := 𝟭 D) (Y := d))
  ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _

end Identity

/-! ### An inclusion with an empty comma category -/

section Zero

/-- The inclusion of the object `0` into the ordered category `0 < 1`. -/
abbrev zeroInclusion : Fin 1 ⥤ Fin 2 := (Functor.const (Fin 1)).obj 0

/-- There is no arrow from `1` to `0`. -/
instance : IsEmpty (StructuredArrow (1 : Fin 2) zeroInclusion) :=
  ⟨fun X ↦ absurd (leOfHom X.hom) (by simp)⟩

/-- The homotopy fibre of the inclusion of `0` over the vertex of `1` is contractible. -/
theorem contractibleSpace_mappingPathFiber_zeroInclusion :
    ContractibleSpace (MappingPathFiber zeroInclusion.classifyingSpaceMap.hom (vertex 1)) :=
  inferInstance

/-- The comparison for arrows from `1` to the image of the inclusion of `0` is a map from the empty
space to a contractible one, so it is not a weak homotopy equivalence. -/
theorem not_isWeakHomotopyEquivalence_structuredArrowToHomotopyFiber_zeroInclusion :
    ¬ (zeroInclusion.structuredArrowToHomotopyFiber 1).IsWeakHomotopyEquivalence := by
  intro h
  obtain ⟨x, -⟩ := h.exists_joined (Classical.arbitrary _)
  obtain ⟨X, -⟩ := exists_joined_vertex x
  exact isEmptyElim X

end Zero

/-! ### The inclusion of a subgroup -/

section Subgroup

variable {G : Type} [Group G] (H : Subgroup G)

/-- The inclusion of a subgroup, as a functor between categories with one object. -/
abbrev inclusion : SingleObj H ⥤ SingleObj G := SingleObj.mapHom H G H.subtype

/-- The element `v` of `G`, as an arrow from the object of `G` to the image of the object of `H`. -/
abbrev arrow (v : G) : StructuredArrow (SingleObj.star G) (inclusion H) :=
  .mk (Y := SingleObj.star H) v

variable {H} in
/-- An arrow `f` from `v` to `w` is an element of `H` with `f * v = w`. -/
private theorem right_mul_hom {X Y : StructuredArrow (SingleObj.star G) (inclusion H)} (f : X ⟶ Y) :
    (f.right : H).val * (show G from X.hom) = Y.hom :=
  -- Arrows of `SingleObj G` are elements of `G`, their composite is the product in reverse order,
  -- and `inclusion H` sends an element of `H` to its value.
  StructuredArrow.w f

/-- There is an arrow from `v` to `w` exactly when `w` is in the right coset `H v`. -/
theorem nonempty_hom_iff (v w : G) :
    Nonempty (arrow H v ⟶ arrow H w) ↔ w * v⁻¹ ∈ H := by
  constructor
  · rintro ⟨f⟩
    -- By definition the arrow of `arrow H v` is the element `v`.
    rw [← show (f.right : H).val * v = w from right_mul_hom f, mul_inv_cancel_right]
    exact (f.right : H).property
  · intro h
    -- As in `right_mul_hom`, the triangle in `SingleObj G` is an equation between products in `G`.
    exact ⟨StructuredArrow.homMk (show H from ⟨_, h⟩) (inv_mul_cancel_right w v)⟩

/-- An arrow from `v` to `w` is left multiplication by `w * v⁻¹`, so there is at most one. -/
instance : Quiver.IsThin (StructuredArrow (SingleObj.star G) (inclusion H)) :=
  fun X Y ↦ ⟨fun f g ↦ by
    -- An arrow of `SingleObj H` is by definition an element of `H`, so it is given by its value.
    exact StructuredArrow.ext _ _ <| Subtype.ext <|
      mul_right_cancel ((right_mul_hom f).trans (right_mul_hom g).symm)⟩

/-- The vertices of `v` and `w` are joined by a path exactly when `v⁻¹ H = w⁻¹ H`, that is, when
`H v = H w`. -/
theorem joined_vertex_arrow_iff (v w : G) :
    Joined (vertex (arrow H v)) (vertex (arrow H w)) ↔
      (QuotientGroup.mk v⁻¹ : G ⧸ H) = QuotientGroup.mk w⁻¹ := by
  rw [joined_vertex_iff, zigzag_iff_nonempty_iso, QuotientGroup.eq, inv_inv, ← nonempty_hom_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.inv⟩, fun ⟨f⟩ ↦ ⟨(asIso f).symm⟩⟩

/-- The loops of `BG` which come from `BH` have their classes in `H`. -/
theorem fundamentalGroupLift_mapOfEq_inclusion_mem
    (p : FundamentalGroup (CategoryTheory.classifyingSpace (SingleObj H))
      (vertex (SingleObj.star H))) :
    fundamentalGroupLift (𝟭 (SingleObj G)) (SingleObj.star G)
      (FundamentalGroup.mapOfEq (inclusion H).classifyingSpaceMap.hom
        ((inclusion H).classifyingSpaceMap_vertex (SingleObj.star H)) p) ∈ H := by
  let φ := (fundamentalGroupLift (𝟭 (SingleObj G)) (SingleObj.star G)).comp
    (FundamentalGroup.mapOfEq (inclusion H).classifyingSpaceMap.hom
        ((inclusion H).classifyingSpaceMap_vertex (SingleObj.star H)))
  have hφ (γ) : φ γ = fundamentalGroupLift (𝟭 (SingleObj G)) (SingleObj.star G)
      (FundamentalGroup.mapOfEq (inclusion H).classifyingSpaceMap.hom
        ((inclusion H).classifyingSpaceMap_vertex (SingleObj.star H)) γ) :=
    MonoidHom.comp_apply _ _ γ
  -- An arrow of `SingleObj H` is by definition an element of `H`, and `inclusion H` sends it to its
  -- value in `G`.
  have hmem (a : SingleObj.star H ⟶ SingleObj.star H) : (show G from (inclusion H).map a) ∈ H :=
    (show H from a).property
  -- The loop along `a` and back along `b` goes to the loop along their images, whose value is
  -- `b⁻¹ * a`.
  have hloop (a b : SingleObj.star H ⟶ SingleObj.star H) :
      φ (.of ((toFundamentalGroupoid _).map a ≫ Groupoid.inv ((toFundamentalGroupoid _).map b))) ∈
        H := by
    rw [hφ, mapOfEq_map_comp_inv, fundamentalGroupLift_map_comp_inv]
    exact H.mul_mem (H.inv_mem (hmem b)) (hmem a)
  have h : H.comap φ = ⊤ := subgroup_eq_top_of_map_mem (X₀ := SingleObj.star H)
    (fun _ ↦ (toFundamentalGroupoid _).map (𝟙 (SingleObj.star H))) _ fun X Y f ↦ by
      obtain rfl : X = SingleObj.star H := Subsingleton.elim _ _
      obtain rfl : Y = SingleObj.star H := Subsingleton.elim _ _
      rw [← Category.assoc, ← Functor.map_comp]
      exact Subgroup.mem_comap.2 (hloop _ _)
  have hp : p ∈ H.comap φ := h ▸ Subgroup.mem_top p
  rwa [Subgroup.mem_comap, hφ] at hp

/-- The comparison sends `v` and `w` to the same path component of the homotopy fibre exactly when
`v⁻¹ H = w⁻¹ H`. -/
theorem joined_structuredArrowToHomotopyFiber_iff (v w : G) :
    Joined ((inclusion H).structuredArrowToHomotopyFiber (SingleObj.star G) (vertex (arrow H v)))
        ((inclusion H).structuredArrowToHomotopyFiber (SingleObj.star G)
          (vertex (arrow H w))) ↔
      (QuotientGroup.mk v⁻¹ : G ⧸ H) = QuotientGroup.mk w⁻¹ := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ ((joined_vertex_arrow_iff H v w).2 h).map (ContinuousMap.continuous _)⟩
  obtain ⟨ρ', hρ⟩ := Functor.joined_structuredArrowToHomotopyFiber_vertex_iff.1 h
  let q := (inclusion H).structuredArrowToHomotopyFiber (SingleObj.star G) (vertex (arrow H w))
  have hq : q.val.1 = vertex (SingleObj.star H) := by simp [q]
  let ρ : Path (vertex (SingleObj.star H)) (vertex (SingleObj.star H)) := ρ'.cast rfl hq.symm
  have hs := (inclusion H).classifyingSpaceMap_vertex (SingleObj.star H)
  let L := groupoidLift (𝟭 (SingleObj G))
  let T := toFundamentalGroupoid (SingleObj G)
  -- Elements of `G` are by definition arrows of `SingleObj G`, and `v` and `w` are the arrows of
  -- `arrow H v` and `arrow H w`.
  let A : SingleObj.star G ⟶ SingleObj.star G := v
  let B : SingleObj.star G ⟶ SingleObj.star G := w
  let r := (ρ.map (inclusion H).classifyingSpaceMap.hom.continuous).cast hs.symm hs.symm
  let R : T.obj (SingleObj.star G) ⟶ T.obj (SingleObj.star G) :=
    FundamentalGroupoid.fromPath (.mk r)
  have hr : (edge A).symm.Homotopic (r.trans (edge B).symm) := by
    refine hρ.trans (Path.Homotopic.Quotient.eq.1 (congrArg _ (Path.ext (funext fun t ↦ ?_))))
    rw [Path.cast_coe, Path.trans_apply, Path.trans_apply]
    split_ifs <;> simp [r, ρ, B, q]
  -- Composition and inversion in the fundamental groupoid are concatenation and reversal of paths.
  have hR : Groupoid.inv (T.map A) = R ≫ Groupoid.inv (T.map B) := Path.Homotopic.Quotient.eq.2 hr
  have hm : (show G from L.map R) ∈ H := by
    have h := fundamentalGroupLift_mapOfEq_inclusion_mem H (.of (.mk ρ))
    rw [FundamentalGroup.mapOfEq_apply, fundamentalGroupLift_apply] at h
    -- The image of the class of `ρ` is by definition the class of the image of `ρ`.
    exact h
  have key {X : FundamentalGroupoid (CategoryTheory.classifyingSpace (SingleObj G))}
      {a r b : X ⟶ X} (h : Groupoid.inv a = r ≫ Groupoid.inv b) : a ≫ r = b := by
    rw [← cancel_mono (Groupoid.inv b), Category.assoc, ← h, Groupoid.comp_inv, Groupoid.comp_inv]
  have hL (a : SingleObj.star G ⟶ SingleObj.star G) : L.map (T.map a) = a :=
    (congrArg L.map (toFundamentalGroupoid_map _ a)).trans
      ((groupoidLift_map_edge (𝟭 (SingleObj G)) a).trans (Functor.id_map a))
  -- `A` and `B` are by definition the elements `v` and `w`.
  have hA : L.map (T.map A) = v := hL A
  have hB : L.map (T.map B) = w := hL B
  have hv : (show G from L.map R) * v = w := by
    rw [← hA, ← hB, ← key hR, L.map_comp, SingleObj.comp_as_mul]
  rw [QuotientGroup.eq, inv_inv, ← hv, mul_inv_rev, mul_inv_cancel_left]
  exact inv_mem hm

/-- Every path component of the homotopy fibre contains the image of the vertex of some `v`. -/
theorem exists_joined_structuredArrowToHomotopyFiber
    (q : MappingPathFiber (inclusion H).classifyingSpaceMap.hom (vertex (SingleObj.star G))) :
    ∃ v : G, Joined ((inclusion H).structuredArrowToHomotopyFiber (SingleObj.star G)
      (vertex (arrow H v))) q := by
  obtain ⟨X, ⟨σ⟩⟩ := exists_joined_vertex q.val.1
  obtain rfl : X = SingleObj.star H := Subsingleton.elim _ _
  let δ := ((σ.map (inclusion H).classifyingSpaceMap.hom.continuous).trans
    (MappingPathFiber.toPath _ _ q)).cast
      ((inclusion H).classifyingSpaceMap_vertex (SingleObj.star H)).symm rfl
  obtain ⟨g, hg⟩ := (toFundamentalGroupoid _).map_surjective
    (X := SingleObj.star G) (Y := SingleObj.star G) (FundamentalGroupoid.fromPath (.mk δ.symm))
  refine ⟨g, Functor.joined_structuredArrowToHomotopyFiber_vertex_iff.2 ⟨σ, ?_⟩⟩
  -- `toFundamentalGroupoid` sends `g` by definition to the class of its edge path.
  have h : (edge g).Homotopic δ.symm := Path.Homotopic.Quotient.exact hg
  have h' := h.symm₂
  rw [Path.symm_symm] at h'
  -- The arrow of `arrow H g` is by definition `g`, and `δ` is the path in the goal.
  exact h'

/-- The functor sending `v` to the left coset `v⁻¹ H`. -/
def cosetFunctor : StructuredArrow (SingleObj.star G) (inclusion H) ⥤ Discrete (G ⧸ H) where
  obj X := ⟨QuotientGroup.mk (show G from X.hom)⁻¹⟩
  map {X Y} f := Discrete.eqToHom <| .symm <| by
    rw [QuotientGroup.eq, inv_inv, ← right_mul_hom f, mul_inv_cancel_right]
    exact (f.right : H).property

/-- The arrows between two elements of `G` are determined by their cosets. -/
instance : (cosetFunctor H).IsEquivalence where
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  full := ⟨fun {X Y} f ↦ by
    have h := (Discrete.eq_of_hom f).symm
    dsimp only [cosetFunctor] at h
    rw [QuotientGroup.eq, inv_inv, ← nonempty_hom_iff] at h
    -- By definition `X` is `arrow H X.hom`, as `SingleObj H` has one object, and the same for `Y`.
    exact ⟨h.some, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun ⟨q⟩ ↦ by
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
    -- The functor sends `arrow H v⁻¹` by definition to the coset of `v⁻¹⁻¹`.
    exact ⟨arrow H v⁻¹, ⟨Discrete.eqToIso (congrArg QuotientGroup.mk (inv_inv v))⟩⟩⟩

/-- The classifying space of the category of arrows out of the object of `G` is homotopy equivalent
to the discrete space of left cosets of `H`. -/
noncomputable def homotopyEquivCosets : ContinuousMap.HomotopyEquiv
    (CategoryTheory.classifyingSpace (StructuredArrow (SingleObj.star G) (inclusion H)))
    (TopCat.discrete.obj (G ⧸ H)) :=
  (cosetFunctor H).asEquivalence.classifyingSpaceHomotopyEquiv.trans
    (discreteHomeomorph (G ⧸ H)).toHomotopyEquiv

/-- The homotopy equivalence sends the vertex of `v` to the left coset `v⁻¹ H`. -/
theorem homotopyEquivCosets_vertex (v : G) :
    homotopyEquivCosets H (vertex (arrow H v)) = (QuotientGroup.mk v⁻¹ : G ⧸ H) := by
  simp only [homotopyEquivCosets, cosetFunctor, ContinuousMap.HomotopyEquiv.trans_apply,
    Equivalence.classifyingSpaceHomotopyEquiv_apply, Functor.asEquivalence_functor,
    Functor.classifyingSpaceMap_vertex, StructuredArrow.mk_hom_eq_self,
    Homeomorph.coe_toHomotopyEquiv, discreteHomeomorph_vertex]
  rfl -- the points of the discrete space `TopCat.discrete.obj (G ⧸ H)` are those of `G ⧸ H`

/-- The path components of the classifying space of the arrows out of the object of `G` are
contractible. -/
theorem contractibleSpace_pathComponent
    (x : CategoryTheory.classifyingSpace (StructuredArrow (SingleObj.star G) (inclusion H))) :
    ContractibleSpace (pathComponent x) := by
  let y := homotopyEquivCosets H x
  have hy : pathComponent y = {y} :=
    subset_antisymm ((pathComponent_subset_component y).trans
      (connectedComponent_eq_singleton y).subset) (by simp)
  have : ContractibleSpace (pathComponent y) := by
    rw [hy]
    infer_instance
  exact ((homotopyEquivCosets H).pathComponent rfl).contractibleSpace

end Subgroup

end TauCeti.Examples.ClassifyingSpaceComma
