/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.Quasicategory.LeftMappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Composition
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Tensor
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Composition along right and left fibrations

For a right fibration `q : E ⟶ C` and a vertex `c` of `E`, lifting an edge into `q(c)`
produces a vertex in the source fibre. Dually, a left fibration lifts edges out of `q(c)`.
The composition maps choose sections of trivial fibrations, following
`SSet.rightMappingSpace.postcomp` for the right-fibration construction and its left-fibration
dual. These sections are chosen independently; any other section gives a homotopic map.

When the projection from the slice over (coslice under) a vertex of `E` is a right (left)
fibration, as over a quasicategory base, these maps detect whether the vertex is terminal
(initial).
Taking `q` to be a diagram's slice or coslice projection gives composition with cones and
cocones and the mapping-space criteria for limits and colimits.

Let `p : Δ[n] ⟶ X` be a simplex. An `m`-simplex of the slice `X_{/p}` is a map `Δ[m] ⋆ Δ[n] ⟶ X`,
and restriction along the comparison `Δ[n + 1] ⊗ Δ[m] ⟶ Δ[m] ⋆ Δ[n]` of `SSet.join.coneTensor` makes
it an `m`-simplex of `Fun(Δ[n + 1], X)`. This gives a map `X_{/p} ⟶ Fun(Δ[n + 1], X)`, whose faces
opposite to the vertices of `Δ[n]` are the corresponding maps for the faces of `p`, and whose face
opposite to the cone point is constant at `p`.

For `n = 0` its restriction to the fibers is the comparison of the right mapping space
`Hom^R_X(x, y)` with `Hom_X(x, y)`. For `n = 1` it compares the two spaces of composition triangles
used to define postcomposition with an edge `g : y ⟶ z`.

## Main definitions and results

* `SSet.slice.toIhom p`: the map `X_{/p} ⟶ Fun(Δ[n + 1], X)`, with its faces
  `SSet.slice.toIhom_comp_pre_δ_succ` and `SSet.slice.toIhom_comp_pre_δ_zero`.
* `SSet.rightMappingSpace.sliceFiberIso_inv_ι_toIhom`: for `n = 0` it restricts to
  `SSet.rightMappingSpace.toMappingSpace`.
* `SSet.rightMappingSpace.postcompSpace.toTriangleSpace x g`: the map from the space `Hom^R_X(x, g)`
  of cones over `g` to the space of triangles on `x`, `y`, `z`, with its three edges.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.1 and Lemma 4.2.4.3.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002), §4.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite Simplicial SimplexCategory

namespace SSet

open modelCategoryQuillen

variable {E C : SSet.{u}} (q : E ⟶ C)

-- Both vertex criteria use the same cancellation and restriction argument; only the
-- right/left-fibration characterization of the restricted projection differs.
private lemma forall_isWeaklyContractible_fiber_iff {P : SSet.{u}} (π : P ⟶ E)
    {M : C _⦋0⦌ → SSet.{u}}
    (src : ∀ y, ((fiber q y).preimage π : SSet.{u}) ⟶ M y)
    (f : ∀ y, M y ⟶ (fiber q y : SSet.{u}))
    (hsrc : ∀ y, IsWeakHomotopyEquivalence (src y))
    (hsection : ∀ y, ∃ s, s ≫ src y = 𝟙 _ ∧ s ≫ (fiber q y).fromPreimage π = f y)
    (hcriterion : ∀ y, IsWeakHomotopyEquivalence ((fiber q y).fromPreimage π) ↔
      ∀ d, IsWeaklyContractible
        (fiber ((fiber q y).fromPreimage π) d : SSet.{u})) :
    (∀ d, IsWeaklyContractible (fiber π d : SSet.{u})) ↔
      ∀ y, IsWeakHomotopyEquivalence (f y) := by
  have h (y : C _⦋0⦌) : IsWeakHomotopyEquivalence (f y) ↔
      ∀ d : (fiber q y : SSet.{u}) _⦋0⦌,
        IsWeaklyContractible (fiber π d.val : SSet.{u}) := by
    obtain ⟨s, hs, he⟩ := hsection y
    have := hsrc y
    rw [← he, isWeakHomotopyEquivalence_section_comp_iff _ s hs, hcriterion y]
    simp only [isWeaklyContractible_fiber_fromPreimage_iff]
  simp only [h]
  exact ⟨fun h _ d ↦ h d.val, fun h d ↦ by
    simpa only [fiber.coe_basePoint] using h _ (fiber.basePoint q (x := d) rfl)⟩

namespace slice

/-! ### Right-fibration composites -/

variable (y : C _⦋0⦌) (c : E _⦋0⦌)

/-- The simplices of the slice `E_{/c}` over the vertex `c` whose
source lies in the fibre of `q : E ⟶ C` over `y`. For a diagram projection these are
morphisms of cones into `c` with other cone point `y`.
The source projection maps this space to the right mapping space in `C`. -/
noncomputable def postcompSpace : (slice (yonedaEquiv.symm c)).Subcomplex :=
  (fiber q y).preimage (π (yonedaEquiv.symm c))

/-- A slice simplex belongs to the composition space exactly when its source lies over the
degeneracy of `y`. -/
@[simp]
theorem mem_postcompSpace_iff {n : SimplexCategoryᵒᵖ} (s : (slice (yonedaEquiv.symm c)).obj n) :
    s ∈ (postcompSpace q y c).obj n ↔
      q.app n ((π (yonedaEquiv.symm c)).app n s) = C.map (n.unop.const _ 0).op y := by
  rw [postcompSpace, Subcomplex.preimage_obj, Set.mem_preimage, mem_fiber_iff]

/-- The composition space is the preimage of the fibre over `y`
of `C_{/x} ⟶ C`, canonically isomorphic to the right mapping space `Hom^R_C(y, x)`, under the
projection `E_{/c} ⟶ C_{/x}`, where `x = q(c)`. -/
theorem postcompSpace_eq_preimage :
    postcompSpace q y c = (fiber (π (yonedaEquiv.symm (q.app _ c))) y).preimage
      (map (𝟙 Δ[0]) q (by rw [Category.id_comp, yonedaEquiv_symm_comp])) := by
  rw [postcompSpace, fiber_eq_preimage, fiber_eq_preimage, ← Subcomplex.preimage_comp,
    ← Subcomplex.preimage_comp, map_π]

namespace postcompSpace

/-- The projection to the fibre of `q` over `y`, sending a slice simplex
with target `c` to its source in `E`. -/
noncomputable def tgt : (postcompSpace q y c : SSet.{u}) ⟶ (fiber q y : SSet.{u}) :=
  Subcomplex.fromPreimage _ _

/-- The projection `tgt` is the restriction of `E_{/c} ⟶ E`. -/
@[reassoc (attr := simp)]
theorem tgt_ι :
    tgt q y c ≫ (fiber q y).ι = (postcompSpace q y c).ι ≫ π (yonedaEquiv.symm c) :=
  Subcomplex.fromPreimage_ι _ _

/-- The target projection acts on underlying simplices by the vertex-slice projection. -/
@[simp]
theorem tgt_app_coe {n : SimplexCategoryᵒᵖ} (s : (postcompSpace q y c : SSet.{u}).obj n) :
    dsimp% ((tgt q y c).app n s).val = (π (yonedaEquiv.symm c)).app n s.val := by
  exact congrArg (fun k ↦ k.app n s) (tgt_ι q y c)

/-- The target projection is the pullback of the vertex-slice projection along the fibre
inclusion. -/
theorem isPullback_tgt :
    IsPullback (postcompSpace q y c).ι (tgt q y c)
      (π (yonedaEquiv.symm c)) (fiber q y).ι :=
  Subfunctor.isPullback_fromPreimage _ _

/-- The projection to the right mapping space between `y` and `q(c)`, induced by
the map of slices associated to `q`. -/
noncomputable def src :
    (postcompSpace q y c : SSet.{u}) ⟶ (C.rightMappingSpace y (q.app _ c) : SSet.{u}) :=
  (Subcomplex.eqToIso (postcompSpace_eq_preimage q y c)).hom ≫
  Subcomplex.fromPreimage _ _ ≫ (rightMappingSpace.sliceFiberIso y _).hom

/-- The source projection followed by the inverse right mapping-space identification
and the inclusion of the fibre of `C_{/q(c)} ⟶ C` agrees with the map of
slices induced by `q`, after the inclusion in `E_{/c}`. -/
@[reassoc (attr := simp)]
theorem src_inv_ι :
    src q y c ≫ (rightMappingSpace.sliceFiberIso y (q.app _ c)).inv ≫
        (fiber (π (yonedaEquiv.symm (q.app _ c))) y).ι =
      (postcompSpace q y c).ι ≫
        map (𝟙 Δ[0]) q (by rw [Category.id_comp, yonedaEquiv_symm_comp]) := by
  simp [src, Subcomplex.eqToIso]

/-- The source projection is the pullback of the map of vertex slices induced by `q`,
using the mapping-space identification of its fibre. -/
theorem isPullback_src :
    IsPullback (postcompSpace q y c).ι (src q y c)
      (map (𝟙 Δ[0]) q (by rw [Category.id_comp, yonedaEquiv_symm_comp]))
      ((rightMappingSpace.sliceFiberIso y _).inv ≫
        (fiber (π (yonedaEquiv.symm (q.app _ c))) y).ι) := by
  refine (Subfunctor.isPullback_fromPreimage _ _).of_iso
    (Subcomplex.eqToIso ((postcompSpace_eq_preimage q y c).trans
      (Subcomplex.preimage_eq_subfunctor_preimage _ _))).symm
    (Iso.refl _) (rightMappingSpace.sliceFiberIso y _) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp [src, Subcomplex.eqToIso, ← Category.assoc, Subcomplex.homOfLE_comp]

/-- On underlying simplices the source projection composes the slice simplex with
`q`, through the standard-simplex join isomorphism. -/
theorem src_app_coe {m : SimplexCategory} (s : (postcompSpace q y c : SSet.{u}).obj (op m)) :
    ((src q y c).app (op m) s).val =
      (yonedaEquiv ((join.joinVertexIso m).inv ≫ (slice.objEquiv s.val).val ≫ q) :
        C.obj (op (joinVertex.obj m))) := by
  have h : ((rightMappingSpace.sliceFiberIso y (q.app _ c)).inv.app (op m)
      ((src q y c).app (op m) s)).val =
      (map (𝟙 Δ[0]) q (by rw [Category.id_comp, yonedaEquiv_symm_comp])).app (op m) s.val :=
    congrArg (fun k ↦ k.app (op m) s) (src_inv_ι q y c)
  calc
    _ = yonedaEquiv ((join.joinVertexIso m).inv ≫ (objEquiv
        ((rightMappingSpace.sliceFiberIso y (q.app _ c)).inv.app (op m)
          ((src q y c).app (op m) s)).val).val) := by
      rw [rightMappingSpace.sliceFiberIso_inv_app_coe]
      simp
    _ = _ := by
      rw [h, objEquiv_map_app_coe]
      simp

/-- For a right fibration `q`, the source projection is a trivial fibration:
it is a base change of the map of slices `E_{/c} ⟶ C_{/q(c)}` induced by `q`
(`SSet.slice.rlp_map_of_rightFibration`). -/
theorem rlp_src [RightFibration q] : (monomorphisms SSet.{u}).rlp (src q y c) :=
  MorphismProperty.of_isPullback (isPullback_src q y c) (rlp_map_of_rightFibration q _ _)

/-- The target map inherits the right fibration property of the projection from `E_{/c}`
by base change over the vertex fibre. -/
instance rightFibration_tgt [RightFibration (π (yonedaEquiv.symm c))] :
    RightFibration (tgt q y c) :=
  inferInstanceAs (RightFibration (Subcomplex.fromPreimage _ _))

/-- The target map is a Kan fibration when the projection from `E_{/c}` is a right
fibration and the vertex fibre of `q` is a Kan complex. -/
instance fibration_tgt [RightFibration (π (yonedaEquiv.symm c))]
    [KanComplex (fiber q y : SSet.{u})] : Fibration (tgt q y c) :=
  RightFibration.fibration_of_kanComplex _

end postcompSpace

/-! ### Composition along a right fibration -/

variable [RightFibration q]

/-- Composition along a right fibration `q` with a vertex `c` above `x`:
a map from `Hom^R_C(y, x)` to the fibre of `q` over `y`. It is a chosen section of
`SSet.slice.postcompSpace.src` followed by `SSet.slice.postcompSpace.tgt`.
An edge into `x` gives a vertex in that fibre and an edge to `c` above the input edge
(`SSet.slice.exists_edge_postcomp`), independently of the section up to homotopy
(`SSet.slice.exists_homotopy_postcomp`). -/
noncomputable def postcomp :
    (C.rightMappingSpace y (q.app _ c) : SSet.{u}) ⟶ (fiber q y : SSet.{u}) :=
  haveI := isSplitEpi_of_rlp_monomorphisms (postcompSpace.rlp_src q y c)
  section_ (postcompSpace.src q y c) ≫ postcompSpace.tgt q y c

/-- The composition map factors through a section of the source projection. -/
theorem exists_section_postcomp :
    ∃ s : (C.rightMappingSpace y (q.app _ c) : SSet.{u}) ⟶ (postcompSpace q y c : SSet.{u}),
      s ≫ postcompSpace.src q y c = 𝟙 _ ∧ s ≫ postcompSpace.tgt q y c = postcomp q y c := by
  have := isSplitEpi_of_rlp_monomorphisms (postcompSpace.rlp_src q y c)
  exact ⟨section_ (postcompSpace.src q y c), IsSplitEpi.id _, rfl⟩

/-- Composition with `c` lifts an edge into `q(c)` to an edge ending at `c`
whose other endpoint is the vertex chosen by `SSet.slice.postcomp`. -/
theorem exists_edge_postcomp (f : C.Edge y (q.app _ c)) :
    ∃ e : E.Edge
        ((fiber q y).ι.app _ ((postcomp q y c).app _ (rightMappingSpace.obj₀Equiv.symm f))) c,
      (e.map q).edge = f.edge := by
  obtain ⟨s, hs, he⟩ := exists_section_postcomp q y c
  -- The image `v` of `f` under the section is a slice vertex over `f`, with target `c`,
  -- whose source `d` is the image of `f` under `postcomp q y c`.
  let v := s.app _ (rightMappingSpace.obj₀Equiv.symm f)
  have hv : (postcompSpace.src q y c).app _ v = rightMappingSpace.obj₀Equiv.symm f := by
    exact congrArg (fun k ↦ k.app _ (rightMappingSpace.obj₀Equiv.symm f)) hs
  let d := (π (yonedaEquiv.symm c)).app _ v.val
  have hd : (fiber q y).ι.app _ ((postcomp q y c).app _ (rightMappingSpace.obj₀Equiv.symm f)) =
      d := by
    rw [← he, NatTrans.comp_app_apply]
    exact postcompSpace.tgt_app_coe q y c _
  rw [hd]
  have hf : f.edge = q.app _ (yonedaEquiv ((join.joinVertexIso ⦋0⦌).inv ≫
      (slice.objEquiv v.val).val) : E.obj (op (joinVertex.obj ⦋0⦌))) := by
    rw [← rightMappingSpace.obj₀Equiv_symm_apply_coe, ← hv, postcompSpace.src_app_coe]
    rw [← Category.assoc, yonedaEquiv_comp]
  -- `v` is a vertex of the fibre of `E_{/c} ⟶ E` over `d`, an edge from `d` to `c`.
  let w : (fiber (π (yonedaEquiv.symm c)) d : SSet.{u}) _⦋0⦌ :=
    fiber.basePoint (π (yonedaEquiv.symm c)) (x := v.val) rfl
  refine ⟨rightMappingSpace.obj₀Equiv ((rightMappingSpace.sliceFiberIso d c).hom.app _ w), ?_⟩
  rw [Edge.map_edge, rightMappingSpace.obj₀Equiv_apply_edge,
    rightMappingSpace.sliceFiberIso_hom_app_coe, hf, fiber.coe_basePoint]
  rw [join.joinVertexIso_zero]
  dsimp only [SimplexCategory.joinVertex]
  -- The remaining indices are `⦋1⦌` and `⦋0 + 1⦌`.
  rfl

/-- Composition along `q` is independent of the section up to homotopy: any section
of `SSet.slice.postcompSpace.src`, followed by `tgt`, is homotopic to
`SSet.slice.postcomp`. -/
theorem exists_homotopy_postcomp
    (s : (C.rightMappingSpace y (q.app _ c) : SSet.{u}) ⟶ (postcompSpace q y c : SSet.{u}))
    (hs : s ≫ postcompSpace.src q y c = 𝟙 _) :
    Nonempty (Homotopy (s ≫ postcompSpace.tgt q y c) (postcomp q y c)) := by
  have := isSplitEpi_of_rlp_monomorphisms (postcompSpace.rlp_src q y c)
  rw [postcomp]
  exact nonempty_homotopy_comp_section_comp (postcompSpace.rlp_src q y c)
    _ s (section_ _) hs (IsSplitEpi.id _)

/-- For a right fibration `q : E ⟶ C` and a vertex `c` whose slice projection `E_{/c} ⟶ E` is a
right fibration, composition with `c` detects whether `c` is terminal: all the induced maps to
the fibres of `q` must be weak homotopy equivalences. The hypothesis on the slice projection
holds when `C`, and hence `E`, is a quasicategory. -/
theorem isTerminalVertex_iff_forall_isWeakHomotopyEquivalence_postcomp
    [RightFibration (π (yonedaEquiv.symm c))] :
    E.IsTerminalVertex c ↔ ∀ y : C _⦋0⦌, IsWeakHomotopyEquivalence (postcomp q y c) := by
  rw [isTerminalVertex_iff_rlp_monomorphisms_π,
    RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]
  refine forall_isWeaklyContractible_fiber_iff q (π (yonedaEquiv.symm c))
    (postcompSpace.src q · c) (postcomp q · c)
    (fun y ↦ isWeakHomotopyEquivalence_of_rlp_monomorphisms (postcompSpace.rlp_src q y c))
    (exists_section_postcomp q · c) ?_
  intro y
  have : Fibration ((fiber q y).fromPreimage (π (yonedaEquiv.symm c))) :=
    postcompSpace.fibration_tgt q y c
  rw [← rlp_monomorphisms_iff_isWeakHomotopyEquivalence,
    RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]

end slice

namespace coslice

/-! ### Left-fibration composites -/

variable (c : E _⦋0⦌) (y : C _⦋0⦌)

/-- The simplices of the coslice `E_{c/}` over the vertex `c` whose
target lies in the fibre of `q : E ⟶ C` over `y`. For a diagram projection these are
morphisms of cocones out of `c` with other cone point `y`.
The source projection maps this space to the left mapping space in `C`. -/
noncomputable def precompSpace : (coslice (yonedaEquiv.symm c)).Subcomplex :=
  (fiber q y).preimage (π (yonedaEquiv.symm c))

/-- A coslice simplex belongs to the composition space exactly when its target lies over the
degeneracy of `y`. -/
@[simp]
theorem mem_precompSpace_iff {n : SimplexCategoryᵒᵖ} (s : (coslice (yonedaEquiv.symm c)).obj n) :
    s ∈ (precompSpace q c y).obj n ↔
      q.app n ((π (yonedaEquiv.symm c)).app n s) = C.map (n.unop.const _ 0).op y := by
  rw [precompSpace, Subcomplex.preimage_obj, Set.mem_preimage, mem_fiber_iff]

/-- The composition space is the preimage of the fibre over `y`
of `C_{x/} ⟶ C`, canonically isomorphic to the left mapping space `Hom^L_C(x, y)`, under the
projection `E_{c/} ⟶ C_{x/}`, where `x = q(c)`. -/
theorem precompSpace_eq_preimage :
    precompSpace q c y = (fiber (π (yonedaEquiv.symm (q.app _ c))) y).preimage
      (map (𝟙 Δ[0]) q (by rw [Category.id_comp, yonedaEquiv_symm_comp])) := by
  rw [precompSpace, fiber_eq_preimage, fiber_eq_preimage, ← Subcomplex.preimage_comp,
    ← Subcomplex.preimage_comp, map_π]

namespace precompSpace

/-- The projection to the fibre of `q` over `y`, sending a coslice simplex
with source `c` to its target in `E`. -/
noncomputable def tgt : (precompSpace q c y : SSet.{u}) ⟶ (fiber q y : SSet.{u}) :=
  Subcomplex.fromPreimage _ _

/-- The projection `tgt` is the restriction of `E_{c/} ⟶ E`. -/
@[reassoc (attr := simp)]
theorem tgt_ι :
    tgt q c y ≫ (fiber q y).ι = (precompSpace q c y).ι ≫ π (yonedaEquiv.symm c) :=
  Subcomplex.fromPreimage_ι _ _

/-- The target projection acts on underlying simplices by the vertex-coslice projection. -/
@[simp]
theorem tgt_app_coe {n : SimplexCategoryᵒᵖ} (s : (precompSpace q c y : SSet.{u}).obj n) :
    dsimp% ((tgt q c y).app n s).val = (π (yonedaEquiv.symm c)).app n s.val := by
  exact congrArg (fun k ↦ k.app n s) (tgt_ι q c y)

/-- The target projection is the pullback of the vertex-coslice projection along the fibre
inclusion. -/
theorem isPullback_tgt :
    IsPullback (precompSpace q c y).ι (tgt q c y)
      (π (yonedaEquiv.symm c)) (fiber q y).ι :=
  Subfunctor.isPullback_fromPreimage _ _

/-- The projection to the left mapping space between `y` and `q(c)`, induced by
the map of coslices associated to `q`. -/
noncomputable def src :
    (precompSpace q c y : SSet.{u}) ⟶ (C.leftMappingSpace (q.app _ c) y : SSet.{u}) :=
  (Subcomplex.eqToIso (precompSpace_eq_preimage q c y)).hom ≫
  Subcomplex.fromPreimage _ _ ≫ (leftMappingSpace.cosliceFiberIso _ y).hom

/-- The source projection followed by the inverse left mapping-space identification
and the inclusion of the fibre of `C_{q(c)/} ⟶ C` agrees with the map of
coslices induced by `q`, after the inclusion in `E_{c/}`. -/
@[reassoc (attr := simp)]
theorem src_inv_ι :
    src q c y ≫ (leftMappingSpace.cosliceFiberIso (q.app _ c) y).inv ≫
        (fiber (π (yonedaEquiv.symm (q.app _ c))) y).ι =
      (precompSpace q c y).ι ≫
        map (𝟙 Δ[0]) q (by rw [Category.id_comp, yonedaEquiv_symm_comp]) := by
  simp [src, Subcomplex.eqToIso]

/-- The source projection is the pullback of the map of vertex coslices induced by `q`,
using the mapping-space identification of its fibre. -/
theorem isPullback_src :
    IsPullback (precompSpace q c y).ι (src q c y)
      (map (𝟙 Δ[0]) q (by rw [Category.id_comp, yonedaEquiv_symm_comp]))
      ((leftMappingSpace.cosliceFiberIso _ y).inv ≫
        (fiber (π (yonedaEquiv.symm (q.app _ c))) y).ι) := by
  refine (Subfunctor.isPullback_fromPreimage _ _).of_iso
    (Subcomplex.eqToIso ((precompSpace_eq_preimage q c y).trans
      (Subcomplex.preimage_eq_subfunctor_preimage _ _))).symm
    (Iso.refl _) (leftMappingSpace.cosliceFiberIso _ y) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp [src, Subcomplex.eqToIso, ← Category.assoc, Subcomplex.homOfLE_comp]

/-- On underlying simplices the source projection composes the coslice simplex with
`q`, through the standard-simplex join isomorphism. -/
theorem src_app_coe {n : ℕ} (s : (precompSpace q c y : SSet.{u}) _⦋n⦌) :
    ((src q c y).app _ s).val =
      (yonedaEquiv ((join.coneIso n).inv ≫ (coslice.objEquiv s.val).val ≫ q) : C _⦋n + 1⦌) := by
  have h : ((leftMappingSpace.cosliceFiberIso (q.app _ c) y).inv.app _
      ((src q c y).app _ s)).val =
      (map (𝟙 Δ[0]) q (by rw [Category.id_comp, yonedaEquiv_symm_comp])).app _ s.val :=
    congrArg (fun k ↦ k.app _ s) (src_inv_ι q c y)
  calc
    _ = yonedaEquiv ((join.coneIso n).inv ≫ (objEquiv
        ((leftMappingSpace.cosliceFiberIso (q.app _ c) y).inv.app _
          ((src q c y).app _ s)).val).val) := by
      rw [leftMappingSpace.cosliceFiberIso_inv_app_coe, Iso.inv_hom_id_assoc]
      exact ((yonedaEquiv (X := C) (n := ⦋n + 1⦌)).apply_symm_apply _).symm
    _ = _ := by
      rw [h, objEquiv_map_app_coe]
      simp

/-- For a left fibration `q`, the source projection is a trivial fibration:
it is a base change of the map of coslices `E_{c/} ⟶ C_{q(c)/}` induced by `q`
(`SSet.coslice.rlp_map_of_leftFibration`). -/
theorem rlp_src [LeftFibration q] : (monomorphisms SSet.{u}).rlp (src q c y) :=
  MorphismProperty.of_isPullback (isPullback_src q c y) (rlp_map_of_leftFibration q _ _)

/-- The target map inherits the left fibration property of the projection from `E_{c/}`
by base change over the vertex fibre. -/
instance leftFibration_tgt [LeftFibration (π (yonedaEquiv.symm c))] : LeftFibration (tgt q c y) :=
  inferInstanceAs (LeftFibration (Subcomplex.fromPreimage _ _))

/-- The target map is a Kan fibration when the projection from `E_{c/}` is a left
fibration and the vertex fibre of `q` is a Kan complex. -/
instance fibration_tgt [LeftFibration (π (yonedaEquiv.symm c))]
    [KanComplex (fiber q y : SSet.{u})] : Fibration (tgt q c y) :=
  LeftFibration.fibration_of_kanComplex _

end precompSpace

/-! ### Composition along a left fibration -/

variable [LeftFibration q]

/-- Composition along a left fibration `q` with a vertex `c` above `x`:
a map from `Hom^L_C(x, y)` to the fibre of `q` over `y`. It is a chosen section of
`SSet.coslice.precompSpace.src` followed by `SSet.coslice.precompSpace.tgt`.
An edge out of `x` gives a vertex in that fibre and an edge from `c` above the input edge
(`SSet.coslice.exists_edge_precomp`), independently of the section up to homotopy
(`SSet.coslice.exists_homotopy_precomp`). -/
noncomputable def precomp :
    (C.leftMappingSpace (q.app _ c) y : SSet.{u}) ⟶ (fiber q y : SSet.{u}) :=
  haveI := isSplitEpi_of_rlp_monomorphisms (precompSpace.rlp_src q c y)
  section_ (precompSpace.src q c y) ≫ precompSpace.tgt q c y

/-- The composition map factors through a section of the source projection. -/
theorem exists_section_precomp :
    ∃ s : (C.leftMappingSpace (q.app _ c) y : SSet.{u}) ⟶ (precompSpace q c y : SSet.{u}),
      s ≫ precompSpace.src q c y = 𝟙 _ ∧ s ≫ precompSpace.tgt q c y = precomp q c y := by
  have := isSplitEpi_of_rlp_monomorphisms (precompSpace.rlp_src q c y)
  exact ⟨section_ (precompSpace.src q c y), IsSplitEpi.id _, rfl⟩

/-- Composition with `c` lifts an edge out of `q(c)` to an edge starting at `c`
whose other endpoint is the vertex chosen by `SSet.coslice.precomp`. -/
theorem exists_edge_precomp (f : C.Edge (q.app _ c) y) :
    ∃ e : E.Edge c
        ((fiber q y).ι.app _ ((precomp q c y).app _ (leftMappingSpace.obj₀Equiv.symm f))),
      (e.map q).edge = f.edge := by
  obtain ⟨s, hs, he⟩ := exists_section_precomp q c y
  -- The image `v` of `f` under the section is a coslice vertex with source `c` over
  -- `f`, whose target `d` is the image of `f` under `precomp q c y`.
  let v := s.app _ (leftMappingSpace.obj₀Equiv.symm f)
  have hv : (precompSpace.src q c y).app _ v = leftMappingSpace.obj₀Equiv.symm f := by
    exact congrArg (fun k ↦ k.app _ (leftMappingSpace.obj₀Equiv.symm f)) hs
  let d := (π (yonedaEquiv.symm c)).app _ v.val
  have hd : (fiber q y).ι.app _ ((precomp q c y).app _ (leftMappingSpace.obj₀Equiv.symm f)) =
      d := by
    rw [← he, NatTrans.comp_app_apply]
    exact precompSpace.tgt_app_coe q c y _
  rw [hd]
  have hf : f.edge = q.app _ (yonedaEquiv ((join.coneIso 0).inv ≫
      (coslice.objEquiv v.val).val) : E _⦋0 + 1⦌) := by
    rw [← leftMappingSpace.obj₀Equiv_symm_apply_coe, ← hv, precompSpace.src_app_coe]
    rw [← Category.assoc, yonedaEquiv_comp]
  -- `v` is a vertex of the fibre of `E_{c/} ⟶ E` over `d`, an edge from `c` to `d`.
  let w : (fiber (π (yonedaEquiv.symm c)) d : SSet.{u}) _⦋0⦌ :=
    fiber.basePoint (π (yonedaEquiv.symm c)) (x := v.val) rfl
  refine ⟨leftMappingSpace.obj₀Equiv ((leftMappingSpace.cosliceFiberIso c d).hom.app _ w), ?_⟩
  rw [Edge.map_edge, leftMappingSpace.obj₀Equiv_apply_edge,
    leftMappingSpace.cosliceFiberIso_hom_app_coe, hf, fiber.coe_basePoint]

/-- Composition along `q` is independent of the section up to homotopy: any section
of `SSet.coslice.precompSpace.src`, followed by `tgt`, is homotopic to
`SSet.coslice.precomp`. -/
theorem exists_homotopy_precomp
    (s : (C.leftMappingSpace (q.app _ c) y : SSet.{u}) ⟶ (precompSpace q c y : SSet.{u}))
    (hs : s ≫ precompSpace.src q c y = 𝟙 _) :
    Nonempty (Homotopy (s ≫ precompSpace.tgt q c y) (precomp q c y)) := by
  have := isSplitEpi_of_rlp_monomorphisms (precompSpace.rlp_src q c y)
  rw [precomp]
  exact nonempty_homotopy_comp_section_comp (precompSpace.rlp_src q c y)
    _ s (section_ _) hs (IsSplitEpi.id _)

/-- For a left fibration `q : E ⟶ C` and a vertex `c` whose coslice projection `E_{c/} ⟶ E` is a
left fibration, composition with `c` detects whether `c` is initial: all the induced maps to
the fibres of `q` must be weak homotopy equivalences. The hypothesis on the coslice projection
holds when `C`, and hence `E`, is a quasicategory. -/
theorem isInitialVertex_iff_forall_isWeakHomotopyEquivalence_precomp
    [LeftFibration (π (yonedaEquiv.symm c))] :
    E.IsInitialVertex c ↔ ∀ y : C _⦋0⦌, IsWeakHomotopyEquivalence (precomp q c y) := by
  rw [isInitialVertex_iff_rlp_monomorphisms_π,
    LeftFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]
  refine forall_isWeaklyContractible_fiber_iff q (π (yonedaEquiv.symm c))
    (precompSpace.src q c) (precomp q c ·)
    (fun y ↦ isWeakHomotopyEquivalence_of_rlp_monomorphisms (precompSpace.rlp_src q c y))
    (exists_section_precomp q c ·) ?_
  intro y
  have : Fibration ((fiber q y).fromPreimage (π (yonedaEquiv.symm c))) :=
    precompSpace.fibration_tgt q c y
  rw [← rlp_monomorphisms_iff_isWeakHomotopyEquivalence,
    LeftFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]

end coslice

end SSet

/-! ### Cones over simplices as families of simplices -/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {X : SSet.{u}}

namespace slice

variable {n : ℕ}

/-- The map `X_{/p} ⟶ Fun(Δ[n + 1], X)` sending a cone over a simplex `p : Δ[n] ⟶ X` with base
`Δ[m]` to the family of `(n + 1)`-simplices of `X` parametrized by `Δ[m]`. -/
noncomputable def toIhom (p : Δ[n] ⟶ X) : slice p ⟶ (ihom Δ[n + 1]).obj X :=
  curry ((join.coneIso n).inv ▷ _ ≫ join.coneTensor _ Δ[n] ≫ (homEquiv (𝟙 (slice p))).val)

/-- The family of simplices associated with a map `F : Z ⟶ X_{/p}`, in terms of the corresponding
map `Z ⋆ Δ[n] ⟶ X`. -/
lemma comp_toIhom (p : Δ[n] ⟶ X) {Z : SSet.{u}} (F : Z ⟶ slice p) :
    F ≫ toIhom p = curry ((join.coneIso n).inv ▷ Z ≫ join.coneTensor Z Δ[n] ≫
      (homEquiv F).val) := by
  have h := homEquiv_comp_coe F (𝟙 _)
  rw [Category.comp_id] at h
  rw [toIhom, ← curry_natural_left, whisker_exchange_assoc, join.whiskerLeft_coneTensor_assoc, h]

/-- The value of `SSet.slice.toIhom p` at a simplex of the slice, as a map
`Δ[n + 1] ⊗ Δ[m] ⟶ X`. -/
lemma ihomObjEquiv_toIhom_app (p : Δ[n] ⟶ X) {m : ℕ} (σ : (slice p) _⦋m⦌) :
    ihomObjEquiv _ X ((toIhom p).app _ σ) =
      (join.coneIso n).inv ▷ _ ≫ join.coneTensor _ _ ≫ (objEquiv σ).val := by
  have h := objEquiv_app_coe (yonedaEquiv.symm σ) (yonedaEquiv (𝟙 _))
  rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    join.map_id, Category.id_comp] at h
  rw [ihomObjEquiv_apply, ← yonedaEquiv_symm_comp, comp_toIhom, uncurry_curry, h]

/-- The face of `SSet.slice.toIhom p` opposite to a vertex of `Δ[n]` is the corresponding map for a
face of `p`. -/
@[reassoc]
lemma toIhom_comp_pre_δ_succ {p : Δ[n + 1] ⟶ X} {q : Δ[n] ⟶ X} (i : Fin (n + 2))
    (h : stdSimplex.δ i ≫ p ≫ 𝟙 X = q) :
    toIhom p ≫ (pre (stdSimplex.δ i.succ)).app X = map (stdSimplex.δ i) (𝟙 X) h ≫ toIhom q := by
  rw [comp_toIhom, toIhom, curry_pre_app, homEquiv_map_coe, Category.comp_id,
    ← comp_whiskerRight_assoc, join.δ_succ_comp_coneIso_inv, comp_whiskerRight_assoc,
    join.map_whiskerRight_coneTensor_assoc]

/-- The face of `SSet.slice.toIhom p` opposite to the cone point is constant at `p`. -/
@[reassoc]
lemma toIhom_comp_pre_δ_zero (p : Δ[n] ⟶ X) :
    toIhom p ≫ (pre (stdSimplex.δ 0)).app X = const ((ihomObj₀Equiv _ X).symm p) := by
  rw [toIhom, curry_pre_app, ← comp_whiskerRight_assoc, join.δ_zero_comp_coneIso_inv,
    join.inr_whiskerRight_coneTensor_assoc, (homEquiv (𝟙 (slice p))).property,
    const_ihomObj₀Equiv_symm]

end slice

namespace rightMappingSpace

variable {x y z : X _⦋0⦌}

/-- On the fiber of `X_{/y} ⟶ X` over `x`, the map `X_{/y} ⟶ Fun(Δ[1], X)` is the comparison
`Hom^R_X(x, y) ⟶ Hom_X(x, y)`. -/
lemma sliceFiberIso_inv_ι_toIhom (x y : X _⦋0⦌) :
    (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι ≫
      slice.toIhom (yonedaEquiv.symm y) = toMappingSpace x y ≫ (X.mappingSpace x y).ι := by
  ext ⟨⟨m⟩⟩ s
  refine (ihomObjEquiv _ X).injective ((slice.ihomObjEquiv_toIhom_app _ _).trans ?_)
  refine Eq.trans ?_ (ihomObjEquiv_toMappingSpace_app_coe s).symm
  refine Eq.trans (congrArg (fun t ↦ _ ≫ _ ≫ t) (sliceFiberIso_inv_app_coe x y s)) ?_
  rw [← join.coneIso_inv_whiskerRight_coneTensor_joinVertexIso_hom]
  -- The two sides differ by associativity of composition.
  exact (Category.assoc _ _ _).symm

namespace postcompSpace

variable (x) (g : Edge y z)

private lemma ι_toIhom_pre_δ_two :
    ((postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge)) ≫
      (pre (stdSimplex.δ 2)).app X = (src x g ≫ toMappingSpace x y) ≫ (X.mappingSpace x y).ι := by
  have h := slice.toIhom_comp_pre_δ_succ (p := yonedaEquiv.symm g.edge) (q := yonedaEquiv.symm y) 1
    (by simp)
  rw [Category.assoc, Category.assoc, ← sliceFiberIso_inv_ι_toIhom,
    src_comp_sliceFiberIso_inv_ι_assoc, ← h, Fin.succ_one_eq_two]

private lemma ι_toIhom_pre_δ_one :
    ((postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge)) ≫
      (pre (stdSimplex.δ 1)).app X = (tgt x g ≫ toMappingSpace x z) ≫ (X.mappingSpace x z).ι := by
  have h := slice.toIhom_comp_pre_δ_succ (p := yonedaEquiv.symm g.edge) (q := yonedaEquiv.symm z) 0
    (by simp)
  rw [Category.assoc, Category.assoc, ← sliceFiberIso_inv_ι_toIhom,
    tgt_comp_sliceFiberIso_inv_ι_assoc, ← h, Fin.succ_zero_eq_one]

private lemma ι_toIhom_pre_δ_zero :
    ((postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge)) ≫
      (pre (stdSimplex.δ 0)).app X =
        const (mappingSpace.obj₀Equiv.symm g) ≫ (X.mappingSpace y z).ι := by
  rw [Category.assoc, slice.toIhom_comp_pre_δ_zero, comp_const, const_comp]
  exact congrArg const (mappingSpace.obj₀Equiv_symm_apply_coe g).symm

private lemma exists_toTriangleSpace :
    ∃ τ : (postcompSpace x g : SSet.{u}) ⟶ (X.triangleSpace x y z : SSet.{u}),
      τ ≫ (X.triangleSpace x y z).ι =
          (postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge) ∧
        τ ≫ triangleSpace.edge₀₁ x y z = src x g ≫ toMappingSpace x y ∧
        τ ≫ triangleSpace.edge₁₂ x y z = const (mappingSpace.obj₀Equiv.symm g) ∧
        τ ≫ triangleSpace.edge₀₂ x y z = tgt x g ≫ toMappingSpace x z :=
  triangleSpace.exists_lift _ _ _ _ (ι_toIhom_pre_δ_two x g) (ι_toIhom_pre_δ_zero x g)
    (ι_toIhom_pre_δ_one x g)

/-- The map sending a cone over an edge `g : y ⟶ z` with cone point `x` to the associated family of
triangles on `x`, `y`, `z`. Its last edge is constant at `g`, and its other edges are the
restrictions to the source and to the target of `g`. It is determined by its composite with the
inclusion into `Fun(Δ[2], X)` (`toTriangleSpace_ι`). -/
noncomputable def toTriangleSpace :
    (postcompSpace x g : SSet.{u}) ⟶ (X.triangleSpace x y z : SSet.{u}) :=
  (exists_toTriangleSpace x g).choose

/-- The family of triangles of `toTriangleSpace x g` is the restriction to the cones over `g` with
cone point `x` of the map from the slice to `Fun(Δ[2], X)`. -/
@[reassoc (attr := simp)]
lemma toTriangleSpace_ι :
    toTriangleSpace x g ≫ (X.triangleSpace x y z).ι =
      (postcompSpace x g).ι ≫ slice.toIhom (yonedaEquiv.symm g.edge) :=
  (exists_toTriangleSpace x g).choose_spec.1

@[reassoc (attr := simp)]
lemma toTriangleSpace_edge₀₁ :
    toTriangleSpace x g ≫ triangleSpace.edge₀₁ x y z = src x g ≫ toMappingSpace x y :=
  (exists_toTriangleSpace x g).choose_spec.2.1

@[reassoc (attr := simp)]
lemma toTriangleSpace_edge₁₂ :
    toTriangleSpace x g ≫ triangleSpace.edge₁₂ x y z =
      const (mappingSpace.obj₀Equiv.symm g) :=
  (exists_toTriangleSpace x g).choose_spec.2.2.1

@[reassoc (attr := simp)]
lemma toTriangleSpace_edge₀₂ :
    toTriangleSpace x g ≫ triangleSpace.edge₀₂ x y z = tgt x g ≫ toMappingSpace x z :=
  (exists_toTriangleSpace x g).choose_spec.2.2.2

end postcompSpace

end rightMappingSpace

end SSet
