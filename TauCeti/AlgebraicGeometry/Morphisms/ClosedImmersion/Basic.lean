/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sets.Opens

/-!
# Closed immersions over a base

Mathlib's `IsClosedImmersion.lift` factors a scheme morphism through a closed immersion
when the defining ideal vanishes on the source. The factor remains over the same base.
When the morphism is itself a closed immersion, so is the lift
(`AlgebraicGeometry.IsClosedImmersion.isClosedImmersion_lift`).
This file packages that lift in `Over S`, for use with structure maps of group schemes, and as
the bijection `TauCeti.AlgebraicGeometry.overHomEquivOfIsClosedImmersion` between morphisms into the
source of a closed immersion and morphisms into its target whose kernel contains its kernel.
The closed subscheme of an ideal sheaf of a scheme over `S` is a scheme over `S`, with a closed
immersion into it (`AlgebraicGeometry.Scheme.IdealSheafData.subschemeOverι`).
Sections over a base with at most one point are also closed immersions.

A closed immersion also preserves the height of every point for the specialization order
(`AlgebraicGeometry.Scheme.Hom.height_apply_eq_height`): the closure of a point of the source is
carried homeomorphically onto the closure of its image. So the dimension of the closure of a point
can be computed in a closed subscheme or in the ambient scheme alike.

The inclusion of an open subscheme is a closed immersion exactly when its underlying set is
closed (an instance when closedness is recorded by `Fact`), so every member of a
pairwise-disjoint open cover has a closed-immersion inclusion.
These inclusions support clopen decompositions.
An immersion which is both open and closed has a bundled clopen range
(`AlgebraicGeometry.Scheme.Hom.clopensRange`).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

universe u

variable {S : Scheme.{u}} {X Y Z : Over S}

/-- A section over a base with at most one point is a closed immersion. -/
instance isClosedImmersion_section [Subsingleton S] (x : Over.mk (𝟙 S) ⟶ X) :
    IsClosedImmersion x.left :=
  isClosedImmersion_of_comp_eq_id X.hom x.left (Over.w x)

/-- Factor a morphism over `S` through a closed immersion over `S`, when the defining ideal
of the immersion vanishes on the morphism. -/
noncomputable def closedImmersionOverLift (i : X ⟶ Y) (f : Z ⟶ Y)
    [IsClosedImmersion i.left] (h : i.left.ker ≤ f.left.ker) : Z ⟶ X :=
  Over.homMk (IsClosedImmersion.lift i.left f.left h) (by
    rw [← i.w, ← Category.assoc, IsClosedImmersion.lift_fac, f.w])

/-- The underlying scheme morphism of the lift is Mathlib's closed-immersion lift. -/
@[simp]
theorem closedImmersionOverLift_left (i : X ⟶ Y) (f : Z ⟶ Y)
    [IsClosedImmersion i.left] (h : i.left.ker ≤ f.left.ker) :
    (closedImmersionOverLift i f h).left = IsClosedImmersion.lift i.left f.left h := (rfl)

/-- The lift factors the original morphism over the base. -/
@[reassoc (attr := simp)]
theorem closedImmersionOverLift_comp (i : X ⟶ Y) (f : Z ⟶ Y)
    [IsClosedImmersion i.left] (h : i.left.ker ≤ f.left.ker) :
    closedImmersionOverLift i f h ≫ i = f := by
  ext
  simp

end TauCeti

/-- The lift of a closed immersion `g` along a closed immersion `f` is a closed immersion. -/
instance AlgebraicGeometry.IsClosedImmersion.isClosedImmersion_lift {X Y Z : Scheme}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsClosedImmersion f] [IsClosedImmersion g] (H : f.ker ≤ g.ker) :
    IsClosedImmersion (IsClosedImmersion.lift f g H) :=
  have : IsClosedImmersion (IsClosedImmersion.lift f g H ≫ f) := by
    rw [IsClosedImmersion.lift_fac]
    infer_instance
  .of_comp_isClosedImmersion _ f

namespace AlgebraicGeometry.Scheme.Hom

open TopologicalSpace

/-- The range of a scheme morphism which is both an open and a closed immersion. -/
def clopensRange {U X : Scheme.{u}} (s : U ⟶ X) [IsOpenImmersion s] [IsClosedImmersion s] :
    Clopens X :=
  ⟨s.opensRange, by rw [coe_opensRange]; exact s.isClosedEmbedding.isClosed_range,
    s.opensRange.isOpen⟩

/-- The open underlying the clopen range is the open range. -/
@[simp]
theorem clopensRange_toOpens {U X : Scheme.{u}} (s : U ⟶ X) [IsOpenImmersion s]
    [IsClosedImmersion s] : s.clopensRange.toOpens = s.opensRange :=
  (rfl)

/-- The set underlying the clopen range is the range on points. -/
@[simp]
theorem coe_clopensRange {U X : Scheme.{u}} (s : U ⟶ X) [IsOpenImmersion s]
    [IsClosedImmersion s] : (s.clopensRange : Set X) = Set.range s :=
  coe_opensRange s

/-- Membership in the clopen range is membership in the range on points. -/
@[simp]
theorem mem_clopensRange {U X : Scheme.{u}} (s : U ⟶ X) [IsOpenImmersion s]
    [IsClosedImmersion s] {x : X} : x ∈ s.clopensRange ↔ x ∈ Set.range s := by
  rw [← SetLike.mem_coe, coe_clopensRange]

/-- A closed immersion preserves the height of points for the specialization order, that is, the
dimension of the closure of a point, since its underlying map is a closed embedding. -/
@[simp]
theorem height_apply_eq_height {X Y : Scheme} (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    Order.height (f x) = Order.height x :=
  f.isClosedEmbedding.height_apply_eq_height x

variable {X Z : Scheme.{u}}

/-- A nonempty open in a closed subscheme strictly enlarges a disjoint open of the
ambient scheme, with inverse image contained in the chosen open of the subscheme. -/
theorem exists_lt_and_preimage_le (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens)
    (hU : Disjoint (U : Set X) (Set.range i)) (W : Z.Opens) (hW : (W : Set Z).Nonempty) :
    ∃ V : X.Opens, U < V ∧ i ⁻¹ᵁ V ≤ W := by
  let P : X.Opens := ⟨(i.base '' (W : Set Z)ᶜ)ᶜ,
    (i.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have outside (z : Z) : i z ∉ U := fun hz ↦
    (Set.disjoint_left.mp hU) hz ⟨z, rfl⟩
  refine ⟨U ⊔ P, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hW
    refine lt_of_le_of_ne le_sup_left fun he ↦ outside z ?_
    rw [he, TopologicalSpace.Opens.mem_sup]
    refine Or.inr fun ⟨w, hw, heq⟩ ↦ hw ?_
    rwa [i.isClosedEmbedding.injective heq]
  · intro z hz
    rw [Scheme.Hom.mem_preimage, TopologicalSpace.Opens.mem_sup] at hz
    obtain hz | hz := hz
    · exact (outside z hz).elim
    · by_contra h
      exact hz ⟨z, h, rfl⟩

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Opens

/-- The inclusion of an open subscheme is a closed immersion exactly when its underlying set is
closed. -/
@[simp]
theorem isClosedImmersion_ι_iff {X : Scheme} (U : X.Opens) :
    IsClosedImmersion U.ι ↔ IsClosed (U : Set X) := by
  rw [IsClosedImmersion.iff_isPreimmersion, range_ι]
  exact and_iff_right inferInstance

/-- The inclusion of an open subscheme whose underlying set is closed is a closed immersion, as an
instance for a clopen subscheme recorded by `Fact`. -/
instance isClosedImmersion_ι_of_fact_isClosed {X : Scheme} (U : X.Opens)
    [h : Fact (IsClosed (U : Set X))] : IsClosedImmersion U.ι :=
  U.isClosedImmersion_ι_iff.mpr h.out

end AlgebraicGeometry.Scheme.Opens

namespace TauCeti

namespace AlgebraicGeometry

/-- Every inclusion in a pairwise-disjoint open cover is a closed immersion. -/
theorem isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top {X : Scheme} {J : Type*}
    (U : J → X.Opens)
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) (j : J) :
    IsClosedImmersion (U j).ι :=
  (U j).isClosedImmersion_ι_iff.mpr
    (TauCeti.TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top
      U hcover hdisj j).isClosed

/-- Morphisms over `S` into the source of a closed immersion `f : Y ⟶ X` are the morphisms into
`X` whose kernel contains that of `f`: the inverse is `TauCeti.closedImmersionOverLift`. -/
noncomputable def overHomEquivOfIsClosedImmersion
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsClosedImmersion f.left] :
    (T ⟶ Y) ≃ { x : T ⟶ X // f.left.ker ≤ x.left.ker } where
  toFun y := ⟨y ≫ f, Scheme.Hom.le_ker_comp y.left f.left⟩
  invFun x := closedImmersionOverLift f x.val x.property
  left_inv y := by
    ext1
    rw [← cancel_mono f.left, closedImmersionOverLift_left]
    exact IsClosedImmersion.lift_fac _ _ _
  right_inv x := Subtype.ext (closedImmersionOverLift_comp _ _ _)

/-- The bijection `overHomEquivOfIsClosedImmersion f` is composition with `f`. -/
@[simp]
theorem overHomEquivOfIsClosedImmersion_apply_coe
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsClosedImmersion f.left] (y : T ⟶ Y) :
    (overHomEquivOfIsClosedImmersion f y).val = y ≫ f :=
  (rfl)

/-- The inverse of `overHomEquivOfIsClosedImmersion f` is a lift through `f`. -/
@[reassoc (attr := simp)]
theorem overHomEquivOfIsClosedImmersion_symm_comp
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsClosedImmersion f.left]
    (x : { x : T ⟶ X // f.left.ker ≤ x.left.ker }) :
    (overHomEquivOfIsClosedImmersion f).symm x ≫ f = x.val :=
  congrArg Subtype.val ((overHomEquivOfIsClosedImmersion f).apply_symm_apply x)

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The closed subscheme cut out by an ideal sheaf `I` of a scheme `X` over `S`, as a scheme over
`S` through `X`, with its inclusion into `X`. -/
noncomputable abbrev subschemeOverι {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) :
    Over.mk (I.subschemeι ≫ X.hom) ⟶ X :=
  Over.homMk I.subschemeι

instance {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) :
    IsClosedImmersion I.subschemeOverι.left :=
  inferInstanceAs (IsClosedImmersion I.subschemeι)

instance {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) : Mono I.subschemeOverι :=
  (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono I.subschemeι))

end AlgebraicGeometry.Scheme.IdealSheafData
