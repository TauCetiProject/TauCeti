/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.UnitInterval.Half
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.UnitInterval.Basic

/-!
# The open cover of a double mapping cylinder by its lower and upper part

Let `D` be the double mapping cylinder of a span `A ← C → B`, with maps `f : C → A` and `g : C → B`,
and its height function `D → [0, 1]` (`TauCeti.GraphOfSpaces.segmentHeight`). The points below
height `2/3` and the points above height `1/3` form an open cover of `D`. Reparametrising the height
deforms the first set to `A`, the second to `B` and their intersection to the slice at height `1/2`,
which is a copy of `C` (`TauCeti.GraphOfSpaces.segmentMid`). Under these identifications the
inclusions of the intersection are `f` and `g`, up to homotopy. So statements about `D` which are
local in this sense, such as Mather's cube theorem and statements on homology or fundamental groups,
follow from their versions for open covers.

## Main declarations

* `TauCeti.GraphOfSpaces.lowerHeights`, `TauCeti.GraphOfSpaces.upperHeights`: the open cover of
  `[0, 1]` whose preimages under the height cover `D`.
* `TauCeti.GraphOfSpaces.isWeakHomotopyEquivalence_segmentInl_codRestrict`,
  `TauCeti.GraphOfSpaces.isWeakHomotopyEquivalence_segmentInr_codRestrict`,
  `TauCeti.GraphOfSpaces.isWeakHomotopyEquivalence_segmentMid_codRestrict`: the inclusions of `A`,
  `B` and `C` into the lower part, the upper part and their intersection are weak homotopy
  equivalences.
* `TauCeti.GraphOfSpaces.homotopic_inclusion_comp_segmentMid_left`,
  `TauCeti.GraphOfSpaces.homotopic_inclusion_comp_segmentMid_right`: the inclusions of the
  intersection into the two parts correspond to `f` and `g`.
-/

public section

open Set Topology unitInterval

namespace TauCeti

namespace GraphOfSpaces

universe u v

section Height

variable {A B : Type u} {C : Type v} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {f : C(C, A)} {g : C(C, B)}

/-! ### Reparametrising the height -/

variable (k : C(I, I)) (h₀ : k 0 = 0) (h₁ : k 1 = 1)

variable (f g) in
/-- The deformation of the double mapping cylinder which moves the points of height `t` linearly to
height `k t`, for a map `k : [0, 1] → [0, 1]` which fixes the ends. -/
private noncomputable def segmentReparam (s : I) :
    C((segment f g).TotalSpace, (segment f g).TotalSpace) :=
  segmentLift f g (segmentInl f g) (segmentInr f g)
    (((segment f g).cylinder false).comp ((ContinuousMap.id C).prodMap
      ⟨fun t ↦ Icc.convexComb t (k t) s,
        Icc.continuous_convexComb_prod.comp (f := fun t ↦ (t, k t, s)) (by fun_prop)⟩))
    (fun p ↦ .trans (by simp [h₀, -segment_cylinder_false_zero])
      ((segment_cylinder_false_zero f g p).trans (segmentInl_apply ..).symm))
    (fun p ↦ .trans (by simp [h₁, -segment_cylinder_false_one])
      ((segment_cylinder_false_one f g p).trans (segmentInr_apply ..).symm))

private theorem segmentReparam_vertexIncl_false (s : I) (a : A) :
    segmentReparam f g k h₀ h₁ s ((segment f g).vertexIncl false a) =
      (segment f g).vertexIncl false a :=
  (segmentLift_vertex_false ..).trans (segmentInl_apply ..)

private theorem segmentReparam_vertexIncl_true (s : I) (b : B) :
    segmentReparam f g k h₀ h₁ s ((segment f g).vertexIncl true b) =
      (segment f g).vertexIncl true b :=
  (segmentLift_vertex_true ..).trans (segmentInr_apply ..)

private theorem segmentReparam_cylinder_false (s : I) (x : C × I) :
    segmentReparam f g k h₀ h₁ s ((segment f g).cylinder false x) =
      (segment f g).cylinder false (x.1, Icc.convexComb x.2 (k x.2) s) :=
  segmentLift_cylinder_false ..

attribute [local simp] segmentReparam_vertexIncl_false segmentReparam_vertexIncl_true
  segmentReparam_cylinder_false

private theorem continuous_segmentReparam :
    Continuous fun x : (segment f g).TotalSpace × I ↦ segmentReparam f g k h₀ h₁ x.2 x.1 := by
  refine TotalSpace.continuous_prod_iff.2 ⟨fun v ↦ ?_, fun e ↦ ?_⟩
  · cases v <;> simpa using by fun_prop
  · have h : Continuous fun x : (C × I) × I ↦ (segment f g).cylinder false
        (x.1.1, Icc.convexComb x.1.2 (k x.1.2) x.2) :=
      ((segment f g).cylinder false).continuous.comp <| (by fun_prop : Continuous _).prodMk <|
        Icc.continuous_convexComb_prod.comp
          (f := fun x : (C × I) × I ↦ (x.1.2, k x.1.2, x.2)) (by fun_prop)
    cases e
    · exact h.congr fun x ↦ (segmentReparam_cylinder_false k h₀ h₁ x.2 x.1).symm
    · exact (h.comp (f := fun x : (C × I) × I ↦ ((x.1.1, σ x.1.2), x.2)) (by fun_prop)).congr
        fun x ↦ by simp

private theorem segmentHeight_segmentReparam (s : I) (x : (segment f g).TotalSpace) :
    segmentHeight f g (segmentReparam f g k h₀ h₁ s x) =
      Icc.convexComb (segmentHeight f g x) (k (segmentHeight f g x)) s := by
  induction x using segment_ind <;> simp [h₀, h₁]

private theorem segmentReparam_eq_self (s : I) (x : (segment f g).TotalSpace)
    (hx : k (segmentHeight f g x) = segmentHeight f g x) :
    segmentReparam f g k h₀ h₁ s x = x := by
  induction x using segment_ind <;> simp_all

private theorem segmentReparam_zero (x : (segment f g).TotalSpace) :
    segmentReparam f g k h₀ h₁ 0 x = x := by
  induction x using segment_ind <;> simp

include h₀ h₁ in
/-- Let `J` be an interval of heights. If some map `k : [0, 1] → [0, 1]` which fixes the ends sends
`J` to `t`, then the part of the double mapping cylinder with heights in `J` deforms to the slice at
height `t`. -/
private theorem isWeakHomotopyEquivalence_codRestrict_of_height {M : Type*} [TopologicalSpace M]
    {ι : C(M, (segment f g).TotalSpace)} (hι : IsEmbedding ι) {J : Set I} (hJ : J.OrdConnected)
    {t : I} (hrange : range ι = segmentHeight f g ⁻¹' {t}) (hk : ∀ s ∈ J, k s = t)
    {U : Set (segment f g).TotalSpace} (hU : U = segmentHeight f g ⁻¹' J) (hιU : ∀ m, ι m ∈ U) :
    (ι.codRestrict U hιU).IsWeakHomotopyEquivalence := by
  subst hU
  have hheight (m) : segmentHeight f g (ι m) = t := hrange.subset (mem_range_self m)
  have ht (m : M) : t ∈ J := hheight m ▸ hιU m
  have hΦ₁ (x : segmentHeight f g ⁻¹' J) : segmentReparam f g k h₀ h₁ 1 x ∈ range ι := by
    rw [hrange, mem_preimage, segmentHeight_segmentReparam, Icc.convexComb_one]
    exact hk _ x.property
  have hΦ (s : I) (x : segmentHeight f g ⁻¹' J) :
      segmentReparam f g k h₀ h₁ s x ∈ segmentHeight f g ⁻¹' J := by
    rw [mem_preimage, segmentHeight_segmentReparam, hk _ x.property]
    exact hJ.convexComb_mem x.property (ht (hΦ₁ x).choose) s
  let r : C(segmentHeight f g ⁻¹' J, M) :=
    ⟨fun x ↦ hι.toHomeomorph.symm ⟨segmentReparam f g k h₀ h₁ 1 x, hΦ₁ x⟩, by fun_prop⟩
  have hr (x) : ι (r x) = segmentReparam f g k h₀ h₁ 1 x :=
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨_, hΦ₁ x⟩)
  have hrι : Function.LeftInverse r (ι.codRestrict _ hιU) := fun m ↦
    hι.injective <| by simp [hr, segmentReparam_eq_self, hheight, hk t (ht m)]
  have hιr : ((ι.codRestrict _ hιU).comp r).Homotopic (.id _) := by
    refine .symm ⟨⟨⟨fun x ↦ ⟨segmentReparam f g k h₀ h₁ x.1 x.2, hΦ x.1 x.2⟩, ?_⟩, ?_, ?_⟩⟩
    · exact ((continuous_segmentReparam k h₀ h₁).comp
        (f := fun x : I × (segmentHeight f g ⁻¹' J) ↦ (x.2.val, x.1)) (by fun_prop)).subtype_mk _
    · exact fun x ↦ Subtype.ext (segmentReparam_zero k h₀ h₁ _)
    · exact fun x ↦ Subtype.ext (by simp [hr])
  rw [← ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun _ r hrι hιr]
  exact ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence _

/-! ### The lower, middle and upper part of the double mapping cylinder -/

/-- The points of `[0, 1]` below `2/3`. The part of a double mapping cylinder with these heights is
an open neighbourhood of the first vertex space. -/
noncomputable def lowerHeights : Set I := Subtype.val ⁻¹' Iio (2 / 3)

/-- The points of `[0, 1]` above `1/3`. The part of a double mapping cylinder with these heights is
an open neighbourhood of the second vertex space. -/
noncomputable def upperHeights : Set I := Subtype.val ⁻¹' Ioi (1 / 3)

@[simp]
theorem mem_lowerHeights {t : I} : t ∈ lowerHeights ↔ (t : ℝ) < 2 / 3 := Iff.rfl

@[simp]
theorem mem_upperHeights {t : I} : t ∈ upperHeights ↔ 1 / 3 < (t : ℝ) := Iff.rfl

theorem isOpen_lowerHeights : IsOpen lowerHeights := isOpen_Iio.preimage continuous_subtypeVal

theorem isOpen_upperHeights : IsOpen upperHeights := isOpen_Ioi.preimage continuous_subtypeVal

/-- The two sets of heights cover `[0, 1]`. -/
theorem lowerHeights_union_upperHeights : lowerHeights ∪ upperHeights = univ :=
  eq_univ_of_forall fun t ↦ (lt_or_ge (t : ℝ) (2 / 3)).imp id fun h ↦
    (by norm_num : (1 / 3 : ℝ) < 2 / 3).trans_le h

/-- The midpoint of `[0, 1]` lies both below `2/3` and above `1/3`. -/
theorem half_mem_lowerHeights_inter_upperHeights : half ∈ lowerHeights ∩ upperHeights := by
  constructor <;> simp only [mem_lowerHeights, mem_upperHeights, coe_half] <;> norm_num

theorem zero_mem_lowerHeights : (0 : I) ∈ lowerHeights := by simp

theorem one_mem_upperHeights : (1 : I) ∈ upperHeights := by norm_num

theorem ordConnected_lowerHeights : lowerHeights.OrdConnected :=
  ordConnected_Iio.preimage_mono (Subtype.val_monotone _)

theorem ordConnected_upperHeights : upperHeights.OrdConnected :=
  ordConnected_Ioi.preimage_mono (Subtype.val_monotone _)

variable (f g) in
/-- The lower and the upper part cover the double mapping cylinder. -/
theorem segmentHeight_preimage_lowerHeights_union_upperHeights :
    segmentHeight f g ⁻¹' lowerHeights ∪ segmentHeight f g ⁻¹' upperHeights = univ := by
  rw [← preimage_union, lowerHeights_union_upperHeights, preimage_univ]

/-- The inclusion of the first vertex space into the part of the double mapping cylinder below
height `2/3` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_segmentInl_codRestrict
    {U : Set (segment f g).TotalSpace} (hU : U = segmentHeight f g ⁻¹' lowerHeights)
    (h : ∀ a, segmentInl f g a ∈ U) :
    ((segmentInl f g).codRestrict U h).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_codRestrict_of_height
    ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * t - 2), by fun_prop⟩
    (projIcc_of_le_left zero_le_one (by norm_num))
    (projIcc_of_right_le zero_le_one (by norm_num))
    (isClosedEmbedding_segmentInl f g).isEmbedding ordConnected_lowerHeights (range_segmentInl f g)
    (fun t ht ↦ projIcc_of_le_left zero_le_one (by linarith [mem_Iio.1 ht])) hU h

/-- The inclusion of the second vertex space into the part of the double mapping cylinder above
height `1/3` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_segmentInr_codRestrict
    {U : Set (segment f g).TotalSpace} (hU : U = segmentHeight f g ⁻¹' upperHeights)
    (h : ∀ b, segmentInr f g b ∈ U) :
    ((segmentInr f g).codRestrict U h).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_codRestrict_of_height
    ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * t), by fun_prop⟩
    (projIcc_of_le_left zero_le_one (by norm_num))
    (projIcc_of_right_le zero_le_one (by norm_num))
    (isClosedEmbedding_segmentInr f g).isEmbedding ordConnected_upperHeights (range_segmentInr f g)
    (fun t ht ↦ projIcc_of_right_le zero_le_one (by linarith [mem_Ioi.1 ht])) hU h

variable (f g) in
/-- The slice of the double mapping cylinder at height `1/2`. -/
noncomputable def segmentMid : C(C, (segment f g).TotalSpace) :=
  ((segment f g).cylinder false).comp ((ContinuousMap.id C).prodMk (.const C half))

theorem segmentMid_apply (c : C) :
    segmentMid f g c = (segment f g).cylinder false (c, half) := (rfl)

/-- The inclusion of the slice at height `1/2`, a copy of the source of the span, into the part of
the double mapping cylinder between the heights `1/3` and `2/3` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_segmentMid_codRestrict
    {U : Set (segment f g).TotalSpace}
    (hU : U = segmentHeight f g ⁻¹' (lowerHeights ∩ upperHeights))
    (h : ∀ c, segmentMid f g c ∈ U) :
    ((segmentMid f g).codRestrict U h).IsWeakHomotopyEquivalence := by
  obtain ⟨h₀, h₁⟩ := half_mem_Ioo
  refine isWeakHomotopyEquivalence_codRestrict_of_height
    ⟨fun t ↦ projIcc 0 1 zero_le_one (max (min (3 * t / 2) (1 / 2)) ((3 * t - 1) / 2)),
      by fun_prop⟩ (projIcc_of_le_left zero_le_one (by norm_num))
    (projIcc_of_right_le zero_le_one (by norm_num))
    (isEmbedding_segment_cylinder_false f g h₀ h₁)
    (ordConnected_lowerHeights.inter ordConnected_upperHeights)
    (range_segment_cylinder_false f g h₀.ne' h₁.ne) (fun t ht ↦ ?_) hU h
  have e₁ : min (3 * (t : ℝ) / 2) (1 / 2) = 1 / 2 :=
    min_eq_right (by linarith [mem_Ioi.1 ht.2])
  have e₂ : max (1 / 2 : ℝ) ((3 * t - 1) / 2) = 1 / 2 :=
    max_eq_left (by linarith [mem_Iio.1 ht.1])
  simp only [ContinuousMap.coe_mk, e₁, e₂]
  exact projIcc_of_mem zero_le_one half.property

/-- The slice has height `1/2`. -/
@[simp]
theorem segmentHeight_segmentMid (c : C) : segmentHeight f g (segmentMid f g c) = half :=
  segmentHeight_cylinder_false f g _

/-- The slice at height `1/2` lies in both parts of the cover. -/
theorem segmentMid_mem_lowerHeights_inter_upperHeights (c : C) : segmentMid f g c ∈
    segmentHeight f g ⁻¹' lowerHeights ∩ segmentHeight f g ⁻¹' upperHeights := by
  simpa only [mem_inter_iff, mem_preimage, segmentHeight_segmentMid] using
    half_mem_lowerHeights_inter_upperHeights

/-- The first vertex space lies in the lower part of the cover. -/
theorem segmentInl_mem_lowerHeights (a : A) :
    segmentInl f g a ∈ segmentHeight f g ⁻¹' lowerHeights := by
  simp

/-- The second vertex space lies in the upper part of the cover. -/
theorem segmentInr_mem_upperHeights (b : B) :
    segmentInr f g b ∈ segmentHeight f g ⁻¹' upperHeights := by
  norm_num

variable (f g) in
/-- The path from the first vertex space to the slice at height `1/2`. -/
noncomputable def segmentInlHomotopy :
    ((segmentInl f g).comp f).Homotopy (segmentMid f g) where
  toFun x := (segment f g).cylinder false (x.2, Icc.convexComb 0 half x.1)
  continuous_toFun := by
    have := Icc.continuous_convexComb 0 half
    fun_prop
  map_zero_left c := by simp [segment_cylinder_false_zero f g c]
  map_one_left c := by simp [segmentMid_apply]

@[simp]
theorem segmentInlHomotopy_apply (x : I × C) : segmentInlHomotopy f g x =
    (segment f g).cylinder false (x.2, Icc.convexComb 0 half x.1) := (rfl)

/-- The homotopy from the first vertex space moves linearly from height `0` to height `1/2`. -/
theorem segmentHeight_segmentInlHomotopy (x : I × C) :
    segmentHeight f g (segmentInlHomotopy f g x) = Icc.convexComb 0 half x.1 := by
  simp

/-- The homotopy from the first vertex space stays in the lower part of the cover. -/
theorem segmentInlHomotopy_mem_lowerHeights (x : I × C) :
    segmentInlHomotopy f g x ∈ segmentHeight f g ⁻¹' lowerHeights := by
  rw [mem_preimage, segmentHeight_segmentInlHomotopy]
  exact ordConnected_lowerHeights.convexComb_mem zero_mem_lowerHeights
    half_mem_lowerHeights_inter_upperHeights.1 x.1

variable (f g) in
/-- The path from the second vertex space to the slice at height `1/2`. -/
noncomputable def segmentInrHomotopy :
    ((segmentInr f g).comp g).Homotopy (segmentMid f g) where
  toFun x := (segment f g).cylinder false (x.2, Icc.convexComb 1 half x.1)
  continuous_toFun := by
    have := Icc.continuous_convexComb 1 half
    fun_prop
  map_zero_left c := by simp [segment_cylinder_false_one f g c]
  map_one_left c := by simp [segmentMid_apply]

@[simp]
theorem segmentInrHomotopy_apply (x : I × C) : segmentInrHomotopy f g x =
    (segment f g).cylinder false (x.2, Icc.convexComb 1 half x.1) := (rfl)

/-- The homotopy from the second vertex space moves linearly from height `1` to height `1/2`. -/
theorem segmentHeight_segmentInrHomotopy (x : I × C) :
    segmentHeight f g (segmentInrHomotopy f g x) = Icc.convexComb 1 half x.1 := by
  simp

/-- The homotopy from the second vertex space stays in the upper part of the cover. -/
theorem segmentInrHomotopy_mem_upperHeights (x : I × C) :
    segmentInrHomotopy f g x ∈ segmentHeight f g ⁻¹' upperHeights := by
  rw [mem_preimage, segmentHeight_segmentInrHomotopy]
  exact ordConnected_upperHeights.convexComb_mem one_mem_upperHeights
    half_mem_lowerHeights_inter_upperHeights.2 x.1

variable (f g) in
/-- The inclusion of the slice at height `1/2` into the lower part of the double mapping cylinder is
homotopic to `f`, followed by the inclusion of the first vertex space. -/
theorem homotopic_inclusion_comp_segmentMid_left :
    ((ContinuousMap.inclusion inter_subset_left).comp
      ((segmentMid f g).codRestrict _ segmentMid_mem_lowerHeights_inter_upperHeights)).Homotopic
      (((segmentInl f g).codRestrict _ segmentInl_mem_lowerHeights).comp f) :=
  .symm ⟨{
    toFun x := ⟨segmentInlHomotopy f g x, segmentInlHomotopy_mem_lowerHeights x⟩
    continuous_toFun := by fun_prop
    map_zero_left c := Subtype.ext (by simp)
    map_one_left c := Subtype.ext (by simp) }⟩

variable (f g) in
/-- The inclusion of the slice at height `1/2` into the upper part of the double mapping cylinder is
homotopic to `g`, followed by the inclusion of the second vertex space. -/
theorem homotopic_inclusion_comp_segmentMid_right :
    ((ContinuousMap.inclusion inter_subset_right).comp
      ((segmentMid f g).codRestrict _ segmentMid_mem_lowerHeights_inter_upperHeights)).Homotopic
      (((segmentInr f g).codRestrict _ segmentInr_mem_upperHeights).comp g) :=
  .symm ⟨{
    toFun x := ⟨segmentInrHomotopy f g x, segmentInrHomotopy_mem_upperHeights x⟩
    continuous_toFun := by fun_prop
    map_zero_left c := Subtype.ext (by simp)
    map_one_left c := Subtype.ext (by simp) }⟩

end Height

end GraphOfSpaces

end TauCeti
