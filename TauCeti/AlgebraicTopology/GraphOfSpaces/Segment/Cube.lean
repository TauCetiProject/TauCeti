/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Basic
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.Topology.Homotopy.HomotopyPullback.OpenCover
import TauCeti.Topology.Homotopy.HomotopyPullback.Pasting

/-!
# The cube theorem for double mapping cylinders

A commutative diagram

```
A <--f-- C --g--> B
|        |        |
φA       φC       φB
v        v        v
A' <-f'- C' -g'-> B'
```

induces a map `TauCeti.GraphOfSpaces.segmentMap` from the double mapping cylinder `D` of the upper
row to the double mapping cylinder `D'` of the lower row. We prove **Mather's second cube theorem**
in this form: if both squares of the diagram are homotopy-cartesian, then so are the squares

```
A ----> D <---- B
|       |       |
φA      |       φB
v       v       v
A' ---> D' <--- B'
```

(`TauCeti.GraphOfSpaces.isHomotopyCartesian_segmentMap_segmentInl` and
`TauCeti.GraphOfSpaces.isHomotopyCartesian_segmentMap_segmentInr`).

The proof uses the height function `D → [0, 1]` (`TauCeti.GraphOfSpaces.segmentHeight`), which
`segmentMap` preserves. Reparametrising the height deforms the part of `D` below `2/3` to `A`, the
part above `1/3` to `B`, and the part between these heights to the slice `C` at height `1/2`. The
same holds in `D'`. So the hypotheses say that the restrictions of `D → D'` to the two open sets
`{height < 2/3}` and `{1/3 < height}` of `D'` and to their intersection form homotopy-cartesian
squares, and the criterion for open covers applies.

## References

* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263, Theorem 25.
* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics 341, Springer, 1973, §1.
-/

public section

open Set Topology unitInterval

namespace TauCeti

namespace GraphOfSpaces

universe u v u' v'

section Height

variable {A B : Type u} {C : Type v} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {f : C(C, A)} {g : C(C, B)}

/-! ### The height function -/

variable (f g) in
/-- The height function on the double mapping cylinder. It is `0` on the first vertex space, `1` on
the second one, and the second projection on the forward cylinder. -/
def segmentHeight : C((segment f g).TotalSpace, I) :=
  segmentLift f g (.const A 0) (.const B 1) .snd (fun _ ↦ rfl) fun _ ↦ rfl

@[simp] theorem segmentHeight_vertexIncl_false (a : A) :
    segmentHeight f g ((segment f g).vertexIncl false a) = 0 :=
  segmentLift_vertex_false ..

@[simp] theorem segmentHeight_vertexIncl_true (b : B) :
    segmentHeight f g ((segment f g).vertexIncl true b) = 1 :=
  segmentLift_vertex_true ..

@[simp] theorem segmentHeight_cylinder_false (x : C × I) :
    segmentHeight f g ((segment f g).cylinder false x) = x.2 :=
  segmentLift_cylinder_false ..

/-- The first vertex space is the set of points of height `0`. -/
theorem range_segmentInl : range (segmentInl f g) = segmentHeight f g ⁻¹' {0} := by
  ext x
  refine ⟨by rintro ⟨a, rfl⟩; simp, fun hx ↦ ?_⟩
  induction x using segment_ind with
  | inl a => exact ⟨a, segmentInl_apply f g a⟩
  | inr b => simp at hx
  | cylinder x =>
    obtain ⟨c, t⟩ := x
    obtain rfl : t = 0 := by simpa using hx
    exact ⟨f c, (segmentInl_apply ..).trans (segment_cylinder_false_zero f g c).symm⟩

/-- The second vertex space is the set of points of height `1`. -/
theorem range_segmentInr : range (segmentInr f g) = segmentHeight f g ⁻¹' {1} := by
  ext x
  refine ⟨by rintro ⟨b, rfl⟩; simp, fun hx ↦ ?_⟩
  induction x using segment_ind with
  | inl a => simp at hx
  | inr b => exact ⟨b, segmentInr_apply f g b⟩
  | cylinder x =>
    obtain ⟨c, t⟩ := x
    obtain rfl : t = 1 := by simpa using hx
    exact ⟨g c, (segmentInr_apply ..).trans (segment_cylinder_false_one f g c).symm⟩

/-- For `0 < t < 1`, the points of height `t` are those of the slice of the cylinder at `t`. -/
theorem range_segment_cylinder_false {t : I} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (range fun c ↦ (segment f g).cylinder false (c, t)) = segmentHeight f g ⁻¹' {t} := by
  ext x
  refine ⟨by rintro ⟨c, rfl⟩; simp, fun hx ↦ ?_⟩
  induction x using segment_ind with
  | inl a => exact absurd (by simpa using hx) h₀.symm
  | inr b => exact absurd (by simpa using hx) h₁.symm
  | cylinder x =>
    obtain rfl : x.2 = t := by simpa using hx
    exact ⟨x.1, rfl⟩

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

private theorem convexComb_mem {J : Set I} (hJ : J.OrdConnected) {s t : I} (hs : s ∈ J)
    (ht : t ∈ J) (r : I) : Icc.convexComb s t r ∈ J :=
  hJ.uIcc_subset hs ht (Path.range_subpathAux s t ▸ mem_range_self r)

include h₀ h₁ in
/-- Let `J` be an interval of heights and `t ∈ J`. If some map `k : [0, 1] → [0, 1]` which fixes the
ends sends `J` to `t`, then the part of the double mapping cylinder with heights in `J` deforms to
the slice at height `t`. -/
private theorem isWeakHomotopyEquivalence_codRestrict_of_height {M : Type*} [TopologicalSpace M]
    {ι : C(M, (segment f g).TotalSpace)} (hι : IsEmbedding ι) {J : Set I} (hJ : J.OrdConnected)
    {t : I} (ht : t ∈ J) (hrange : range ι = segmentHeight f g ⁻¹' {t}) (hk : ∀ s ∈ J, k s = t)
    {U : Set (segment f g).TotalSpace} (hU : U = segmentHeight f g ⁻¹' J) (hιU : ∀ m, ι m ∈ U) :
    (ι.codRestrict U hιU).IsWeakHomotopyEquivalence := by
  subst hU
  have hΦ (s : I) (x : segmentHeight f g ⁻¹' J) :
      segmentReparam f g k h₀ h₁ s x ∈ segmentHeight f g ⁻¹' J := by
    rw [mem_preimage, segmentHeight_segmentReparam, hk _ x.property]
    exact convexComb_mem hJ x.property ht s
  have hΦ₁ (x : segmentHeight f g ⁻¹' J) : segmentReparam f g k h₀ h₁ 1 x ∈ range ι := by
    rw [hrange, mem_preimage, segmentHeight_segmentReparam, Icc.convexComb_one]
    exact hk _ x.property
  let r : C(segmentHeight f g ⁻¹' J, M) :=
    ⟨fun x ↦ hι.toHomeomorph.symm ⟨segmentReparam f g k h₀ h₁ 1 x, hΦ₁ x⟩, by fun_prop⟩
  have hr (x) : ι (r x) = segmentReparam f g k h₀ h₁ 1 x :=
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨_, hΦ₁ x⟩)
  have hheight (m) : segmentHeight f g (ι m) = t := hrange.subset (mem_range_self m)
  have hrι : r.comp (ι.codRestrict _ hιU) = .id M := ContinuousMap.ext fun m ↦
    hι.injective <| by simp [hr, segmentReparam_eq_self, hheight, hk t ht]
  refine ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence
    ⟨ι.codRestrict _ hιU, r, hrι ▸ .refl _, .symm ⟨⟨⟨fun x ↦
      ⟨segmentReparam f g k h₀ h₁ x.1 x.2, hΦ x.1 x.2⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · exact ((continuous_segmentReparam k h₀ h₁).comp
      (f := fun x : I × (segmentHeight f g ⁻¹' J) ↦ (x.2.val, x.1)) (by fun_prop)).subtype_mk _
  · exact fun x ↦ Subtype.ext (segmentReparam_zero k h₀ h₁ _)
  · exact fun x ↦ Subtype.ext (by simp [hr])

/-! ### The lower, middle and upper part of the double mapping cylinder -/

/-- The points of `[0, 1]` below `2/3`. -/
private noncomputable def lower : Set I := Subtype.val ⁻¹' Iio (2 / 3)

/-- The points of `[0, 1]` above `1/3`. -/
private noncomputable def upper : Set I := Subtype.val ⁻¹' Ioi (1 / 3)

/-- The point `1/2` of `[0, 1]`. -/
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem half_mem : half ∈ lower ∩ upper := by
  constructor <;> simp only [lower, upper, half, mem_preimage, mem_Iio, mem_Ioi] <;> norm_num

private theorem zero_mem_lower : (0 : I) ∈ lower := by simp [lower]

private theorem one_mem_upper : (1 : I) ∈ upper := by simp [upper]; norm_num

private theorem ordConnected_lower : lower.OrdConnected :=
  ordConnected_Iio.preimage_mono (Subtype.val_monotone _)

private theorem ordConnected_upper : upper.OrdConnected :=
  ordConnected_Ioi.preimage_mono (Subtype.val_monotone _)

private theorem isWeakHomotopyEquivalence_segmentInl_codRestrict
    {U : Set (segment f g).TotalSpace} (hU : U = segmentHeight f g ⁻¹' lower)
    (h : ∀ a, segmentInl f g a ∈ U) :
    ((segmentInl f g).codRestrict U h).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_codRestrict_of_height
    ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * t - 2), by fun_prop⟩
    (projIcc_of_le_left zero_le_one (by norm_num))
    (projIcc_of_right_le zero_le_one (by norm_num))
    (isClosedEmbedding_segmentInl f g).isEmbedding ordConnected_lower zero_mem_lower
    range_segmentInl (fun t ht ↦ projIcc_of_le_left zero_le_one (by linarith [mem_Iio.1 ht])) hU h

private theorem isWeakHomotopyEquivalence_segmentInr_codRestrict
    {U : Set (segment f g).TotalSpace} (hU : U = segmentHeight f g ⁻¹' upper)
    (h : ∀ b, segmentInr f g b ∈ U) :
    ((segmentInr f g).codRestrict U h).IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_codRestrict_of_height
    ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * t), by fun_prop⟩
    (projIcc_of_le_left zero_le_one (by norm_num))
    (projIcc_of_right_le zero_le_one (by norm_num))
    (isClosedEmbedding_segmentInr f g).isEmbedding ordConnected_upper one_mem_upper
    range_segmentInr (fun t ht ↦ projIcc_of_right_le zero_le_one (by linarith [mem_Ioi.1 ht])) hU h

variable (f g) in
/-- The slice of the double mapping cylinder at height `1/2`. -/
private noncomputable def segmentMid : C(C, (segment f g).TotalSpace) :=
  ((segment f g).cylinder false).comp ((ContinuousMap.id C).prodMk (.const C half))

private theorem segmentMid_apply (c : C) :
    segmentMid f g c = (segment f g).cylinder false (c, half) := rfl

private theorem isWeakHomotopyEquivalence_segmentMid_codRestrict
    {U : Set (segment f g).TotalSpace} (hU : U = segmentHeight f g ⁻¹' (lower ∩ upper))
    (h : ∀ c, segmentMid f g c ∈ U) :
    ((segmentMid f g).codRestrict U h).IsWeakHomotopyEquivalence := by
  have h₀ : 0 < half := Subtype.coe_lt_coe.1 (by simp [half])
  have h₁ : half < 1 := Subtype.coe_lt_coe.1 (by simp only [half]; norm_num)
  refine isWeakHomotopyEquivalence_codRestrict_of_height
    ⟨fun t ↦ projIcc 0 1 zero_le_one (max (min (3 * t / 2) (1 / 2)) ((3 * t - 1) / 2)),
      by fun_prop⟩ (projIcc_of_le_left zero_le_one (by norm_num))
    (projIcc_of_right_le zero_le_one (by norm_num))
    (isEmbedding_segment_cylinder_false f g h₀ h₁) (ordConnected_lower.inter ordConnected_upper)
    half_mem (range_segment_cylinder_false h₀.ne' h₁.ne) (fun t ht ↦ ?_) hU h
  have e₁ : min (3 * (t : ℝ) / 2) (1 / 2) = 1 / 2 :=
    min_eq_right (by linarith [mem_Ioi.1 ht.2])
  have e₂ : max (1 / 2 : ℝ) ((3 * t - 1) / 2) = 1 / 2 :=
    max_eq_left (by linarith [mem_Iio.1 ht.1])
  simp only [ContinuousMap.coe_mk, e₁, e₂]
  exact projIcc_of_mem zero_le_one half.property

variable (f g) in
/-- The path from the first vertex space to the slice at height `1/2`. -/
private noncomputable def segmentInlHomotopy :
    ((segmentInl f g).comp f).Homotopy (segmentMid f g) where
  toFun x := (segment f g).cylinder false (x.2, Icc.convexComb 0 half x.1)
  continuous_toFun := by
    have := Icc.continuous_convexComb 0 half
    fun_prop
  map_zero_left c := by simp [segment_cylinder_false_zero f g c]
  map_one_left c := by simp [segmentMid_apply]

private theorem segmentHeight_segmentInlHomotopy (x : I × C) :
    segmentHeight f g (segmentInlHomotopy f g x) = Icc.convexComb 0 half x.1 :=
  segmentHeight_cylinder_false _

variable (f g) in
/-- The path from the second vertex space to the slice at height `1/2`. -/
private noncomputable def segmentInrHomotopy :
    ((segmentInr f g).comp g).Homotopy (segmentMid f g) where
  toFun x := (segment f g).cylinder false (x.2, Icc.convexComb 1 half x.1)
  continuous_toFun := by
    have := Icc.continuous_convexComb 1 half
    fun_prop
  map_zero_left c := by simp [segment_cylinder_false_one f g c]
  map_one_left c := by simp [segmentMid_apply]

private theorem segmentHeight_segmentInrHomotopy (x : I × C) :
    segmentHeight f g (segmentInrHomotopy f g x) = Icc.convexComb 1 half x.1 :=
  segmentHeight_cylinder_false _

end Height

/-! ### Maps of double mapping cylinders -/

section Map

variable {A B : Type u} {C : Type v} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] {A' B' : Type u'} {C' : Type v'} [TopologicalSpace A']
  [TopologicalSpace B'] [TopologicalSpace C']
  {f : C(C, A)} {g : C(C, B)} {f' : C(C', A')} {g' : C(C', B')}
  {φA : C(A, A')} {φB : C(B, B')} {φC : C(C, C')}

/-- The map of double mapping cylinders induced by a map of spans. -/
def segmentMap (hf : φA.comp f = f'.comp φC) (hg : φB.comp g = g'.comp φC) :
    C((segment f g).TotalSpace, (segment f' g').TotalSpace) :=
  segmentLift f g ((segmentInl f' g').comp φA) ((segmentInr f' g').comp φB)
    (((segment f' g').cylinder false).comp (φC.prodMap (.id I)))
    (fun x ↦ (segment_cylinder_false_zero f' g' _).trans <|
      (segmentInl_apply ..).symm.trans (congrArg _ (DFunLike.congr_fun hf x).symm))
    (fun x ↦ (segment_cylinder_false_one f' g' _).trans <|
      (segmentInr_apply ..).symm.trans (congrArg _ (DFunLike.congr_fun hg x).symm))

variable (hf : φA.comp f = f'.comp φC) (hg : φB.comp g = g'.comp φC)

@[simp] theorem segmentMap_vertexIncl_false (a : A) :
    segmentMap hf hg ((segment f g).vertexIncl false a) = (segment f' g').vertexIncl false (φA a) :=
  (segmentLift_vertex_false ..).trans (segmentInl_apply ..)

@[simp] theorem segmentMap_vertexIncl_true (b : B) :
    segmentMap hf hg ((segment f g).vertexIncl true b) = (segment f' g').vertexIncl true (φB b) :=
  (segmentLift_vertex_true ..).trans (segmentInr_apply ..)

@[simp] theorem segmentMap_cylinder_false (x : C × I) :
    segmentMap hf hg ((segment f g).cylinder false x) =
      (segment f' g').cylinder false (φC x.1, x.2) :=
  segmentLift_cylinder_false ..

/-- Maps of double mapping cylinders preserve the height. -/
@[simp] theorem segmentHeight_segmentMap (x : (segment f g).TotalSpace) :
    segmentHeight f' g' (segmentMap hf hg x) = segmentHeight f g x := by
  induction x using segment_ind <;> simp

theorem segmentMap_comp_segmentInl :
    (segmentMap hf hg).comp (segmentInl f g) = (segmentInl f' g').comp φA := by
  ext; simp

theorem segmentMap_comp_segmentInr :
    (segmentMap hf hg).comp (segmentInr f g) = (segmentInr f' g').comp φB := by
  ext; simp

variable {hf hg}

private theorem isHomotopyCartesian_segmentMap (hA : IsHomotopyCartesian hf)
    (hB : IsHomotopyCartesian hg) :
    IsHomotopyCartesian (segmentMap_comp_segmentInl hf hg) ∧
      IsHomotopyCartesian (segmentMap_comp_segmentInr hf hg) := by
  have hpre (J : Set I) : segmentMap hf hg ⁻¹' (segmentHeight f' g' ⁻¹' J) =
      segmentHeight f g ⁻¹' J := by ext; simp
  have hU : IsOpen (segmentHeight f' g' ⁻¹' lower) :=
    (isOpen_Iio.preimage continuous_subtypeVal).preimage (by fun_prop)
  have hV : IsOpen (segmentHeight f' g' ⁻¹' upper) :=
    (isOpen_Ioi.preimage continuous_subtypeVal).preimage (by fun_prop)
  have hUV : segmentHeight f' g' ⁻¹' lower ∪ segmentHeight f' g' ⁻¹' upper = univ :=
    eq_univ_of_forall fun x ↦ (lt_or_ge (segmentHeight f' g' x : ℝ) (2 / 3)).imp id fun h ↦
      (by norm_num : (1 / 3 : ℝ) < 2 / 3).trans_le h
  have hmid : (segmentMap hf hg).comp (segmentMid f g) = (segmentMid f' g').comp φC := by
    ext; simp [segmentMid_apply]
  have wA := isWeakHomotopyEquivalence_segmentInl_codRestrict (f := f) (g := g) (hpre _)
    (by simp [zero_mem_lower])
  have wA' := isWeakHomotopyEquivalence_segmentInl_codRestrict (f := f') (g := g') rfl
    (by simp [zero_mem_lower])
  have wB := isWeakHomotopyEquivalence_segmentInr_codRestrict (f := f) (g := g) (hpre _)
    (by simp [one_mem_upper])
  have wB' := isWeakHomotopyEquivalence_segmentInr_codRestrict (f := f') (g := g') rfl
    (by simp [one_mem_upper])
  have wC := isWeakHomotopyEquivalence_segmentMid_codRestrict (f := f) (g := g)
    (U := segmentMap hf hg ⁻¹' (segmentHeight f' g' ⁻¹' lower ∩ segmentHeight f' g' ⁻¹' upper))
    (hpre (lower ∩ upper))
    (by simp [segmentMid_apply, half_mem.1, half_mem.2])
  have wC' := isWeakHomotopyEquivalence_segmentMid_codRestrict (f := f') (g := g')
    (U := segmentHeight f' g' ⁻¹' lower ∩ segmentHeight f' g' ⁻¹' upper) rfl
    (by simp [segmentMid_apply, half_mem.1, half_mem.2])
  have h₁ := (isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_homotopy hf
    (segmentMap_comp_segmentInl hf hg) hmid inter_subset_left wA wA' wC wC'
    (segmentInlHomotopy f g) (segmentInlHomotopy f' g')
    (fun x ↦ segmentMap_cylinder_false hf hg _) fun x ↦ by
      rw [mem_preimage, segmentHeight_segmentInlHomotopy]
      exact convexComb_mem ordConnected_lower zero_mem_lower half_mem.1 x.1).2 hA
  have h₂ := (isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_homotopy hg
    (segmentMap_comp_segmentInr hf hg) hmid inter_subset_right wB wB' wC wC'
    (segmentInrHomotopy f g) (segmentInrHomotopy f' g')
    (fun x ↦ segmentMap_cylinder_false hf hg _) fun x ↦ by
      rw [mem_preimage, segmentHeight_segmentInrHomotopy]
      exact convexComb_mem ordConnected_upper one_mem_upper half_mem.2 x.1).2 hB
  exact ⟨(isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_eq_univ _ _ hUV wA wA').1
      (isHomotopyCartesian_restrictPreimage_comp_inclusion_union_left hU hV h₁ h₂),
    (isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_eq_univ _ _ hUV wB wB').1
      (isHomotopyCartesian_restrictPreimage_comp_inclusion_union_right hU hV h₁ h₂)⟩

/-- **Mather's second cube theorem for double mapping cylinders, first vertex space.** If both
squares of a map of spans are homotopy-cartesian, then so is the square formed by the inclusions of
the first vertex spaces into the double mapping cylinders. -/
theorem isHomotopyCartesian_segmentMap_segmentInl (hA : IsHomotopyCartesian hf)
    (hB : IsHomotopyCartesian hg) : IsHomotopyCartesian (segmentMap_comp_segmentInl hf hg) :=
  (isHomotopyCartesian_segmentMap hA hB).1

/-- **Mather's second cube theorem for double mapping cylinders, second vertex space.** If both
squares of a map of spans are homotopy-cartesian, then so is the square formed by the inclusions of
the second vertex spaces into the double mapping cylinders. -/
theorem isHomotopyCartesian_segmentMap_segmentInr (hA : IsHomotopyCartesian hf)
    (hB : IsHomotopyCartesian hg) : IsHomotopyCartesian (segmentMap_comp_segmentInr hf hg) :=
  (isHomotopyCartesian_segmentMap hA hB).2

end Map

end GraphOfSpaces

end TauCeti
