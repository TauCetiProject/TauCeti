/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Constancy.CoordPlane
public import TauCeti.Analysis.Distribution.Mass.Normal
import Mathlib.Topology.Instances.ZMultiples

/-!
# Constancy in the skeleta of a cubical grid

For a side length `ε > 0`, the **`j`-skeleton** of the cubical grid of side `ε` in `ℝⁿ` is the set
of points at least `n - j` of whose coordinates are multiples of `ε` (`TauCeti.gridSkeleton`). It
contains every closed grid cube of dimension `j`
(`TauCeti.dsupport_gridCubeCurrent_subset_gridSkeleton`).

This file proves the last step of the deformation theorem of Federer and Fleming: a normal current
pushed into the skeleton of a grid is a polyhedral chain of the grid. Precisely, let `T` be a
compactly supported `(k + 1)`-current on `ℝⁿ` such that `T` and `∂T` have locally finite mass,
with `T` supported in the `(k + 1)`-skeleton and `∂T` in the `k`-skeleton. Then `T` is a real
combination of grid cubes of dimension `k + 1`
(`TauCeti.mem_span_gridCubeCurrent_of_dsupport_subset_gridSkeleton`). If `T` is moreover
integer-rectifiable, the coefficients are integers and `T` is an integral cubical grid chain
(`Distribution.IsIntegerRectifiable.mem_cubicalGridChains_of_dsupport_subset_gridSkeleton` in
`TauCeti.Analysis.Distribution.Rectifiable.CubicalGrid`).

The proof has two ingredients.

* **Vanishing below the degree.** A `(k + 1)`-current `T` such that `T` and `∂T` have locally
  finite mass, supported in the `j`-skeleton with `j ≤ k`, is zero
  (`Distribution.IsLocallyNormal.eq_zero_of_inter_dsupport_subset_gridSkeleton`). Near a point `y`
  of the `j`-skeleton whose multiples of `ε` among its coordinates are exactly the coordinates in
  `S`, with `#S ≥ n - j`, the `j`-skeleton lies in the affine plane `{y' | ∀ m ∈ S, y' m = y m}`,
  of dimension `n - #S < k + 1`, so `T` vanishes there
  (`Distribution.HasLocallyFiniteMass.eq_zero_of_inter_dsupport_subset_coordPlane`). This pushes
  the support of `T` down one skeleton at a time until it is empty.
* **Constancy on the faces.** The open set `TauCeti.gridFaceOpens ε I z` around the relative
  interior of the grid cube with corner `εz` spanned by `e_{I 0}, …, e_{I k}` meets the
  `(k + 1)`-skeleton only in that relative interior and misses the `k`-skeleton. There `T` has
  zero boundary and is supported in a coordinate plane, so by the constancy theorem in a plane
  (`TauCeti.existsUnique_eq_smul_coordPlaneCurrent_of_comp_extDerivCLM_eq_zero`) it is a multiple
  `c • [[P]]` of the current of the plane, which agrees there with the grid cube. Subtracting the
  finitely many cubes `c • Q` meeting the support of `T` leaves a current supported in the
  `k`-skeleton, which vanishes by the first step
  (`TauCeti.exists_finset_eq_sum_smul_gridCubeCurrent`).

## Main declarations

* `TauCeti.gridSkeleton ε j`: the `j`-skeleton of the cubical grid of side `ε`, with
  `TauCeti.gridSkeleton_mono` and `TauCeti.dsupport_gridCubeCurrent_subset_gridSkeleton`.
* `Distribution.IsLocallyNormal.eq_zero_of_inter_dsupport_subset_gridSkeleton`: a locally normal
  `(k + 1)`-current supported in the `j`-skeleton, `j ≤ k`, is zero.
* `TauCeti.gridFaceOpens ε I z`: the open neighbourhood of the relative interior of a grid cube,
  with `TauCeti.gridFaceOpens_inter_gridSkeleton_subset` and
  `TauCeti.disjoint_gridFaceOpens_gridSkeleton`.
* `TauCeti.gridCubeCurrent_comp_monoCLM_gridFaceOpens`,
  `TauCeti.gridCubeCurrent_comp_monoCLM_gridFaceOpens_of_ne`: on the neighbourhood of its face a
  grid cube is the current of its plane, and every other grid cube of the same dimension is zero
  there.
* `TauCeti.exists_finset_eq_sum_smul_gridCubeCurrent`: a compactly supported locally normal current
  in the `(k + 1)`-skeleton is the combination of grid cubes with its local coefficients on the
  faces.
* `TauCeti.mem_span_gridCubeCurrent_of_dsupport_subset_gridSkeleton`: **constancy in the grid
  skeleton**.

## References

* H. Federer, *Geometric Measure Theory*, 4.1.31 (constancy) and 4.2.6–4.2.9 (the cubical
  subdivision of `ℝⁿ` and the deformation theorem).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §4 (the deformation theorem).
-/

public section

open MeasureTheory Set TopologicalSpace TestFunction Distribution WithLp
open scoped Distributions

namespace TauCeti

variable {k n : ℕ} {ε : ℝ}

section Lattice

/-- Two multiples of `ε > 0` at distance less than `ε` are equal. -/
private theorem eq_of_mem_zmultiples_of_abs_sub_lt (hε : 0 < ε) {a b : ℝ}
    (ha : a ∈ AddSubgroup.zmultiples ε) (hb : b ∈ AddSubgroup.zmultiples ε) (h : |a - b| < ε) :
    a = b := by
  obtain ⟨p, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ha
  obtain ⟨q, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hb
  rw [zsmul_eq_mul, zsmul_eq_mul, ← sub_mul, abs_mul, abs_of_pos hε] at h
  have hpq : |((p - q : ℤ) : ℝ)| < 1 := by
    push_cast
    exact (mul_lt_iff_lt_one_left hε).1 h
  have hpq' : |p - q| < 1 := by exact_mod_cast hpq
  rw [abs_lt] at hpq'
  rw [show p = q by omega]

/-- A point strictly between the consecutive multiples `εz` and `εz + ε` is not a multiple of
`ε`. -/
private theorem notMem_zmultiples_of_mem_Ioo (hε : 0 < ε) {y : ℝ} {z : ℤ}
    (hy : y ∈ Ioo (ε * z) (ε * z + ε)) : y ∉ AddSubgroup.zmultiples ε := by
  intro h
  obtain ⟨p, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  rw [zsmul_eq_mul] at hy
  have h₁ : (z : ℝ) < p := by nlinarith [hy.1]
  have h₂ : (p : ℝ) < z + 1 := by nlinarith [hy.2]
  have h₁' : z < p := by exact_mod_cast h₁
  have h₂' : p < z + 1 := by exact_mod_cast h₂
  omega

private theorem mul_intCast_mem_zmultiples (ε : ℝ) (z : ℤ) :
    ε * z ∈ AddSubgroup.zmultiples ε :=
  AddSubgroup.mem_zmultiples_iff.2 ⟨z, by rw [zsmul_eq_mul, mul_comm]⟩

/-- Around every point `y` there is an open set on which each coordinate that is a multiple of `ε`
equals the corresponding coordinate of `y`. -/
private theorem exists_isOpen_forall_eq_of_mem_zmultiples (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ y ∈ V ∧
      ∀ y' ∈ V, ∀ i, y' i ∈ AddSubgroup.zmultiples ε → y' i = y i := by
  classical
  have hL : IsClosed (AddSubgroup.zmultiples ε : Set ℝ) :=
    AddSubgroup.isClosed_of_discreteTopology
  let W : Fin n → Set ℝ := fun i ↦
    if y i ∈ AddSubgroup.zmultiples ε then Ioo (y i - ε) (y i + ε)
    else (AddSubgroup.zmultiples ε : Set ℝ)ᶜ
  refine ⟨{y' | ∀ i, y' i ∈ W i}, ?_, fun i ↦ ?_, fun y' hy' i hi ↦ ?_⟩
  · simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ IsOpen.preimage (by fun_prop) ?_
    simp only [W]
    split_ifs
    exacts [isOpen_Ioo, hL.isOpen_compl]
  · simp only [W]
    split_ifs with h
    · exact ⟨by linarith, by linarith⟩
    · exact h
  · have h := hy' i
    simp only [W] at h
    split_ifs at h with hy
    · exact eq_of_mem_zmultiples_of_abs_sub_lt hε hi hy
        (abs_sub_lt_iff.2 ⟨by linarith [h.2], by linarith [h.1]⟩)
    · exact absurd hi h

end Lattice

section CoordPlaneMap

private theorem coordPlaneMap_apply_apply (I : Fin k ↪ Fin n) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    coordPlaneMap I x s (I j) = x (I j) + s j := by
  simp [coordPlaneMap_apply, I.injective.extend_apply]

private theorem coordPlaneMap_apply_of_notMem_range {I : Fin k ↪ Fin n} {m : Fin n}
    (hm : m ∉ range I) (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin k)) :
    coordPlaneMap I x s m = x m := by
  simp [coordPlaneMap_apply, Function.extend_apply' _ _ _ hm]

private theorem mem_compl_map_univ_iff {I : Fin k ↪ Fin n} {m : Fin n} :
    m ∈ (Finset.univ.map I)ᶜ ↔ m ∉ range I := by
  simp

private theorem card_compl_map_univ (I : Fin k ↪ Fin n) :
    (Finset.univ.map I)ᶜ.card = n - k := by
  rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

end CoordPlaneMap

section Skeleton

/-- The **`j`-skeleton of the cubical grid of side `ε`** in `ℝⁿ`: the points at least `n - j` of
whose coordinates are multiples of `ε`. It contains every closed grid cube of dimension `j`
(`TauCeti.dsupport_gridCubeCurrent_subset_gridSkeleton`). -/
def gridSkeleton (ε : ℝ) (j : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ S : Finset (Fin n), n ≤ j + S.card ∧ ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε}

@[simp]
theorem mem_gridSkeleton {j : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ gridSkeleton ε j ↔
      ∃ S : Finset (Fin n), n ≤ j + S.card ∧ ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε :=
  Iff.rfl

/-- The skeleta of a grid increase with the dimension. -/
theorem gridSkeleton_mono (ε : ℝ) :
    Monotone (gridSkeleton ε : ℕ → Set (EuclideanSpace ℝ (Fin n))) := by
  rintro j j' h y ⟨S, hS, hy⟩
  exact ⟨S, by omega, hy⟩

/-- The support of a grid cube of dimension `k` lies in the `k`-skeleton. -/
theorem dsupport_gridCubeCurrent_subset_gridSkeleton (ε : ℝ) (I : Fin k ↪ Fin n) (z : Fin n → ℤ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    dsupport (gridCubeCurrent ε I z Ω : 𝓓(Ω, EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) → ℝ) ⊆
      gridSkeleton ε k := by
  refine (dsupport_gridCubeCurrent_subset ε I z Ω).trans ?_
  rintro _ ⟨s, -, rfl⟩
  have hk : k ≤ n := by simpa using Fintype.card_le_of_embedding I
  refine ⟨(Finset.univ.map I)ᶜ, by rw [card_compl_map_univ]; omega, fun m hm ↦ ?_⟩
  rw [coordPlaneMap_apply_of_notMem_range (mem_compl_map_univ_iff.1 hm), PiLp.toLp_apply]
  exact mul_intCast_mem_zmultiples ε (z m)

end Skeleton

section Restriction

variable {m : ℕ} {Ω U : Opens (EuclideanSpace ℝ (Fin n))}
  {S : 𝓓(Ω, EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ}

/-- The restriction of a current to an open set disjoint from its support vanishes. -/
private theorem comp_monoCLM_eq_zero_of_disjoint (hU : U ≤ Ω)
    (h : Disjoint (U : Set (EuclideanSpace ℝ (Fin n))) (dsupport S)) :
    S ∘L (monoCLM ℝ : 𝓓(U, EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] _) = 0 := by
  ext ω
  rw [ContinuousLinearMap.comp_apply, zero_apply]
  refine map_eq_zero_of_disjoint_dsupport _ (h.mono_left ?_)
  rw [coe_monoCLM_of_le le_rfl hU]
  exact ω.tsupport_subset

/-- A current whose restriction to an open neighbourhood `U` of `y` vanishes is not supported at
`y`. -/
private theorem notMem_dsupport_of_comp_monoCLM_eq_zero (hU : U ≤ Ω)
    (hS : S ∘L (monoCLM ℝ : 𝓓(U, EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] _) = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) : y ∉ dsupport (S : _ → ℝ) := by
  refine (notMem_dsupport_iff y).2 ⟨U, fun φ hφ ↦ ?_, U.isOpen, hy⟩
  obtain ⟨ψ, rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset ℝ hU hφ
  exact DFunLike.congr_fun hS ψ

end Restriction

section Vanishing

variable {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {T : 𝓓(Ω, EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}

/-- Near a point `y` of the support of a locally normal `(k + 1)`-current in the `j`-skeleton,
`j ≤ k`, more than `n - j` coordinates of `y` are multiples of `ε`. -/
private theorem exists_lt_card_of_mem_inter_dsupport (hT : IsLocallyNormal T) (hε : 0 < ε)
    {j : ℕ} (hj : j ≤ k)
    (hTj : (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ dsupport T ⊆ gridSkeleton ε j)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ dsupport T) :
    ∃ S : Finset (Fin n), n < j + S.card ∧ ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε := by
  classical
  set S := Finset.univ.filter fun i ↦ y i ∈ AddSubgroup.zmultiples ε
  have hSy : ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε := fun i hi ↦ (Finset.mem_filter.1 hi).2
  refine ⟨S, not_le.1 fun hle ↦ ?_, hSy⟩
  -- The point `y` lies in the `j`-skeleton, so `#S ≥ n - j`.
  obtain ⟨S₀, hS₀, hS₀y⟩ := hTj hy
  have hS₀S : S₀ ⊆ S := fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, hS₀y i hi⟩
  have hcard := Finset.card_le_card hS₀S
  -- Near `y`, the `j`-skeleton lies in the plane `{y' | ∀ m ∈ S, y' m = y m}`.
  obtain ⟨V, hV, hyV, hVy⟩ := exists_isOpen_forall_eq_of_mem_zmultiples hε y
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨V, hV⟩ ⊓ Ω
  have hUΩ : U ≤ Ω := inf_le_right
  have hTU := hT.comp_monoCLM (Ω' := U)
  rw [isLocallyNormal_succ_iff] at hTU
  have hsupp : (U : Set (EuclideanSpace ℝ (Fin n))) ∩
      dsupport (T ∘L (monoCLM ℝ : 𝓓(U, EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _)) ⊆
        {y' | ∀ m ∈ S, y' m = y m} := by
    rintro y' ⟨⟨hy'V, hy'Ω⟩, hy'T⟩
    obtain ⟨S', hS', hS'y⟩ := hTj ⟨hy'Ω, dsupport_comp_monoCLM_subset _ hy'T⟩
    have hS'S : S' ⊆ S := fun i hi ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ i, hVy y' hy'V i (hS'y i hi) ▸ hS'y i hi⟩
    have hS'eq : S' = S := Finset.eq_of_subset_of_card_le hS'S (by omega)
    intro m hm
    exact hVy y' hy'V m (hS'y m (hS'eq ▸ hm))
  have hzero := HasLocallyFiniteMass.eq_zero_of_inter_dsupport_subset_coordPlane hTU.1 hTU.2
    hsupp (by omega)
  exact notMem_dsupport_of_comp_monoCLM_eq_zero hUΩ hzero ⟨hyV, hy.1⟩ hy.2

/-- **Locally normal currents in a low skeleton vanish.** A `(k + 1)`-current `T` on `Ω ⊆ ℝⁿ` such
that `T` and `∂T` have locally finite mass, supported in `Ω` in the `j`-skeleton of the cubical
grid of side `ε > 0` for some `j ≤ k`, is zero. -/
theorem _root_.Distribution.IsLocallyNormal.eq_zero_of_inter_dsupport_subset_gridSkeleton
    (hT : IsLocallyNormal T) (hε : 0 < ε) {j : ℕ} (hj : j ≤ k)
    (hTj : (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ dsupport T ⊆ gridSkeleton ε j) : T = 0 := by
  induction j with
  | zero =>
    -- No point has more than `n` coordinates, so the support of `T` in `Ω` is empty.
    have hdisj : Disjoint (Ω : Set (EuclideanSpace ℝ (Fin n))) (dsupport T) := by
      refine disjoint_left.2 fun y hyΩ hyT ↦ ?_
      obtain ⟨S, hS, -⟩ := exists_lt_card_of_mem_inter_dsupport hT hε hj hTj ⟨hyΩ, hyT⟩
      have := S.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    ext φ
    exact map_eq_zero_of_disjoint_dsupport T (hdisj.mono_left φ.tsupport_subset)
  | succ j ih =>
    refine ih (by omega) fun y hy ↦ ?_
    obtain ⟨S, hS, hSy⟩ := exists_lt_card_of_mem_inter_dsupport hT hε hj hTj hy
    exact ⟨S, by omega, hSy⟩

end Vanishing

section Face

/-- The **open neighbourhood of a grid face**: for the grid cube with corner `εz` spanned by
`e_{I 0}, …, e_{I (k-1)}`, the points `y` with `εz_{I j} < y_{I j} < εz_{I j} + ε` for every `j`
and `|y_m - εz_m| < ε / 2` for every other coordinate `m`. For `ε > 0` it contains the relative
interior of the cube, meets the `k`-skeleton only in the plane of the cube
(`TauCeti.gridFaceOpens_inter_gridSkeleton_subset`) and misses the lower skeleta
(`TauCeti.disjoint_gridFaceOpens_gridSkeleton`). -/
def gridFaceOpens (ε : ℝ) (I : Fin k ↪ Fin n) (z : Fin n → ℤ) :
    Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := {y | (∀ j, y (I j) ∈ Ioo (ε * z (I j)) (ε * z (I j) + ε)) ∧
    ∀ m ∉ range I, |y m - ε * z m| < ε / 2}
  is_open' := by
    simp only [ofPred_and, ofPred_forall]
    refine .inter (isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (by fun_prop))
      (isOpen_iInter_of_finite fun m ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (by fun_prop) continuous_const)

@[simp]
theorem mem_gridFaceOpens {I : Fin k ↪ Fin n} {z : Fin n → ℤ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ gridFaceOpens ε I z ↔ (∀ j, y (I j) ∈ Ioo (ε * z (I j)) (ε * z (I j) + ε)) ∧
      ∀ m ∉ range I, |y m - ε * z m| < ε / 2 :=
  Iff.rfl

/-- A coordinate of a point of `gridFaceOpens ε I z` is within `ε` of the corresponding coordinate
of the corner `εz`. -/
private theorem abs_sub_lt_of_mem_gridFaceOpens (hε : 0 < ε) {I : Fin k ↪ Fin n}
    {z : Fin n → ℤ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ gridFaceOpens ε I z) (m : Fin n) :
    |y m - ε * z m| < ε := by
  by_cases hm : m ∈ range I
  · obtain ⟨j, rfl⟩ := hm
    have h := hy.1 j
    exact abs_sub_lt_iff.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  · linarith [hy.2 m hm]

/-- In `gridFaceOpens ε I z`, only coordinates off the directions `I` can be multiples of `ε`. -/
private theorem subset_compl_map_univ_of_mem_gridFaceOpens (hε : 0 < ε) {I : Fin k ↪ Fin n}
    {z : Fin n → ℤ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ gridFaceOpens ε I z)
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε) :
    S ⊆ (Finset.univ.map I)ᶜ := by
  intro i hi
  rw [mem_compl_map_univ_iff]
  rintro ⟨j, rfl⟩
  exact notMem_zmultiples_of_mem_Ioo hε (hy.1 j) (hS _ hi)

/-- The part of the coordinate plane of a grid cube in `gridFaceOpens ε I z` is the open cube. -/
theorem preimage_coordPlaneMap_gridFaceOpens (hε : 0 < ε) (I : Fin k ↪ Fin n) (z : Fin n → ℤ) :
    coordPlaneMap I (toLp 2 fun m ↦ ε * z m) ⁻¹' gridFaceOpens ε I z =
      ofLp ⁻¹' univ.pi fun _ ↦ Ioo 0 ε := by
  ext s
  simp only [mem_preimage, SetLike.mem_coe, mem_gridFaceOpens, coordPlaneMap_apply_apply,
    mem_univ_pi, mem_Ioo]
  constructor
  · exact fun h j ↦ ⟨by linarith [(h.1 j).1], by linarith [(h.1 j).2]⟩
  · refine fun h ↦ ⟨fun j ↦ ⟨by linarith [(h j).1], by linarith [(h j).2]⟩, fun m hm ↦ ?_⟩
    rw [coordPlaneMap_apply_of_notMem_range hm, PiLp.toLp_apply, sub_self, abs_zero]
    exact half_pos hε

/-- The part of the coordinate plane of a grid cube in `gridFaceOpens ε I z` is connected. -/
theorem isConnected_preimage_coordPlaneMap_gridFaceOpens (hε : 0 < ε) (I : Fin k ↪ Fin n)
    (z : Fin n → ℤ) :
    IsConnected (coordPlaneMap I (toLp 2 fun m ↦ ε * z m) ⁻¹' gridFaceOpens ε I z) := by
  rw [preimage_coordPlaneMap_gridFaceOpens hε]
  exact (PiLp.homeomorph 2 _).isConnected_preimage.2
    (isConnected_univ_pi.2 fun _ ↦ isConnected_Ioo hε)

/-- `gridFaceOpens ε I z` meets the `k`-skeleton only in the coordinate plane of the grid cube. -/
theorem gridFaceOpens_inter_gridSkeleton_subset (hε : 0 < ε) (I : Fin k ↪ Fin n)
    (z : Fin n → ℤ) :
    (gridFaceOpens ε I z : Set (EuclideanSpace ℝ (Fin n))) ∩ gridSkeleton ε k ⊆
      range (coordPlaneMap I (toLp 2 fun m ↦ ε * z m)) := by
  rintro y ⟨hy, S, hS, hSy⟩
  have hSI := subset_compl_map_univ_of_mem_gridFaceOpens hε hy hSy
  have hSeq : S = (Finset.univ.map I)ᶜ :=
    Finset.eq_of_subset_of_card_le hSI (by rw [card_compl_map_univ]; omega)
  refine ⟨toLp 2 fun j ↦ y (I j) - ε * z (I j), ?_⟩
  ext m
  by_cases hm : m ∈ range I
  · obtain ⟨j, rfl⟩ := hm
    simp [coordPlaneMap_apply_apply]
  · rw [coordPlaneMap_apply_of_notMem_range hm, PiLp.toLp_apply]
    have hmS : m ∈ S := hSeq ▸ mem_compl_map_univ_iff.2 hm
    exact (eq_of_mem_zmultiples_of_abs_sub_lt hε (hSy m hmS) (mul_intCast_mem_zmultiples ε (z m))
      (by linarith [hy.2 m hm])).symm

/-- `gridFaceOpens ε I z` misses the skeleta of dimension less than `k`. -/
theorem disjoint_gridFaceOpens_gridSkeleton (hε : 0 < ε) (I : Fin k ↪ Fin n) (z : Fin n → ℤ)
    {j : ℕ} (hj : j < k) :
    Disjoint (gridFaceOpens ε I z : Set (EuclideanSpace ℝ (Fin n))) (gridSkeleton ε j) := by
  refine disjoint_left.2 fun y hy ⟨S, hS, hSy⟩ ↦ ?_
  have hk : k ≤ n := by simpa using Fintype.card_le_of_embedding I
  have := Finset.card_le_card (subset_compl_map_univ_of_mem_gridFaceOpens hε hy hSy)
  rw [card_compl_map_univ] at this
  omega

/-- Every point of the `(k + 1)`-skeleton outside the `k`-skeleton lies in the neighbourhood
`gridFaceOpens ε I z` of a grid face with increasing `I`. -/
private theorem exists_mem_gridFaceOpens (hε : 0 < ε) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ gridSkeleton ε (k + 1)) (hyk : y ∉ gridSkeleton ε k) :
    ∃ I : Fin (k + 1) ↪ Fin n, StrictMono I ∧ ∃ z : Fin n → ℤ, y ∈ gridFaceOpens ε I z := by
  classical
  set S := Finset.univ.filter fun i ↦ y i ∈ AddSubgroup.zmultiples ε
  have hSy : ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε := fun i hi ↦ (Finset.mem_filter.1 hi).2
  obtain ⟨S₀, hS₀, hS₀y⟩ := hy
  have hS₀S : S₀ ⊆ S := fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, hS₀y i hi⟩
  have h₁ := Finset.card_le_card hS₀S
  have h₂ : ¬n ≤ k + S.card := fun h ↦ hyk ⟨S, h, hSy⟩
  have hcard : Sᶜ.card = k + 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  set I := Sᶜ.orderEmbOfFin hcard
  have hrange : range I = ((Sᶜ : Finset (Fin n)) : Set (Fin n)) :=
    Finset.range_orderEmbOfFin _ hcard
  refine ⟨I.toEmbedding, I.strictMono, fun m ↦ ⌊y m / ε⌋, fun j ↦ ?_, fun m hm ↦ ?_⟩
  · -- The coordinate `y (I j)` is not a multiple of `ε`, so it lies strictly between the
    -- consecutive multiples around it.
    have hj : I j ∉ S := Finset.mem_compl.1 (Sᶜ.orderEmbOfFin_mem hcard j)
    have hjL : y (I j) ∉ AddSubgroup.zmultiples ε := fun h ↦
      hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hle : ε * ⌊y (I j) / ε⌋ ≤ y (I j) := by
      have := Int.floor_le (y (I j) / ε)
      rwa [le_div_iff₀ hε, mul_comm] at this
    have hlt : y (I j) < ε * ⌊y (I j) / ε⌋ + ε := by
      have := Int.lt_floor_add_one (y (I j) / ε)
      rw [div_lt_iff₀ hε] at this
      linarith
    refine ⟨lt_of_le_of_ne hle fun h ↦ hjL ?_, hlt⟩
    convert mul_intCast_mem_zmultiples ε ⌊y (I j) / ε⌋ using 1
    exact h.symm
  · -- The coordinate `y m` is a multiple of `ε`, which the floor recovers.
    have hmS : m ∈ S := by
      by_contra h
      exact hm (hrange ▸ Finset.mem_coe.2 (Finset.mem_compl.2 h))
    obtain ⟨p, hp⟩ := AddSubgroup.mem_zmultiples_iff.1 (hSy m hmS)
    rw [zsmul_eq_mul] at hp
    simp only [← hp, mul_div_cancel_right₀ _ hε.ne', Int.floor_intCast, mul_comm ε, sub_self,
      abs_zero]
    exact half_pos hε

/-- **On the neighbourhood of its face, a grid cube is the current of its coordinate plane.** -/
theorem gridCubeCurrent_comp_monoCLM_gridFaceOpens (I : Fin k ↪ Fin n) (z : Fin n → ℤ)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (h : gridFaceOpens ε I z ≤ Ω) :
    gridCubeCurrent ε I z Ω ∘L
        (monoCLM ℝ : 𝓓(gridFaceOpens ε I z, EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) =
      coordPlaneCurrent I (toLp 2 fun m ↦ ε * z m) (gridFaceOpens ε I z) := by
  ext ω
  set x : EuclideanSpace ℝ (Fin n) := toLp 2 fun m ↦ ε * z m
  set f : (Fin k → ℝ) → ℝ := fun s ↦ ω (coordPlaneMap I x (toLp 2 s))
    fun j ↦ EuclideanSpace.single (I j) 1
  -- Off the closed cube, the plane leaves `gridFaceOpens ε I z`, where `ω` vanishes.
  have hf : ∀ s ∉ Icc (0 : Fin k → ℝ) fun _ ↦ ε, f s = 0 := by
    intro s hs
    have hω : ω (coordPlaneMap I x (toLp 2 s)) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hs ?_
      have hU := ω.tsupport_subset hmem
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have := (hU.1 j).1
        rw [coordPlaneMap_apply_apply, PiLp.toLp_apply, PiLp.toLp_apply] at this
        simpa using this.le
      · have := (hU.1 j).2
        rw [coordPlaneMap_apply_apply, PiLp.toLp_apply, PiLp.toLp_apply] at this
        simpa using this.le
    simp [f, hω]
  rw [ContinuousLinearMap.comp_apply, gridCubeCurrent_def, coordBoxCurrent_apply,
    coordPlaneCurrent_apply, coe_monoCLM_of_le le_rfl h]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    ← (PiLp.volume_preserving_toLp (Fin k)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding]

/-- For increasing `I` and `I'` and `(I', z') ≠ (I, z)`, the face neighbourhood
`gridFaceOpens ε I z` misses the closed grid cube with corner `εz'` spanned by the directions
`I'`. -/
private theorem disjoint_gridFaceOpens_image_coordPlaneMap (hε : 0 < ε) {I I' : Fin k ↪ Fin n}
    (hI : StrictMono I) (hI' : StrictMono I') {z z' : Fin n → ℤ} (hne : (I', z') ≠ (I, z)) :
    Disjoint (gridFaceOpens ε I z : Set (EuclideanSpace ℝ (Fin n)))
      (coordPlaneMap I' (toLp 2 fun m ↦ ε * z' m) '' (ofLp ⁻¹' Icc 0 fun _ ↦ ε)) := by
  refine disjoint_left.2 fun y hy hyQ ↦ hne ?_
  obtain ⟨s, hs, rfl⟩ := hyQ
  -- Off the directions `I'`, the coordinates of `y` are multiples of `ε`, so they are off the
  -- directions `I`: the directions agree.
  have hsub : Finset.univ.map I ⊆ Finset.univ.map I' := by
    intro m hm
    by_contra hm'
    have hmI' : m ∉ range I' := by simpa using hm'
    have hL := coordPlaneMap_apply_of_notMem_range hmI' (toLp 2 fun m ↦ ε * z' m) s
    rw [PiLp.toLp_apply] at hL
    refine Finset.mem_compl.1 (subset_compl_map_univ_of_mem_gridFaceOpens hε hy (S := {m})
      (fun i hi ↦ ?_) (Finset.mem_singleton_self m)) hm
    rw [Finset.mem_singleton.1 hi, hL]
    exact mul_intCast_mem_zmultiples ε (z' m)
  have hrange : range I' = range I := by
    simpa using congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n)))
      (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
  have hII : I = I' := DFunLike.coe_injective ((hI.range_inj_of_wellFoundedLT hI').1 hrange.symm)
  subst hII
  refine Prod.ext rfl (funext fun m ↦ ?_)
  dsimp only
  by_cases hm : m ∈ range I
  · -- Along a direction of the cube, the open and closed intervals `(εz, εz + ε)` and
    -- `[εz', εz' + ε]` meet only if `z = z'`.
    obtain ⟨j, rfl⟩ := hm
    have h₁ := hy.1 j
    have h₂ := hs
    rw [coordPlaneMap_apply_apply, PiLp.toLp_apply] at h₁
    have hs₁ : 0 ≤ s j := by simpa using h₂.1 j
    have hs₂ : s j ≤ ε := by simpa using h₂.2 j
    have ha : (z (I j) : ℝ) < z' (I j) + 1 := by nlinarith [h₁.1]
    have hb : (z' (I j) : ℝ) < z (I j) + 1 := by nlinarith [h₁.2]
    have ha' : z (I j) < z' (I j) + 1 := by exact_mod_cast ha
    have hb' : z' (I j) < z (I j) + 1 := by exact_mod_cast hb
    omega
  · -- Off the directions, both cubes lie in the hyperplane through their corners.
    have h₁ := hy.2 m hm
    rw [coordPlaneMap_apply_of_notMem_range hm, PiLp.toLp_apply] at h₁
    have h₂ := eq_of_mem_zmultiples_of_abs_sub_lt hε (mul_intCast_mem_zmultiples ε (z' m))
      (mul_intCast_mem_zmultiples ε (z m)) (by linarith)
    exact_mod_cast mul_left_cancel₀ hε.ne' h₂

/-- **Distinct grid cubes are zero on each other's face neighbourhoods.** For increasing `I` and
`I'` and `(I', z') ≠ (I, z)`, the grid cube with corner `εz'` spanned by the directions `I'` is zero
on `gridFaceOpens ε I z`. -/
theorem gridCubeCurrent_comp_monoCLM_gridFaceOpens_of_ne (hε : 0 < ε) {I I' : Fin k ↪ Fin n}
    (hI : StrictMono I) (hI' : StrictMono I') {z z' : Fin n → ℤ} (hne : (I', z') ≠ (I, z))
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (h : gridFaceOpens ε I z ≤ Ω) :
    gridCubeCurrent ε I' z' Ω ∘L
        (monoCLM ℝ : 𝓓(gridFaceOpens ε I z, EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) =
      0 :=
  comp_monoCLM_eq_zero_of_disjoint h ((disjoint_gridFaceOpens_image_coordPlaneMap hε hI hI'
    hne).mono_right (dsupport_gridCubeCurrent_subset ε I' z' Ω))

variable {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- On `gridFaceOpens ε I z`, a current supported in the `k`-skeleton is supported in the
coordinate plane of the grid cube. -/
theorem gridFaceOpens_inter_dsupport_comp_monoCLM_subset (hε : 0 < ε)
    {T : 𝓓(Ω, EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hTs : (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ dsupport T ⊆ gridSkeleton ε k)
    (I : Fin k ↪ Fin n) (z : Fin n → ℤ) (h : gridFaceOpens ε I z ≤ Ω) :
    (gridFaceOpens ε I z : Set (EuclideanSpace ℝ (Fin n))) ∩
        dsupport (T ∘L
          (monoCLM ℝ : 𝓓(gridFaceOpens ε I z, EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) ⊆
      range (coordPlaneMap I (toLp 2 fun m ↦ ε * z m)) := fun _ hy ↦
  gridFaceOpens_inter_gridSkeleton_subset hε I z
    ⟨hy.1, hTs ⟨h hy.1, dsupport_comp_monoCLM_subset _ hy.2⟩⟩

/-- On `gridFaceOpens ε I z`, a `(k + 1)`-current whose boundary is supported in the `k`-skeleton
has no boundary. -/
theorem comp_monoCLM_gridFaceOpens_comp_extDerivCLM (hε : 0 < ε)
    {T : 𝓓(Ω, EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hdTs : (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ dsupport (T ∘L extDerivCLM) ⊆ gridSkeleton ε k)
    (I : Fin (k + 1) ↪ Fin n) (z : Fin n → ℤ) (h : gridFaceOpens ε I z ≤ Ω) :
    (T ∘L (monoCLM ℝ :
        𝓓(gridFaceOpens ε I z, EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _)) ∘L
      extDerivCLM = 0 := by
  have hdisj := disjoint_gridFaceOpens_gridSkeleton hε I z (Nat.lt_succ_self k)
  rw [ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM]
  exact comp_monoCLM_eq_zero_of_disjoint h
    (disjoint_left.2 fun y hyU hyT ↦ disjoint_left.1 hdisj hyU (hdTs ⟨h hyU, hyT⟩))

end Face

section Constancy

variable {T : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),
  EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}

/-- A point of `gridFaceOpens ε I z` in a closed ball `closedBall 0 R` bounds the corner `z`. -/
private theorem mem_Icc_of_mem_gridFaceOpens (hε : 0 < ε) {R : ℝ} {I : Fin k ↪ Fin n}
    {z : Fin n → ℤ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ gridFaceOpens ε I z)
    (hyR : y ∈ Metric.closedBall 0 R) :
    z ∈ Fintype.piFinset fun _ ↦ Finset.Icc (-(⌈R / ε⌉ + 1)) (⌈R / ε⌉ + 1) := by
  rw [Fintype.mem_piFinset]
  have hyR' : ‖y‖ ≤ R := by simpa using hyR
  have hRε : R / ε ≤ ⌈R / ε⌉ := Int.le_ceil _
  rw [div_le_iff₀ hε] at hRε
  -- Each coordinate of `εz` is within `ε` of that of `y`, which is at most `R` in absolute value.
  have hz (m : Fin n) : |ε * z m| < ε * (⌈R / ε⌉ + 1) := by
    have h₁ := abs_sub_lt_of_mem_gridFaceOpens hε hy m
    have h₂ : |y m| ≤ R := (PiLp.norm_apply_le y m).trans hyR'
    have h₃ := abs_sub_abs_le_abs_sub (ε * z m) (y m)
    rw [abs_sub_comm] at h₃
    nlinarith
  intro m
  have h := hz m
  rw [abs_mul, abs_of_pos hε] at h
  have h' : |(z m : ℝ)| < ⌈R / ε⌉ + 1 := (mul_lt_mul_iff_right₀ hε).1 h
  have h'' : |z m| < ⌈R / ε⌉ + 1 := by exact_mod_cast h'
  rw [abs_lt] at h''
  rw [Finset.mem_Icc]
  omega

/-- A finite combination of grid cubes of dimension `k` is supported in the `k`-skeleton. -/
private theorem dsupport_sum_smul_gridCubeCurrent_subset {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (s : Finset ((Fin k ↪ Fin n) × (Fin n → ℤ))) (c : (Fin k ↪ Fin n) × (Fin n → ℤ) → ℝ) :
    dsupport ((∑ F ∈ s, c F • gridCubeCurrent ε F.1 F.2 Ω :
        𝓓(Ω, EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) : _ → ℝ) ⊆
      gridSkeleton ε k := by
  refine Finset.sum_induction _
    (fun S : 𝓓(Ω, EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ ↦
      dsupport (S : _ → ℝ) ⊆ gridSkeleton ε k)
    (fun S S' hS hS' ↦ ?_) (by simp [dsupport_zero]) fun F _ ↦ ?_
  · rw [FunLike.coe_add]
    exact (dsupport_add_subset _ _).trans (union_subset hS hS')
  · rw [FunLike.coe_smul]
    exact (dsupport_smul_subset _ _).trans
      (dsupport_gridCubeCurrent_subset_gridSkeleton ε F.1 F.2 Ω)

/-- A `(k + 1)`-current on `ℝⁿ` supported in the `(k + 1)`-skeleton, whose restriction to every
face neighbourhood `gridFaceOpens ε I z` with increasing `I` vanishes, is supported in the
`k`-skeleton. -/
private theorem dsupport_subset_gridSkeleton_of_forall_comp_monoCLM_eq_zero (hε : 0 < ε)
    (hTs : dsupport T ⊆ gridSkeleton ε (k + 1))
    (h : ∀ F : (Fin (k + 1) ↪ Fin n) × (Fin n → ℤ), StrictMono F.1 →
      T ∘L (monoCLM ℝ : 𝓓(gridFaceOpens ε F.1 F.2,
        EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) = 0) :
    dsupport T ⊆ gridSkeleton ε k := by
  intro y hy
  by_contra hyk
  obtain ⟨I, hI, z, hyU⟩ := exists_mem_gridFaceOpens hε (hTs hy) hyk
  exact notMem_dsupport_of_comp_monoCLM_eq_zero le_top (h (I, z) hI) hyU hy

/-- **A current in the grid skeleton is the combination of grid cubes with its local
coefficients.** Let `T` be a compactly supported `(k + 1)`-current on `ℝⁿ` such that `T` and `∂T`
have locally finite mass, supported in the `(k + 1)`-skeleton of the grid of side `ε > 0`. If on
the face neighbourhood `gridFaceOpens ε I z` of every grid cube with increasing `I`, `T` is the
multiple `c (I, z)` of the current of the plane of the cube, then `T` is the finite combination
`∑ c (I, z) • Q(I, z)` of these grid cubes. -/
theorem exists_finset_eq_sum_smul_gridCubeCurrent (hε : 0 < ε) (hT : IsLocallyNormal T)
    (hTc : IsCompact (dsupport T)) (hTs : dsupport T ⊆ gridSkeleton ε (k + 1))
    (c : (Fin (k + 1) ↪ Fin n) × (Fin n → ℤ) → ℝ)
    (hc : ∀ F : (Fin (k + 1) ↪ Fin n) × (Fin n → ℤ), StrictMono F.1 →
      T ∘L (monoCLM ℝ : 𝓓(gridFaceOpens ε F.1 F.2,
          EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) =
        c F • coordPlaneCurrent F.1 (toLp 2 fun m ↦ ε * F.2 m) (gridFaceOpens ε F.1 F.2)) :
    ∃ s : Finset ((Fin (k + 1) ↪ Fin n) × (Fin n → ℤ)),
      T = ∑ F ∈ s, c F • gridCubeCurrent ε F.1 F.2 ⊤ := by
  classical
  obtain ⟨R, hR⟩ := hTc.isBounded.subset_closedBall 0
  set N : ℤ := ⌈R / ε⌉ + 1
  -- The grid cubes with increasing directions whose corners lie in a box around the support.
  set s := (Finset.univ.filter fun I : Fin (k + 1) ↪ Fin n ↦ StrictMono I) ×ˢ
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-N) N
  refine ⟨s, ?_⟩
  set P := ∑ F ∈ s, c F • gridCubeCurrent ε F.1 F.2 ⊤
  have hP : IsLocallyNormal P := by
    refine Finset.sum_induction _ IsLocallyNormal (fun _ _ ↦ IsLocallyNormal.add)
      isLocallyNormal_zero fun F _ ↦ ?_
    exact ((isNormal_gridCubeCurrent ε F.1 F.2 ⊤).smul (c F)).isLocallyNormal
  -- On each face neighbourhood, `T` and `P` agree.
  have hloc (G : (Fin (k + 1) ↪ Fin n) × (Fin n → ℤ)) (hG : StrictMono G.1) :
      (T - P) ∘L (monoCLM ℝ : 𝓓(gridFaceOpens ε G.1 G.2,
        EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) = 0 := by
    have hoff (F : (Fin (k + 1) ↪ Fin n) × (Fin n → ℤ)) (hF : F ∈ s) (hne : F ≠ G) :
        (c F • gridCubeCurrent ε F.1 F.2 ⊤) ∘L (monoCLM ℝ : 𝓓(gridFaceOpens ε G.1 G.2,
          EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) = 0 := by
      rw [ContinuousLinearMap.smul_comp, gridCubeCurrent_comp_monoCLM_gridFaceOpens_of_ne hε hG
        (Finset.mem_filter.1 (Finset.mem_product.1 hF).1).2 hne le_top, smul_zero]
    have hsum : P ∘L (monoCLM ℝ : 𝓓(gridFaceOpens ε G.1 G.2,
        EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) =
        ∑ F ∈ s, (c F • gridCubeCurrent ε F.1 F.2 ⊤) ∘L (monoCLM ℝ : 𝓓(gridFaceOpens ε G.1 G.2,
          EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) := by
      ext ω
      simp [P]
    rw [ContinuousLinearMap.sub_comp, hsum, sub_eq_zero]
    by_cases hGs : G ∈ s
    · rw [Finset.sum_eq_single_of_mem G hGs hoff, ContinuousLinearMap.smul_comp,
        gridCubeCurrent_comp_monoCLM_gridFaceOpens _ _ le_top, hc G hG]
    · -- The face neighbourhood of a cube outside `s` misses the support of `T`.
      rw [Finset.sum_eq_zero fun F hF ↦ hoff F hF fun h ↦ hGs (h ▸ hF)]
      refine comp_monoCLM_eq_zero_of_disjoint le_top (disjoint_left.2 fun y hyU hyT ↦ hGs ?_)
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hG⟩,
        mem_Icc_of_mem_gridFaceOpens hε hyU (hR hyT)⟩
  -- Hence `T - P` is supported in the `k`-skeleton, so it vanishes.
  have hTPs : dsupport (T - P : _ → ℝ) ⊆ gridSkeleton ε (k + 1) := by
    intro y hy
    rw [FunLike.coe_sub, sub_eq_add_neg] at hy
    rcases dsupport_add_subset _ _ hy with hyT | hyP
    · exact hTs hyT
    · rw [dsupport_neg] at hyP
      exact dsupport_sum_smul_gridCubeCurrent_subset s c hyP
  exact sub_eq_zero.1 ((hT.sub hP).eq_zero_of_inter_dsupport_subset_gridSkeleton hε le_rfl
    (inter_subset_right.trans (dsupport_subset_gridSkeleton_of_forall_comp_monoCLM_eq_zero hε hTPs
      hloc)))

/-- **Constancy in the skeleton of a cubical grid.** Let `T` be a compactly supported
`(k + 1)`-current on `ℝⁿ` such that `T` and `∂T` have locally finite mass. If `T` is supported in
the `(k + 1)`-skeleton and `∂T` in the `k`-skeleton of the cubical grid of side `ε > 0`, then `T`
is a real linear combination of grid cubes of dimension `k + 1`. -/
theorem mem_span_gridCubeCurrent_of_dsupport_subset_gridSkeleton (hε : 0 < ε)
    (hT : IsLocallyNormal T) (hTc : IsCompact (dsupport T))
    (hTs : dsupport T ⊆ gridSkeleton ε (k + 1))
    (hdTs : dsupport (T ∘L extDerivCLM) ⊆ gridSkeleton ε k) :
    T ∈ Submodule.span ℝ
      (range fun F : (Fin (k + 1) ↪ Fin n) × (Fin n → ℤ) ↦ gridCubeCurrent ε F.1 F.2 ⊤) := by
  have hc (F : (Fin (k + 1) ↪ Fin n) × (Fin n → ℤ)) : ∃ c : ℝ,
      T ∘L (monoCLM ℝ : 𝓓(gridFaceOpens ε F.1 F.2,
          EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] _) =
        c • coordPlaneCurrent F.1 (toLp 2 fun m ↦ ε * F.2 m) (gridFaceOpens ε F.1 F.2) :=
    (existsUnique_eq_smul_coordPlaneCurrent_of_comp_extDerivCLM_eq_zero
      (isConnected_preimage_coordPlaneMap_gridFaceOpens hε F.1 F.2)
      (isLocallyNormal_succ_iff.1 hT).1.comp_monoCLM
      (gridFaceOpens_inter_dsupport_comp_monoCLM_subset hε (inter_subset_right.trans hTs) F.1 F.2
        le_top)
      (comp_monoCLM_gridFaceOpens_comp_extDerivCLM hε (inter_subset_right.trans hdTs) F.1 F.2
        le_top)).exists
  choose c hc using hc
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_smul_gridCubeCurrent hε hT hTc hTs c fun F _ ↦ hc F
  rw [hs]
  exact Submodule.sum_mem _ fun F _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)

end Constancy

end TauCeti
