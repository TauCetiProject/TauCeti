/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Tessellation.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Linarith

/-!
# The tessellation of `ℝ^d` by unit cubes

The cubes `∏ i, [z i, z i + 1]` with `z ∈ ℤ^d` form a tessellation of `ℝ^d`
(`isTessellation_cubeTess`), which is face-to-face (`isFaceToFace_cubeTess`). Its vertices are the
points of `ℤ^d`, and each of them lies in `2 ^ d` cubes (`encard_cubeTess_of_mem_tessFaces_zero`).
A vertex of a normal tessellation lies in `d + 1` cells, so the tessellation by cubes is normal
exactly when `d ≤ 1` (`isNormal_cubeTess_iff`): the unit intervals of the line form a normal
tessellation, and the unit squares of the plane a face-to-face tessellation that is not normal.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Definition 10.1.1,
  p. 446, face-to-face mosaics, p. 447, and normal mosaics, p. 448.
-/

public section

open Module Set TopologicalSpace

namespace TauCeti.Examples.CubeTessellation

variable {d : ℕ}

local notation "𝔼 " d:max => EuclideanSpace ℝ (Fin d)

/-- The unit cube `∏ i, [z i, z i + 1]` as a nonempty compact set. -/
def cube (z : Fin d → ℤ) : NonemptyCompacts (𝔼 d) where
  carrier := {x | ∀ i, x i ∈ Icc (z i : ℝ) (z i + 1)}
  isCompact' := by
    have h := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun i ↦ isCompact_Icc (a := (z i : ℝ)) (b := z i + 1))
    convert h using 1
    ext x
    simp [-pi_univ_Icc]
  nonempty' := ⟨WithLp.toLp 2 fun i ↦ (z i : ℝ), fun i ↦ by simp⟩

/-- The set of all unit cubes with corners in `ℤ^d`. -/
def cubeTess (d : ℕ) : Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :=
  range cube

/-- A point lies in the cube at `z` exactly when its `i`-th coordinate lies in `[z i, z i + 1]` for
every `i`. -/
@[simp]
theorem mem_cube {z : Fin d → ℤ} {x : 𝔼 d} : x ∈ cube z ↔ ∀ i, x i ∈ Icc (z i : ℝ) (z i + 1) :=
  Iff.rfl

/-- The members of `cubeTess d` are the unit cubes. -/
@[simp]
theorem mem_cubeTess {K : NonemptyCompacts (𝔼 d)} : K ∈ cubeTess d ↔ ∃ z, cube z = K :=
  Iff.rfl

/-- Different corners give different cubes. -/
theorem cube_injective : Function.Injective (cube (d := d)) := fun z w h ↦ by
  have hz : WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ cube w := h ▸ mem_cube.2 fun i ↦ by simp
  have hw : WithLp.toLp 2 (fun i ↦ (w i : ℝ)) ∈ cube z := h ▸ mem_cube.2 fun i ↦ by simp
  funext i
  exact le_antisymm (by simpa using (mem_cube.1 hw i).1) (by simpa using (mem_cube.1 hz i).1)

/-- The interior of a cube is the open cube. -/
theorem interior_cube (z : Fin d → ℤ) :
    interior (cube z : Set (𝔼 d)) = {x | ∀ i, x i ∈ Ioo (z i : ℝ) (z i + 1)} := by
  have h : (cube z : Set (𝔼 d)) = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
      univ.pi fun i ↦ Icc (z i : ℝ) (z i + 1) := by
    ext x
    simp [-pi_univ_Icc]
  rw [h, ← Homeomorph.preimage_interior, interior_pi_set finite_univ]
  ext x
  simp

/-- The unit cubes form a tessellation of `ℝ^d`. -/
theorem isTessellation_cubeTess : IsTessellation (cubeTess d) := by
  refine isTessellation_iff.2 ⟨?_, ?_, ?_, fun C hC ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨fun x hx y hy a b ha hb hab i ↦ ?_, WithLp.toLp 2 fun i ↦ (z i : ℝ) + 1 / 2, ?_⟩
    · simpa using convex_Icc (𝕜 := ℝ) _ _ (hx i) (hy i) ha hb hab
    · rw [interior_cube]
      exact fun i ↦ ⟨by simp, by simp; norm_num⟩
  · exact eq_univ_of_forall fun x ↦ mem_biUnion (mem_range_self fun i ↦ ⌊x i⌋) fun i ↦
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hne
    rw [interior_cube, interior_cube, disjoint_left]
    refine fun x hz hw ↦ hne (congrArg cube (funext fun i ↦ ?_))
    rw [← Int.floor_eq_iff.2 ⟨(hz i).1.le, (hz i).2⟩, Int.floor_eq_iff.2 ⟨(hw i).1.le, (hw i).2⟩]
  · -- a cube that meets a ball of radius `R` has its corner in a bounded box
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
    refine ((finite_Icc (fun _ : Fin d ↦ -⌈R⌉ - 1) fun _ ↦ ⌈R⌉).image cube).subset ?_
    rintro _ ⟨⟨z, rfl⟩, x, hxz, hxC⟩
    have hx (i : Fin d) : |x i| ≤ ⌈R⌉ :=
      (PiLp.norm_apply_le x i).trans ((mem_closedBall_zero_iff.1 (hR hxC)).trans (Int.le_ceil R))
    refine mem_image_of_mem _ ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h : -(⌈R⌉ : ℝ) ≤ z i + 1 := (neg_le_of_abs_le (hx i)).trans (hxz i).2
      have h' : -⌈R⌉ ≤ z i + 1 := by exact_mod_cast h
      linarith
    · exact_mod_cast (hxz i).1.trans (le_of_abs_le (hx i))

/-- Let the intervals `[m, m + 1]` and `[n, n + 1]` share the point `p`. On `[m, m + 1]` the linear
function `x ↦ (n - m) x` is largest at `p`, and the points where it is as large are those of
`[n, n + 1]`. -/
private theorem mul_le_mul_and_iff_mem_Icc {m n : ℤ} {p x : ℝ} (hm : p ∈ Icc (m : ℝ) (m + 1))
    (hn : p ∈ Icc (n : ℝ) (n + 1)) (hx : x ∈ Icc (m : ℝ) (m + 1)) :
    (n - m : ℝ) * x ≤ (n - m) * p ∧ ((n - m : ℝ) * x = (n - m) * p ↔ x ∈ Icc (n : ℝ) (n + 1)) := by
  have h₁ : n ≤ m + 1 := by exact_mod_cast hn.1.trans hm.2
  have h₂ : m ≤ n + 1 := by exact_mod_cast hm.1.trans hn.2
  obtain ⟨hm₁, hm₂⟩ := hm
  obtain ⟨hn₁, hn₂⟩ := hn
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain rfl | rfl | rfl : n = m - 1 ∨ n = m ∨ n = m + 1 := by omega
  all_goals
    push_cast at hn₁ hn₂ ⊢
    refine ⟨by linarith, fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ?_⟩
    linarith [h.1, h.2]

/-- The tessellation by unit cubes is face-to-face: if the cubes at `z` and `w` meet, their
intersection is exposed in the cube at `z` by the linear function `x ↦ ∑ i, (w i - z i) x i`. -/
theorem isFaceToFace_cubeTess : IsFaceToFace (cubeTess d) := by
  refine isFaceToFace_iff.2 ?_
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ ⟨p, hpz, hpw⟩
  let l : StrongDual ℝ (𝔼 d) := ∑ i, (w i - z i : ℝ) • EuclideanSpace.proj i
  have hl (x : 𝔼 d) : l x = ∑ i, (w i - z i : ℝ) * x i := by simp [l]
  have hle (x : 𝔼 d) (hx : x ∈ cube z) (i : Fin d) :=
    mul_le_mul_and_iff_mem_Icc (hpz i) (hpw i) (hx i)
  refine ⟨l, Subset.antisymm (fun x hx ↦ ⟨hx.1, fun y hy ↦ ?_⟩) fun x hx ↦ ⟨hx.1, fun i ↦ ?_⟩⟩
  · rw [hl, hl, Finset.sum_congr rfl fun i _ ↦ (hle x hx.1 i).2.2 (hx.2 i)]
    exact Finset.sum_le_sum fun i _ ↦ (hle y hy i).1
  · have h := hx.2 p hpz
    rw [hl, hl] at h
    exact (hle x hx.1 i).2.1 <| (Finset.sum_eq_sum_iff_of_le fun i _ ↦ (hle x hx.1 i).1).1
      (h.antisymm' (Finset.sum_le_sum fun i _ ↦ (hle x hx.1 i).1)) i (Finset.mem_univ i)

/-- A point of `ℤ^d` lies in `2 ^ d` unit cubes. -/
theorem encard_setOf_mem_cubeTess (n : Fin d → ℤ) :
    {K ∈ cubeTess d | WithLp.toLp 2 (fun i ↦ (n i : ℝ)) ∈ K}.encard = 2 ^ d := by
  have h : {K ∈ cubeTess d | WithLp.toLp 2 (fun i ↦ (n i : ℝ)) ∈ K} =
      cube '' (Fintype.piFinset fun i ↦ ({n i - 1, n i} : Finset ℤ) : Set (Fin d → ℤ)) := by
    ext K
    constructor
    · rintro ⟨⟨z, rfl⟩, hz⟩
      refine mem_image_of_mem _ (Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i ↦ ?_))
      have h₁ : z i ≤ n i := by simpa using (hz i).1
      have h₂ : (n i : ℝ) ≤ z i + 1 := (hz i).2
      norm_cast at h₂
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_range_self z, fun i ↦ ?_⟩
      have hi := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hz) i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hi | hi <;> simp [hi]
  rw [h, cube_injective.injOn.encard_image, encard_coe_eq_coe_finsetCard, Fintype.card_piFinset]
  simp

/-- The vertices of the tessellation by unit cubes are points of `ℤ^d`. -/
theorem exists_eq_singleton_of_mem_tessFaces_zero {F : NonemptyCompacts (𝔼 d)}
    (hF : F ∈ tessFaces (cubeTess d) 0) :
    ∃ n : Fin d → ℤ, (F : Set (𝔼 d)) = {WithLp.toLp 2 fun i ↦ (n i : ℝ)} := by
  obtain ⟨_, ⟨z, rfl⟩, hF⟩ := mem_tessFaces.1 hF
  obtain ⟨hexp, hdim⟩ := mem_faces.1 hF
  have hsub : (F : Set (𝔼 d)).Subsingleton :=
    (vectorSpan_eq_bot_iff_subsingleton ℝ).1 (Submodule.finrank_eq_zero.1 hdim)
  obtain ⟨x, hx⟩ := F.nonempty
  have hxz := hexp.subset hx
  -- an interior coordinate could be moved both ways inside the cube, so `x` would not be extreme
  have hint (i : Fin d) : ∃ m : ℤ, x i = m := by
    by_contra! hi
    have h₁ : (z i : ℝ) < x i := (hxz i).1.lt_of_ne (hi (z i)).symm
    have h₂ : x i < z i + 1 := (hxz i).2.lt_of_ne (by exact_mod_cast hi (z i + 1))
    let a (t : ℝ) : 𝔼 d := WithLp.toLp 2 (Function.update x i t)
    have ha {t : ℝ} (ht : t ∈ Icc (z i : ℝ) (z i + 1)) : a t ∈ (cube z : Set (𝔼 d)) := fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa [a] using ht
      · simpa [a, hj] using hxz j
    have hseg : x ∈ openSegment ℝ (a (z i)) (a (z i + 1)) := by
      refine ⟨z i + 1 - x i, x i - z i, by linarith, by linarith, by ring, ?_⟩
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [a]
        ring
      · simp [a, hj]
        ring
    have hmem := hexp.isExtreme.left_mem_of_mem_openSegment (ha (by simp)) (ha (by simp)) hx hseg
    have := congrArg (fun y : 𝔼 d ↦ y i) (hsub hmem hx)
    simp [a] at this
    linarith
  choose n hn using hint
  have hxn : x = WithLp.toLp 2 fun i ↦ (n i : ℝ) := by
    ext i
    exact hn i
  exact ⟨n, hxn ▸ hsub.eq_singleton_of_mem hx⟩

/-- Every vertex of the tessellation by unit cubes lies in `2 ^ d` cubes. -/
theorem encard_cubeTess_of_mem_tessFaces_zero {F : NonemptyCompacts (𝔼 d)}
    (hF : F ∈ tessFaces (cubeTess d) 0) :
    {K ∈ cubeTess d | (F : Set (𝔼 d)) ⊆ K}.encard = 2 ^ d := by
  obtain ⟨n, hn⟩ := exists_eq_singleton_of_mem_tessFaces_zero hF
  simpa [hn] using encard_setOf_mem_cubeTess n

/-- The origin is a vertex of the tessellation by unit cubes. -/
theorem singleton_zero_mem_tessFaces_zero :
    ({0} : NonemptyCompacts (𝔼 d)) ∈ tessFaces (cubeTess d) 0 := by
  -- the origin is the intersection of the cubes at `0` and at `(-1, …, -1)`
  have h : (cube (0 : Fin d → ℤ) : Set (𝔼 d)) ∩ cube (-1 : Fin d → ℤ) = {0} := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · ext i
      have h₁ := (hx.1 i).1
      have h₂ := (hx.2 i).2
      simp at h₁ h₂ ⊢
      linarith
    · rintro rfl
      exact ⟨fun i ↦ by simp, fun i ↦ by simp⟩
  refine mem_tessFaces.2 ⟨cube 0, mem_range_self 0, mem_faces.2 ⟨?_, ?_⟩⟩
  · rw [NonemptyCompacts.coe_singleton, ← h]
    exact isFaceToFace_iff.1 isFaceToFace_cubeTess _ (mem_range_self 0) _ (mem_range_self (-1))
  · rw [NonemptyCompacts.coe_singleton, vectorSpan_singleton, finrank_bot]

/-- The tessellation of `ℝ^d` by unit cubes is normal exactly when `d ≤ 1`: a vertex lies in `2 ^ d`
cubes, and in a normal tessellation it lies in `d + 1` cells. -/
theorem isNormal_cubeTess_iff : IsNormal (cubeTess d) ↔ d ≤ 1 := by
  rw [isTessellation_cubeTess.isNormal_iff]
  constructor
  · intro h
    have h₀ := h.2 0 d.zero_le _ singleton_zero_mem_tessFaces_zero
    rw [encard_cubeTess_of_mem_tessFaces_zero singleton_zero_mem_tessFaces_zero] at h₀
    have h₁ : 2 ^ d = d + 1 := by exact_mod_cast h₀
    by_contra! hd
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have := e.lt_two_pow_self
    rw [pow_add] at h₁
    omega
  · refine fun hd ↦ ⟨isFaceToFace_cubeTess, fun k hk F hF ↦ ?_⟩
    obtain rfl | hkd := hk.eq_or_lt
    · -- a cell lies in no other cell
      rw [isTessellation_cubeTess.tessFaces_eq_self] at hF
      have h : {K ∈ cubeTess k | (F : Set (EuclideanSpace ℝ (Fin k))) ⊆ K} = {F} := by
        ext K
        exact ⟨fun hK ↦ (isTessellation_cubeTess.eq_of_subset hF hK.1 hK.2).symm,
          by rintro rfl; exact ⟨hF, Subset.rfl⟩⟩
      rw [h, encard_singleton]
      simp
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ d = 1 := by omega
      rw [encard_cubeTess_of_mem_tessFaces_zero hF]
      norm_num

end TauCeti.Examples.CubeTessellation
