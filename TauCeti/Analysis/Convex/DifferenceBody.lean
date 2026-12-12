/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The halved difference body of a parallelepiped

For a set `K` in a real vector space, `K - K` is its difference body. Let `v : ι → V` be a finite
family and `P = parallelepiped ℝ v`. Half the difference body of `P` is the translate of `P` by
`-(1 / 2) • ∑ i, v i`, the copy of `P` centred at the origin. For a convex set `K` and a linearly
independent family `v`, the converse holds: if `(1 / 2) • (K - K)` is a translate of `P`, then
`K` is a translate of `P`. Convexity and linear independence are both necessary: the boundary of
the unit square and a triangle in `ℝ²` with a family of three vectors give counterexamples.

## Main statements

* `parallelepiped_eq_image_fintypeLinearCombination`: `P` is the image of the cube `[0, 1]^ι`
  under `t ↦ ∑ i, t i • v i`.
* `half_smul_parallelepiped_sub_parallelepiped`: `(1 / 2) • (P - P)` is the translate of `P` by
  `-(1 / 2) • ∑ i, v i`.
* `neg_vadd_parallelepiped_eq_self_iff`: a translate `c +ᵥ P` is symmetric under `x ↦ -x`
  exactly when `c = -(1 / 2) • ∑ i, v i`.
* `LinearIndependent.exists_subset_vadd_parallelepiped_of_sub_eq`: for linearly independent `v`,
  a set `K` with `K - K = P - P` lies in a translate of `P`.
* `Convex.sub_eq_parallelepiped_sub_iff`: for linearly independent `v`, a convex set `K` has the
  difference body `P - P` exactly when `K` is a translate of `P`.
* `exists_half_smul_sub_eq_vadd_parallelepiped_iff`: for linearly independent `v`,
  `(1 / 2) • (K - K)` is a translate of `P` exactly when the convex set `K` is a translate of `P`.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- The parallelepiped spanned by `v` is the image of the cube `[0, 1]^ι` under the linear map
`t ↦ ∑ i, t i • v i`. -/
theorem parallelepiped_eq_image_fintypeLinearCombination (v : ι → V) :
    parallelepiped ℝ v = Fintype.linearCombination ℝ v '' univ.pi fun _ ↦ Icc 0 1 := by
  ext x
  simp [mem_parallelepiped_iff, Fintype.linearCombination_apply, ← pi_univ_Icc, eq_comm]

/-- Half the difference body of `parallelepiped ℝ v` is the translate of `parallelepiped ℝ v` by
`-(1 / 2) • ∑ i, v i`, that is, the copy of the parallelepiped centred at the origin. -/
theorem half_smul_parallelepiped_sub_parallelepiped (v : ι → V) :
    (1 / 2 : ℝ) • (parallelepiped ℝ v - parallelepiped ℝ v) =
      (-(1 / 2 : ℝ) • ∑ i, v i) +ᵥ parallelepiped ℝ v := by
  set L := Fintype.linearCombination ℝ v
  have hsum : ∑ i, v i = L 1 := by simp [L, Fintype.linearCombination_apply]
  rw [hsum, parallelepiped_eq_image_fintypeLinearCombination]
  ext x
  simp only [mem_smul_set, mem_sub, mem_vadd_set, mem_image, mem_univ_pi, mem_Icc, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨(1 / 2 : ℝ) • (s - t + 1), fun i ↦ ?_, rfl⟩, ?_⟩
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
      constructor <;> linarith [(hs i).1, (hs i).2, (ht i).1, (ht i).2]
    · rw [map_smul, map_add, map_sub]
      module
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨u, hu, rfl⟩, _, ⟨1 - u, fun i ↦ ?_, rfl⟩, rfl⟩, ?_⟩
    · simp only [Pi.sub_apply, Pi.one_apply]
      constructor <;> linarith [(hu i).1, (hu i).2]
    · rw [map_sub]
      module

/-- For every finite family `v`, the translate `c +ᵥ parallelepiped ℝ v` is symmetric under
`x ↦ -x` exactly when `c = -(1 / 2) • ∑ i, v i`. -/
theorem neg_vadd_parallelepiped_eq_self_iff {v : ι → V} {c : V} :
    -(c +ᵥ parallelepiped ℝ v) = c +ᵥ parallelepiped ℝ v ↔ c = -(1 / 2 : ℝ) • ∑ i, v i := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, ← half_smul_parallelepiped_sub_parallelepiped, ← smul_set_neg, neg_sub]⟩
  -- Test the symmetry at the point of `c +ᵥ parallelepiped ℝ v` where `f` is least.
  have key (f : Module.Dual ℝ V) : f (-(2 : ℝ) • c) ≤ f (∑ i, v i) := by
    set u : ι → ℝ := fun i ↦ if f (v i) < 0 then 1 else 0
    have hu : u ∈ Icc (0 : ι → ℝ) 1 := by
      simp only [mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, u]
      constructor <;> intro i <;> split_ifs <;> norm_num
    have hmem : -(c + ∑ i, u i • v i) ∈ c +ᵥ parallelepiped ℝ v := by
      rw [← h, mem_neg, neg_neg, ← vadd_eq_add]
      exact vadd_mem_vadd_set ((mem_parallelepiped_iff _ _).2 ⟨u, hu, rfl⟩)
    obtain ⟨p, hp, hpc⟩ := mem_vadd_set.1 hmem
    obtain ⟨s, hs, rfl⟩ := (mem_parallelepiped_iff _ _).1 hp
    have he : -(2 : ℝ) • c = ∑ i, (s i + u i) • v i := by
      rw [vadd_eq_add] at hpc
      simp only [add_smul, Finset.sum_add_distrib]
      linear_combination (norm := module) -hpc
    rw [he, map_sum, map_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hs0 : 0 ≤ s i := hs.1 i
    have hs1 : s i ≤ 1 := hs.2 i
    rw [map_smul, smul_eq_mul]
    simp only [u]
    split_ifs with hf
    · nlinarith
    · nlinarith [not_lt.1 hf]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro f
  have h1 := key f
  have h2 := key (-f)
  simp only [LinearMap.neg_apply, map_smul, map_sub, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- For a linearly independent family `v`, a set `K` whose difference body `K - K` is that of
`parallelepiped ℝ v` lies in a translate of `parallelepiped ℝ v`. -/
theorem _root_.LinearIndependent.exists_subset_vadd_parallelepiped_of_sub_eq {v : ι → V}
    (hv : LinearIndependent ℝ v) {K : Set V}
    (h : K - K = parallelepiped ℝ v - parallelepiped ℝ v) :
    ∃ y : V, K ⊆ y +ᵥ parallelepiped ℝ v := by
  have hP := parallelepiped_eq_image_fintypeLinearCombination v
  set L := Fintype.linearCombination ℝ v
  -- A difference of two points of `K` is `L s - L t` for `s` and `t` in the unit cube.
  have hKP (a : V) (ha : a ∈ K) (b : V) (hb : b ∈ K) :
      ∃ s ∈ univ.pi (fun _ ↦ Icc (0 : ℝ) 1), ∃ t ∈ univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        L s - L t = a - b := by
    have hab := sub_mem_sub ha hb
    rw [h, hP] at hab
    obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hst⟩ := mem_sub.1 hab
    exact ⟨s, hs, t, ht, hst⟩
  -- The vector `L 1 = L 1 - L 0` of `P - P` is a difference `x - y` of two points of `K`.
  have h1 : L 1 ∈ K - K := by
    rw [h, hP]
    exact mem_sub.2 ⟨L 1, mem_image_of_mem L (mem_univ_pi.2 fun _ ↦ by simp), L 0,
      mem_image_of_mem L (mem_univ_pi.2 fun _ ↦ by simp), by rw [map_zero, sub_zero]⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_sub.1 h1
  refine ⟨y, fun z hz ↦ ?_⟩
  obtain ⟨s, hs, t, ht, hst⟩ := hKP z hz y hy
  obtain ⟨s', hs', t', ht', hst'⟩ := hKP x hx z hz
  have he : s - t + (s' - t') = 1 := hv.fintypeLinearCombination_injective <| by
    rw [map_add, map_sub, map_sub, hst, hst', ← hxy]
    abel
  rw [hP]
  refine mem_vadd_set.2 ⟨L (s - t), mem_image_of_mem L (mem_univ_pi.2 fun i ↦ ?_), ?_⟩
  · have hi : s i - t i + (s' i - t' i) = 1 := by
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] using congrFun he i
    have hsi := mem_univ_pi.1 hs i
    have hti := mem_univ_pi.1 ht i
    have hsi' := mem_univ_pi.1 hs' i
    have hti' := mem_univ_pi.1 ht' i
    rw [Pi.sub_apply]
    constructor <;> linarith [hsi.1, hsi.2, hti.1, hti.2, hsi'.1, hsi'.2, hti'.1, hti'.2]
  · rw [map_sub, hst, vadd_eq_add]
    abel

/-- For a convex set `K` and a linearly independent family `v`, the difference body `K - K` is
equal to that of `parallelepiped ℝ v` exactly when `K` is a translate of `parallelepiped ℝ v`. -/
theorem _root_.Convex.sub_eq_parallelepiped_sub_iff {K : Set V} (hK : Convex ℝ K) {v : ι → V}
    (hv : LinearIndependent ℝ v) :
    K - K = parallelepiped ℝ v - parallelepiped ℝ v ↔ ∃ b : V, K = b +ᵥ parallelepiped ℝ v := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ by rw [hb, Set.vadd_sub_vadd_comm, sub_self, zero_vadd]⟩
  obtain ⟨y, hKy⟩ := hv.exists_subset_vadd_parallelepiped_of_sub_eq h
  refine ⟨y, hKy.antisymm ?_⟩
  -- `K` contains each vertex of `y +ᵥ parallelepiped ℝ v`, so it contains their convex hull.
  have hsub := h.symm.subset
  rw [parallelepiped_eq_convexHull, ← convexHull_vadd]
  refine convexHull_min (fun a ha ↦ ?_) hK
  obtain ⟨_, hw, rfl⟩ := mem_vadd_set.1 ha
  obtain ⟨g, hg, rfl⟩ := (mem_fintype_sum _ _).1 hw
  -- Each `g i` is `σ i • v i` with `σ i ∈ {0, 1}`.
  have hσ (i : ι) : ∃ r : ℝ, (r = 0 ∨ r = 1) ∧ g i = r • v i := by
    rcases hg i with h | h
    · exact ⟨0, .inl rfl, by rw [h, zero_smul]⟩
    · exact ⟨1, .inr rfl, by rw [mem_singleton_iff.1 h, one_smul]⟩
  choose σ hσ01 hgσ using hσ
  rw [parallelepiped_eq_image_fintypeLinearCombination] at hKy hsub
  set L := Fintype.linearCombination ℝ v
  have hgL : ∑ i, g i = L σ := by simp [L, Fintype.linearCombination_apply, hgσ]
  -- The vector `L σ - L (1 - σ)` lies in `P - P ⊆ K - K`.
  have hσI : σ ∈ univ.pi fun _ ↦ Icc (0 : ℝ) 1 := mem_univ_pi.2 fun i ↦ by
    rcases hσ01 i with h | h <;> simp [h]
  have hσI' : 1 - σ ∈ univ.pi fun _ ↦ Icc (0 : ℝ) 1 := mem_univ_pi.2 fun i ↦ by
    rcases hσ01 i with h | h <;> simp [h]
  obtain ⟨x, hx, z, hz, hxz⟩ :=
    mem_sub.1 (hsub (sub_mem_sub (mem_image_of_mem L hσI) (mem_image_of_mem L hσI')))
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := mem_vadd_set.1 (hKy hx)
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := mem_vadd_set.1 (hKy hz)
  have hpq : p - q = σ - (1 - σ) := hv.fintypeLinearCombination_injective <| by
    rw [map_sub, map_sub]
    rw [vadd_eq_add, vadd_eq_add] at hxz
    linear_combination (norm := module) hxz
  -- Coordinatewise, `p i - q i = 2 σ i - 1` with `p i, q i ∈ [0, 1]` forces `p i = σ i`.
  have hpσ : p = σ := funext fun i ↦ by
    have hi : p i - q i = σ i - (1 - σ i) := by
      simpa only [Pi.sub_apply, Pi.one_apply] using congrFun hpq i
    have hpi := mem_univ_pi.1 hp i
    have hqi := mem_univ_pi.1 hq i
    rcases hσ01 i with h | h <;> rw [h] at hi ⊢ <;>
      linarith [hpi.1, hpi.2, hqi.1, hqi.2]
  rw [hgL, ← hpσ]
  exact hx

/-- **The halved difference body of a parallelepiped.** For a convex set `K` and a linearly
independent finite family `v` in a real vector space, `(1 / 2) • (K - K)` is a translate of
`parallelepiped ℝ v` exactly when `K` is a translate of `parallelepiped ℝ v`. -/
theorem exists_half_smul_sub_eq_vadd_parallelepiped_iff {K : Set V} (hK : Convex ℝ K)
    {v : ι → V} (hv : LinearIndependent ℝ v) :
    (∃ c : V, (1 / 2 : ℝ) • (K - K) = c +ᵥ parallelepiped ℝ v) ↔
      ∃ b : V, K = b +ᵥ parallelepiped ℝ v := by
  rw [← hK.sub_eq_parallelepiped_sub_iff hv]
  constructor
  · rintro ⟨c, hc⟩
    have hsym : -(c +ᵥ parallelepiped ℝ v) = c +ᵥ parallelepiped ℝ v := by
      rw [← hc, ← smul_set_neg, neg_sub]
    have hhalf :
        (1 / 2 : ℝ) • (K - K) = (1 / 2 : ℝ) • (parallelepiped ℝ v - parallelepiped ℝ v) := by
      rw [hc, half_smul_parallelepiped_sub_parallelepiped,
        neg_vadd_parallelepiped_eq_self_iff.1 hsym]
    exact MulAction.injective₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) hhalf
  · intro h
    exact ⟨-(1 / 2 : ℝ) • ∑ i, v i, by rw [h, half_smul_parallelepiped_sub_parallelepiped]⟩

end TauCeti
