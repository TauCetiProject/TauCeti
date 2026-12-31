/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Topology

/-!
# Convex subsets of compact convex sets with small complement

Let `K` be a nonempty compact convex set in a Hausdorff locally convex real space, and let `p` be a
lower semicontinuous seminorm on the space, not assumed continuous. If `K` is separable for `p`,
then for every `ε > 0` there is a compact convex proper subset `C` of `K` whose complement
`K \ C` has `p`-diameter less than `ε`
(`IsCompact.exists_isCompact_convex_ssubset_forall_seminorm_sub_lt`).

The main example is a weakly compact convex set in a normed space, with the weak topology and `p`
the norm: a norm-separable weakly compact convex set can be cut by a closed convex set so that what
is left over is nonempty and of small norm diameter. This is the geometric part of Namioka and
Asplund's proof of the Ryll-Nardzewski fixed-point theorem.

The proof applies the Baire category theorem to the closure of the extreme points of `K`, which is
covered by countably many small `p`-balls. One of the balls contains a nonempty relatively open
part of this closure. By Milman's converse to the Krein–Milman theorem, the rest of the closure has
a closed convex hull `K₁` that is not all of `K`, and one takes `C = r • K₁ + (1 - r) • K` for a
small `r > 0`.

A lower semicontinuous seminorm is bounded on every compact convex set
(`Seminorm.bddAbove_image_of_isCompact_of_convex`), again by the Baire category theorem.

## References

* I. Namioka and E. Asplund, *A geometric proof of Ryll-Nardzewski's fixed point theorem*,
  Bull. Amer. Math. Soc. 73 (1967), 443–445.
-/

public section

open Filter Set Topology
open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {K : Set E}

/-- A lower semicontinuous seminorm on a real topological vector space is bounded on every compact
convex set. The seminorm need not be continuous: the norm of a normed space is lower
semicontinuous for the weak topology, and there the statement says that weakly compact convex sets
are bounded. -/
theorem Seminorm.bddAbove_image_of_isCompact_of_convex {p : Seminorm ℝ E}
    (hp : LowerSemicontinuous p) (hK : IsCompact K) (hKc : Convex ℝ K) : BddAbove (p '' K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have := hne.to_subtype
  -- By Baire, `p` is bounded by some `n` on a nonempty relatively open subset of `K`.
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun n : ℕ ↦ {x : K | p x ≤ n})
    (fun n ↦ (hp.isClosed_preimage (n : ℝ)).preimage continuous_subtypeVal)
    (eq_univ_of_forall fun x ↦ mem_iUnion.2 (exists_nat_ge (p x)))
  -- By compactness, moving a fixed proportion `t > 0` of the way from `x₀` to any point of `K`
  -- stays in this subset.
  let m (z : unitInterval × K) : K :=
    ⟨(1 - (z.1 : ℝ)) • (x₀ : E) + (z.1 : ℝ) • (z.2 : E),
      hKc x₀.property z.2.property (sub_nonneg.2 z.1.property.2) z.1.property.1 (by ring)⟩
  have hm : Continuous m := by fun_prop
  have hev : ∀ᶠ t : unitInterval in 𝓝 0, ∀ y ∈ (univ : Set K), p (m (t, y)) ≤ n := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have hy : m (0, y) = x₀ := Subtype.ext (by simp [m])
    exact hm.continuousAt.eventually (hy ▸ mem_interior_iff_mem_nhds.1 hx₀)
  have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  obtain ⟨t, ht, ht₀⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have ht₀ : (0 : ℝ) < t := ht₀
  refine ⟨(n + p x₀) / t, forall_mem_image.2 fun y hy ↦ (le_div_iff₀ ht₀).2 ?_⟩
  calc p y * t = p ((t : ℝ) • y) := by rw [map_smul_eq_mul, Real.norm_of_nonneg ht₀.le, mul_comm]
    _ = p (m (t, ⟨y, hy⟩) - (1 - (t : ℝ)) • (x₀ : E)) := by simp [m]
    _ ≤ p (m (t, ⟨y, hy⟩)) + (1 - t) * p x₀ := by
      refine (map_sub_le_add p _ _).trans_eq ?_
      rw [map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 t.property.2)]
    _ ≤ n + p x₀ :=
      add_le_add (ht ⟨y, hy⟩ trivial)
        (mul_le_of_le_one_left (apply_nonneg p _) (by simp [t.property.1]))

omit [ContinuousSMul ℝ E] in
/-- Closed balls of a lower semicontinuous seminorm are closed. -/
private theorem isClosed_seminormClosedBall {p : Seminorm ℝ E} (hp : LowerSemicontinuous p) (a : E)
    (δ : ℝ) : IsClosed (p.closedBall a δ) :=
  (hp.isClosed_preimage δ).preimage (continuous_sub_right a)

omit [ContinuousSMul ℝ E] in
/-- The Baire category step: a nonempty compact set covered by countably many closed `p`-balls of
radius `δ` has a nonempty relatively open subset contained in one ball of radius `δ`. -/
private theorem exists_isOpen_inter_subset_closedBall {p : Seminorm ℝ E}
    (hp : LowerSemicontinuous p) {P A : Set E} (hP : IsCompact P) (hne : P.Nonempty)
    (hA : A.Countable) {δ : ℝ} (hPA : P ⊆ ⋃ a ∈ A, p.closedBall a δ) :
    ∃ (a : E) (W : Set E), IsOpen W ∧ (P ∩ W).Nonempty ∧ P ∩ W ⊆ p.closedBall a δ := by
  have := hA.to_subtype
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have := hne.to_subtype
  obtain ⟨a, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun a : A ↦ ((↑) : P → E) ⁻¹' p.closedBall a δ)
    (fun a ↦ (isClosed_seminormClosedBall hp a δ).preimage continuous_subtypeVal)
    (eq_univ_of_forall fun x ↦ by simpa using hPA x.property)
  obtain ⟨U, hUa, hU, hxU⟩ := mem_interior.1 hx
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  exact ⟨a, W, hW, ⟨x, x.property, hxU⟩, fun y hy ↦ hUa (a := ⟨y, hy.1⟩) hy.2⟩

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- Two points at `p`-distance less than `ε / 2` from `a` are at `p`-distance less than `ε`. -/
private theorem seminorm_sub_lt_of_sub_lt_half {p : Seminorm ℝ E} {a x y : E} {ε : ℝ}
    (hx : p (x - a) < ε / 2) (hy : p (y - a) < ε / 2) : p (x - y) < ε := by
  have h := map_sub_le_add p (x - a) (y - a)
  rw [sub_sub_sub_cancel_right] at h
  linarith

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- A convex combination of `x₁ ∈ K₁ ⊆ K` and `x₂ ∈ K` with weight at least `r` on `x₁` lies in
`r • K₁ + (1 - r) • K`. -/
private theorem smul_add_smul_mem_smul_add_smul {K₁ : Set E} (hKc : Convex ℝ K) (hK₁K : K₁ ⊆ K)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ K₁) (hx₂ : x₂ ∈ K) {r α β : ℝ} (hr₁ : r < 1) (hrα : r ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) : α • x₁ + β • x₂ ∈ r • K₁ + (1 - r) • K := by
  have h1r := sub_pos.2 hr₁
  refine ⟨r • x₁, smul_mem_smul_set hx₁, (1 - r) • (((α - r) / (1 - r)) • x₁ +
    (β / (1 - r)) • x₂), smul_mem_smul_set (hKc (hK₁K hx₁) hx₂
      (div_nonneg (sub_nonneg.2 hrα) h1r.le) (div_nonneg hβ h1r.le) ?_), ?_⟩
  · rw [← add_div, div_eq_one_iff_eq h1r.ne']
    linarith
  · match_scalars <;> field_simp
    ring

/-- The geometric step: suppose `K` is covered by the segments from a compact convex set `K₁` to a
subset `K₂` of a `p`-ball of radius `ε / 4`, and that some extreme point of `K` is not in `K₁`.
Then `C = r • K₁ + (1 - r) • K` works for small `r > 0`: it misses that extreme point, and points of
`K \ C` are close to `K₂`. -/
private theorem exists_ssubset_of_subset_convexJoin {K₁ K₂ : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hK₁ : IsCompact K₁) (hK₁c : Convex ℝ K₁) (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K)
    (hjoin : K ⊆ convexJoin ℝ K₁ K₂) (hext : ¬ K.extremePoints ℝ ⊆ K₁)
    {p : Seminorm ℝ E} (hb : BddAbove (p '' K)) {a : E} {ε : ℝ} (hε : 0 < ε)
    (hK₂a : K₂ ⊆ p.closedBall a (ε / 4)) :
    ∃ C ⊂ K, IsCompact C ∧ Convex ℝ C ∧ ∀ x ∈ K \ C, ∀ y ∈ K \ C, p (x - y) < ε := by
  obtain ⟨z, hz, hzK₁⟩ := not_subset.1 hext
  obtain ⟨B, hB⟩ := hb
  replace hB (x : E) (hx : x ∈ K) : p x ≤ B := hB (mem_image_of_mem p hx)
  have hB₀ : 0 ≤ B := (apply_nonneg p z).trans (hB z hz.1)
  obtain ⟨r, hr₀, hr₁, hrB⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r * (2 * B) < ε / 4 := by
    refine ⟨min (1 / 2) (ε / (8 * (B + 1))), by positivity, by simp; norm_num, ?_⟩
    calc _ ≤ ε / (8 * (B + 1)) * (2 * B) := by gcongr; exact min_le_right _ _
      _ < ε / 4 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have hCK : r • K₁ + (1 - r) • K ⊆ K := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    exact hKc (hK₁K hx) hw hr₀.le (sub_pos.2 hr₁).le (by ring)
  refine ⟨r • K₁ + (1 - r) • K, ⟨hCK, fun h ↦ ?_⟩, (hK₁.smul r).add (hK.smul (1 - r)),
    (hK₁c.smul r).add (hKc.smul (1 - r)), ?_⟩
  · -- An extreme point of `K` in `r • K₁ + (1 - r) • K` belongs to `K₁`.
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨w, hw, rfl⟩, hxw⟩ := h hz.1
    have hxz := hz.2 (hK₁K hx) hw ⟨r, 1 - r, hr₀, sub_pos.2 hr₁, by ring, hxw⟩
    exact hzK₁ (hxz ▸ hx)
  · -- A point `α • x₁ + β • x₂` of `K` outside `C` has `α < r`, so it is close to `x₂ ∈ K₂`.
    have hclose (x : E) (hx : x ∈ K \ (r • K₁ + (1 - r) • K)) : p (x - a) < ε / 2 := by
      obtain ⟨x₁, hx₁, x₂, hx₂, α, β, hα, hβ, hαβ, rfl⟩ := mem_convexJoin.1 (hjoin hx.1)
      have hαr : α < r := by
        by_contra! hrα
        exact hx.2 (smul_add_smul_mem_smul_add_smul hKc hK₁K hx₁ (hK₂K hx₂) hr₁ hrα hβ hαβ)
      have hx₂a : p (x₂ - a) ≤ ε / 4 := (p.mem_closedBall).1 (hK₂a hx₂)
      calc p (α • x₁ + β • x₂ - a) = p (α • (x₁ - x₂) + (x₂ - a)) := by
            rw [← eq_sub_iff_add_eq'] at hαβ
            subst hαβ
            congr 1
            module
        _ ≤ α * p (x₁ - x₂) + p (x₂ - a) := by
            refine (map_add_le_add p _ _).trans_eq ?_
            rw [map_smul_eq_mul, Real.norm_of_nonneg hα]
        _ ≤ r * (2 * B) + ε / 4 := by
            gcongr
            linarith [map_sub_le_add p x₁ x₂, hB x₁ (hK₁K hx₁), hB x₂ (hK₂K hx₂)]
        _ < ε / 2 := by linarith
    exact fun x hx y hy ↦ seminorm_sub_lt_of_sub_lt_half (hclose x hx) (hclose y hy)

/-- **The Namioka–Asplund lemma.** Let `K` be a nonempty compact convex set in a Hausdorff locally
convex real space, and `p` a lower semicontinuous seminorm for which `K` is separable: for every
`δ > 0`, countably many closed `p`-balls of radius `δ` cover `K`. Then for every `ε > 0` there is a
compact convex proper subset `C` of `K` such that any two points of `K \ C` are at `p`-distance less
than `ε`. -/
theorem IsCompact.exists_isCompact_convex_ssubset_forall_seminorm_sub_lt [T2Space E]
    [LocallyConvexSpace ℝ E] (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty)
    {p : Seminorm ℝ E} (hp : LowerSemicontinuous p)
    (hsep : ∀ δ > 0, ∃ A : Set E, A.Countable ∧ K ⊆ ⋃ a ∈ A, p.closedBall a δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ⊂ K, IsCompact C ∧ Convex ℝ C ∧ ∀ x ∈ K \ C, ∀ y ∈ K \ C, p (x - y) < ε := by
  -- `P` is the closure of the extreme points of `K`. By Baire, a nonempty relatively open part
  -- `P ∩ W` of it lies in a closed ball of radius `ε / 4`.
  set P := closure (K.extremePoints ℝ)
  have hPK : P ⊆ K := closure_minimal extremePoints_subset hK.isClosed
  obtain ⟨A, hA, hKA⟩ := hsep (ε / 4) (by positivity)
  obtain ⟨a, W, hW, hPW, hWa⟩ := exists_isOpen_inter_subset_closedBall hp
    (hK.of_isClosed_subset isClosed_closure hPK)
    ((hK.extremePoints_nonempty hne).mono subset_closure) hA (hPK.trans hKA)
  -- `K₁` and `K₂` are the closed convex hulls of `P \ W` and `P ∩ W`.
  have hhull {S : Set E} (hS : S ⊆ P) : closure (convexHull ℝ S) ⊆ K :=
    closure_minimal (convexHull_min (hS.trans hPK) hKc) hK.isClosed
  have hconv (S : Set E) : Convex ℝ (closure (convexHull ℝ S)) := (convex_convexHull ℝ S).closure
  have hcomp {S : Set E} (hS : S ⊆ P) := hK.of_isClosed_subset isClosed_closure (hhull hS)
  have hsub (S : Set E) : S ⊆ closure (convexHull ℝ S) :=
    (subset_convexHull ℝ S).trans subset_closure
  have hK₂a : closure (convexHull ℝ (P ∩ W)) ⊆ p.closedBall a (ε / 4) :=
    closure_minimal (convexHull_min hWa (p.convex_closedBall _ _))
      (isClosed_seminormClosedBall hp _ _)
  -- A closed convex set containing `P` contains `K`, by the Krein–Milman theorem.
  have hKM {D : Set E} (hD : IsClosed D) (hDc : Convex ℝ D) (hPD : K.extremePoints ℝ ⊆ D) :
      K ⊆ D := by
    rw [← closure_convexHull_extremePoints hK hKc]
    exact closure_minimal (convexHull_min hPD hDc) hD
  rcases (P \ W).eq_empty_or_nonempty with hempty | hPWne
  · -- If `P ⊆ W`, then `K = K₂` has small diameter and `C = ∅` works.
    refine ⟨∅, hne.empty_ssubset, isCompact_empty, convex_empty, fun x hx y hy ↦ ?_⟩
    have hKa : K ⊆ p.closedBall a (ε / 4) := (hKM isClosed_closure (hconv _) (subset_closure.trans
      ((subset_inter subset_rfl (sdiff_eq_empty.1 hempty)).trans (hsub _)))).trans hK₂a
    exact seminorm_sub_lt_of_sub_lt_half (((p.mem_closedBall).1 (hKa hx.1)).trans_lt (by linarith))
      (((p.mem_closedBall).1 (hKa hy.1)).trans_lt (by linarith))
  refine exists_ssubset_of_subset_convexJoin (K₁ := closure (convexHull ℝ (P \ W))) hK hKc
    (hcomp sdiff_subset) (hconv _)
    (hhull sdiff_subset) (hhull inter_subset_left) ?_ ?_
    (Seminorm.bddAbove_image_of_isCompact_of_convex hp hK hKc) hε hK₂a
  · refine hKM ((hcomp sdiff_subset).convexJoin (hcomp inter_subset_left)).isClosed
      ((hconv _).convexJoin (hconv _)) (subset_closure.trans fun x hx ↦ ?_)
    by_cases hxW : x ∈ W
    · exact subset_convexJoin_right (hPWne.mono (hsub _)) (hsub _ ⟨hx, hxW⟩)
    · exact subset_convexJoin_left (hPW.mono (hsub _)) (hsub _ ⟨hx, hxW⟩)
  · -- Otherwise `K` is the closed convex hull of `P \ W`, and Milman's converse puts all its
    -- extreme points in the closed set `P \ W`.
    intro h
    have hext := TauCeti.extremePoints_closure_convexHull_subset_closure (F := P \ W)
      (hcomp sdiff_subset)
    rw [(hhull sdiff_subset).antisymm (hKM isClosed_closure (hconv _) h),
      (isClosed_closure.sdiff hW).closure_eq] at hext
    obtain ⟨x, hxP, hxW⟩ := hPW
    exact (closure_minimal hext (isClosed_closure.sdiff hW) hxP).2 hxW
