/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.AsymptoticCone
public import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import TauCeti.Topology.Frontier

/-!
# Recession cones of sets

The recession cone consists of vectors preserving a set under every nonnegative
translation. This definition gives the whole space for the empty set. For a
nonempty set defined by affine inequalities, its recession cone is given by the
corresponding homogeneous inequalities on their linear parts, over any ordered field.

The nonempty assumption matters for homogenization: the closed cone generated
by an empty height-one slice is the zero cone, whereas the recession cone of
the empty set is the whole space by its universal definition.

## Main results

* `Set.recessionCone_preimage_const_add` and `Set.recessionCone_vadd`: translation invariance.
* `AffineEquiv.recessionCone_image`: transport by the linear part of an affine equivalence.
* `PointedCone.recessionCone_coe`: the recession cone of a pointed cone is itself.
* `PointedCone.mem_iff_forall_linear_nonpos`: a cone cut out by affine inequalities is cut out by
  their linear parts.
* `Convex.mem_recessionCone_iff_forall_add_mem`: for a convex set, preservation under the single
  translation by `v` is enough.
* `Set.isClosed_recessionCone`: closed sets have closed recession cones.
* `Convex.mem_recessionCone_iff_of_mem`: for a closed convex set, one ray in the direction `v` is
  enough.
* `Convex.recessionCone_eq_asymptoticCone`: agreement with asymptotic directions for
  nonempty closed convex sets.
* `Convex.salient_recessionCone_iff`: the recession cone of a nonempty closed convex set is salient
  exactly when the set contains no line.
* `Set.salient_recessionCone_of_extremePoints_nonempty`: a set with an extreme point has a salient
  recession cone.
* `Bornology.IsVonNBounded.recessionCone_eq_bot`: a nonempty von Neumann bounded set has zero
  recession cone.
* `TauCeti.mem_asymptoticCone_of_frequently_add_smul_mem`: a set that meets the translates
  `K + t • v` of a bounded set `K` for arbitrarily large `t` has the asymptotic direction `v`.
* `Convex.isOpen_inter_convexHull_frontier`: the part of an open convex set lying in the convex
  hull of its frontier is open.
* `AffineMap.eventually_mem_atBot_iff`: the backward-ray eventual-membership criterion.

Adapted from `Mei/Geometry/Convex/Recession.lean` at Mei commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f`.
-/

public section

open scoped Pointwise

namespace Set

section Algebra

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V]

/-- The directions preserving `P` under all nonnegative translations.
This forms a pointed cone even when the original set is neither convex nor closed. -/
def recessionCone (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {V : Type*} [AddCommMonoid V] [Module R V] (P : Set V) : PointedCone R V where
  carrier := {v | ∀ x ∈ P, ∀ t : R, 0 ≤ t → x + t • v ∈ P}
  zero_mem' := by
    intro x hx t _
    simpa using hx
  add_mem' := by
    intro u v hu hv x hx t ht
    have h := hv (x + t • u) (hu x hx t ht) t ht
    simpa only [smul_add, add_assoc] using h
  smul_mem' := by
    intro c v hv x hx t ht
    -- Cone scalars act through their underlying nonnegative scalars.
    simp only [← Nonneg.coe_smul]
    rw [smul_smul]
    exact hv x hx (t * (c : R)) (mul_nonneg ht c.val_nonneg)

/-- Membership is precisely preservation of all nonnegative rays based in the set. -/
@[simp]
theorem mem_recessionCone {P : Set V} {v : V} :
    v ∈ recessionCone R P ↔ ∀ x ∈ P, ∀ t : R, 0 ≤ t → x + t • v ∈ P := (Iff.rfl)

/-- The recession cone of a preimage under a surjective linear map is the preimage
of the recession cone. -/
theorem recessionCone_preimage {W : Type*} [AddCommMonoid W] [Module R W]
    {f : V →ₗ[R] W} (hf : Function.Surjective f) (P : Set W) :
    recessionCone R (f ⁻¹' P) = (recessionCone R P).comap f := by
  ext v
  rw [PointedCone.mem_comap, mem_recessionCone, mem_recessionCone]
  simp only [mem_preimage, map_add, map_smul]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := hf y
    exact h x
  · exact fun h x ↦ h (f x)

/-- The recession cone of the empty set is the whole space, by vacuity. -/
@[simp]
theorem recessionCone_empty : recessionCone R (∅ : Set V) = ⊤ := by
  ext v
  simp [mem_recessionCone]

/-- Every vector preserves the whole ambient space. -/
@[simp]
theorem recessionCone_univ : recessionCone R (Set.univ : Set V) = ⊤ := by
  ext v
  simp [mem_recessionCone]

end Algebra

section Translation

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup V] [Module R V]

/-- Translating a set does not change its recession directions. No convexity,
closedness or nonemptiness assumption is required. -/
@[simp]
theorem recessionCone_preimage_const_add (P : Set V) (a : V) :
    recessionCone R ((fun x => a + x) ⁻¹' P) = recessionCone R P := by
  ext v
  simp only [mem_recessionCone, mem_preimage]
  constructor
  · intro hv x hx t ht
    have he := hv (-a + x) (by simpa using hx) t ht
    simpa [add_assoc] using he
  · intro hv x hx t ht
    simpa only [add_assoc] using hv (a + x) hx t ht

/-- Translating a set leaves its recession cone unchanged. -/
@[simp]
theorem recessionCone_vadd (a : V) (P : Set V) :
    recessionCone R (a +ᵥ P) = recessionCone R P := by
  have he : a +ᵥ P = (fun x => -a + x) ⁻¹' P := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [he, recessionCone_preimage_const_add]

end Translation

section Inequalities

variable {R V ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]

/-- For a nonempty set defined by affine inequalities, recession membership is equivalent
to the homogeneous inequalities. The index family may be infinite. -/
theorem mem_recessionCone_setOf_forall_iff {g : ι → (V →ᵃ[R] R)}
    (hP : {x : V | ∀ i, g i x ≤ 0}.Nonempty) {v : V} :
    v ∈ recessionCone R {x : V | ∀ i, g i x ≤ 0} ↔ ∀ i, (g i).linear v ≤ 0 := by
  constructor
  · intro hv i
    obtain ⟨x, hx⟩ := hP
    by_contra hi
    have hpos : 0 < (g i).linear v := lt_of_not_ge hi
    let t := (1 - g i x) / (g i).linear v
    have ht : 0 ≤ t := div_nonneg (by linarith [hx i]) hpos.le
    have hle := (hv x hx t ht) i
    rw [(g i).map_add_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hle
    linarith
  · intro hv x hx t ht i
    rw [(g i).map_add_smul, smul_eq_mul]
    exact add_nonpos (hx i) (mul_nonpos_of_nonneg_of_nonpos ht (hv i))

/-- The exact recession carrier of a nonempty affine-inequality presentation. -/
theorem recessionCone_setOf_forall_eq (g : ι → (V →ᵃ[R] R))
    (hP : {x : V | ∀ i, g i x ≤ 0}.Nonempty) :
    (recessionCone R {x : V | ∀ i, g i x ≤ 0} : Set V) =
      {v : V | ∀ i, (g i).linear v ≤ 0} := by
  ext v
  exact mem_recessionCone_setOf_forall_iff hP

end Inequalities

section ExtremePoints

variable {R V : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]

/-- The recession cone of a set with an extreme point is salient. No convexity, closedness or
topology is needed. -/
theorem salient_recessionCone_of_extremePoints_nonempty {P : Set V}
    (h : (P.extremePoints R).Nonempty) :
    (recessionCone R P : ConvexCone R V).Salient := by
  obtain ⟨p, hp⟩ := h
  intro v hv hv0 hnv
  -- `p` is the midpoint of `p + v` and `p - v`
  have hmem (w : V) (hw : w ∈ recessionCone R P) : p + w ∈ P := by
    simpa using mem_recessionCone.1 hw p hp.1 1 zero_le_one
  exact hv0 (add_eq_left.1 (hp.2 (hmem v hv) (hmem (-v) hnv)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩))

end ExtremePoints

section Archimedean

variable {R V : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup V] [Module R V]

/-- A vector is a recession direction of a convex set as soon as the translation by that vector
preserves the set. No closedness assumption is needed. -/
theorem _root_.Convex.mem_recessionCone_iff_forall_add_mem {P : Set V} (hP : Convex R P) {v : V} :
    v ∈ recessionCone R P ↔ ∀ x ∈ P, x + v ∈ P := by
  refine ⟨fun h x hx ↦ by simpa using mem_recessionCone.1 h x hx 1 zero_le_one, fun h ↦ ?_⟩
  refine mem_recessionCone.2 fun x hx t ht ↦ ?_
  have hn (n : ℕ) : x + (n : R) • v ∈ P := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [add_smul, ← add_assoc] using h _ ih
  -- The point `x + t • v` lies on the segment from `x` to `x + n • v` for a natural `n > t`.
  obtain ⟨n, hn'⟩ := exists_nat_gt t
  have hn₀ : (0 : R) < n := ht.trans_lt hn'
  have h' := hP.add_smul_mem hx (hn n) ⟨div_nonneg ht hn₀.le, (div_le_one hn₀).2 hn'.le⟩
  rwa [smul_smul, div_mul_cancel₀ t hn₀.ne'] at h'

end Archimedean

section Topology

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousConstSMul R V]

/-- The recession cone of a closed set is closed. No convexity or nonemptiness is needed. -/
theorem isClosed_recessionCone {P : Set V} (hP : IsClosed P) :
    IsClosed (recessionCone R P : Set V) := by
  have he : (recessionCone R P : Set V) =
      ⋂ x : P, ⋂ t : {t : R // 0 ≤ t}, (fun v : V => (x : V) + (t : R) • v) ⁻¹' P := by
    ext v
    simp only [SetLike.mem_coe, mem_recessionCone, Set.mem_iInter, Set.mem_preimage,
      Subtype.forall]
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun t =>
    hP.preimage (continuous_const.add (continuous_id.const_smul (t : R)))

end Topology

section VonNBounded

open Filter Topology

/-- The recession cone of a nonempty von Neumann bounded set in a real Hausdorff module with
continuous translations is zero. -/
theorem _root_.Bornology.IsVonNBounded.recessionCone_eq_bot {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousConstVAdd V V] [T2Space V]
    {P : Set V} (hb : Bornology.IsVonNBounded ℝ P) (hne : P.Nonempty) :
    recessionCone ℝ P = ⊥ := by
  obtain ⟨x, hx⟩ := hne
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  -- Boundedness makes both scaled points tend to zero. Translating the scaled base point
  -- by v gives a second limit for the scaled ray.
  have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ • (x + t • v)) atTop (𝓝 0) :=
    hb.smul_tendsto_zero ((eventually_ge_atTop 0).mono (mem_recessionCone.1 hv x hx))
      tendsto_inv_atTop_zero
  have hx0 : Tendsto (fun t : ℝ ↦ t⁻¹ • x) atTop (𝓝 0) :=
    hb.smul_tendsto_zero (.of_forall fun _ ↦ hx) tendsto_inv_atTop_zero
  have h1 : Tendsto (fun t : ℝ ↦ v +ᵥ t⁻¹ • x) atTop (𝓝 v) := by
    simpa only [vadd_eq_add, add_zero] using hx0.const_vadd v
  refine tendsto_nhds_unique (h1.congr' ?_) h0
  filter_upwards [eventually_ne_atTop 0] with t ht
  rw [smul_add, inv_smul_smul₀ ht, vadd_eq_add, add_comm]

end VonNBounded

section Asymptotic

open Filter Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- If a set contains, along some `t i → ∞`, points `y + t i • v` with `y` in a fixed bounded set
frequently often, then `v` is an asymptotic direction of the set. -/
theorem _root_.TauCeti.mem_asymptoticCone_of_frequently_add_smul_mem {ι : Type*} {l : Filter ι}
    {t : ι → ℝ} (ht : Tendsto t l atTop) {P K : Set V} (hK : Bornology.IsVonNBounded ℝ K) {v : V}
    (h : ∃ᶠ i in l, ∃ y ∈ K, y + t i • v ∈ P) : v ∈ asymptoticCone ℝ P := by
  obtain ⟨-, y₀, hy₀, -⟩ := h.exists
  have hy (i : ι) : ∃ y ∈ K, (∃ y ∈ K, y + t i • v ∈ P) → y + t i • v ∈ P := by
    by_cases hi : ∃ y ∈ K, y + t i • v ∈ P
    · obtain ⟨y, hyK, hyP⟩ := hi
      exact ⟨y, hyK, fun _ ↦ hyP⟩
    · exact ⟨y₀, hy₀, fun hi' ↦ (hi hi').elim⟩
  choose y hyK hyP using hy
  -- The points are `t i • (v + (t i)⁻¹ • y i)`, and `(t i)⁻¹ • y i → 0`.
  have hlim : Tendsto (fun i ↦ v + (t i)⁻¹ • y i) l (𝓝 v) := by
    simpa using tendsto_const_nhds.add
      (hK.smul_tendsto_zero (.of_forall hyK) ht.inv_tendsto_atTop)
  rw [mem_asymptoticCone_iff]
  refine (ht.atTop_smul_nhds_tendsto_asymptoticNhds hlim).frequently ?_
  refine (h.and_eventually (ht.eventually_ne_atTop 0)).mono fun i hi ↦ ?_
  rw [smul_add, smul_inv_smul₀ hi.2, add_comm]
  exact hyP i hi.1

/-- The direction of a ray contained in a set is an asymptotic direction of the set. -/
theorem _root_.TauCeti.mem_asymptoticCone_of_forall_add_smul_mem {P : Set V} {p v : V}
    (h : ∀ t : ℝ, 0 ≤ t → p + t • v ∈ P) : v ∈ asymptoticCone ℝ P :=
  TauCeti.mem_asymptoticCone_of_frequently_add_smul_mem tendsto_id
    (Bornology.isVonNBounded_singleton p)
    ((eventually_ge_atTop 0).mono fun t ht ↦ ⟨p, rfl, h t ht⟩).frequently

/-- For a nonempty closed convex set, recession and asymptotic directions coincide. -/
theorem _root_.Convex.recessionCone_eq_asymptoticCone {P : Set V}
    (hconvex : Convex ℝ P) (hclosed : IsClosed P) (hne : P.Nonempty) :
    (recessionCone ℝ P : Set V) = asymptoticCone ℝ P := by
  ext v
  constructor
  · intro hv
    obtain ⟨p, hp⟩ := hne
    exact TauCeti.mem_asymptoticCone_of_forall_add_smul_mem (mem_recessionCone.mp hv p hp)
  · intro hv
    rw [SetLike.mem_coe, mem_recessionCone]
    intro p hp t ht
    simpa [vadd_eq_add, add_comm] using
      hconvex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hclosed ht hv hp

/-- A vector is a recession direction of a closed convex set as soon as the set contains one ray in
the direction of that vector. -/
theorem _root_.Convex.mem_recessionCone_iff_of_mem {P : Set V} (hconvex : Convex ℝ P)
    (hclosed : IsClosed P) {p v : V} (hp : p ∈ P) :
    v ∈ recessionCone ℝ P ↔ ∀ t : ℝ, 0 ≤ t → p + t • v ∈ P := by
  refine ⟨fun h ↦ mem_recessionCone.1 h p hp, fun h ↦ ?_⟩
  rw [← SetLike.mem_coe, hconvex.recessionCone_eq_asymptoticCone hclosed ⟨p, hp⟩]
  exact TauCeti.mem_asymptoticCone_of_forall_add_smul_mem h

/-- The recession cone of a nonempty closed convex set is salient if and only if the set contains no
line. -/
theorem _root_.Convex.salient_recessionCone_iff {P : Set V} (hconvex : Convex ℝ P)
    (hclosed : IsClosed P) (hne : P.Nonempty) :
    (recessionCone ℝ P : ConvexCone ℝ V).Salient ↔
      ∀ x v : V, (∀ t : ℝ, x + t • v ∈ P) → v = 0 := by
  constructor
  · intro h x v hv
    have hmem (w : V) := hconvex.mem_recessionCone_iff_of_mem hclosed (v := w)
      (show x ∈ P by simpa using hv 0)
    by_contra hv0
    exact h v ((hmem v).2 fun t _ ↦ hv t) hv0 ((hmem (-v)).2 fun t _ ↦ by simpa using hv (-t))
  · intro h v hv hv0 hnv
    obtain ⟨x, hx⟩ := hne
    refine hv0 (h x v fun t ↦ ?_)
    rcases le_total 0 t with ht | ht
    · exact mem_recessionCone.1 hv x hx t ht
    · simpa using mem_recessionCone.1 hnv x hx (-t) (neg_nonneg.2 ht)

/-- **The part of an open convex set in the convex hull of its frontier is open**: if `s` is an open
convex set in a real topological vector space, then `s ∩ convexHull ℝ (frontier s)` is open. -/
theorem _root_.Convex.isOpen_inter_convexHull_frontier {s : Set V} (hs : Convex ℝ s)
    (hso : IsOpen s) : IsOpen (s ∩ convexHull ℝ (frontier s)) := by
  classical
  -- Write `x` in the intersection as a convex combination of frontier points `ξ j`, the weight of
  -- `ξ i` being positive, and suppose that some `z ∈ s` near `x` is outside the hull.
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hxP⟩ => ?_
  obtain ⟨ι, _, w, ξ, hw, hw1, hξ, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hxP
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  replace hi := (hw i).lt_of_ne' hi
  set x := ∑ i, w i • ξ i
  have hcont : Tendsto (fun z => z + (w i)⁻¹ • (x - z)) (𝓝 x) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hso.mem_nhds hx, hcont (hso.mem_nhds hx)] with z hz hy
  refine ⟨hz, by_contra fun hzP => ?_⟩
  -- The ray from `z` away from `ξ j` never leaves `s`, since otherwise `z` would lie between two
  -- frontier points; so `z - ξ j` is a recession direction of `s`.
  have hrec (j : ι) : z - ξ j ∈ recessionCone ℝ s := by
    have hray (t : ℝ) (ht : 0 ≤ t) : z + t • (z - ξ j) ∈ s := by
      by_contra hout
      obtain ⟨η, hη, hηf⟩ := (convex_segment (𝕜 := ℝ) z (z + t • (z - ξ j))).isPreconnected
        |>.inter_frontier_nonempty ⟨z, left_mem_segment ℝ _ _, hz⟩
          ⟨_, right_mem_segment ℝ _ _, hout⟩
      rw [segment_eq_image'] at hη
      obtain ⟨r, hr, rfl⟩ := hη
      have hr0 : 0 ≤ r * t := mul_nonneg hr.1 ht
      refine hzP ((convex_convexHull ℝ (frontier s)).segment_subset
        (subset_convexHull ℝ _ (hξ j)) (subset_convexHull ℝ _ hηf)
        ⟨r * t / (1 + r * t), 1 / (1 + r * t), by positivity, by positivity,
          by field_simp; ring, ?_⟩)
      simp only [add_sub_cancel_left]
      match_scalars <;> field_simp
      ring
    refine mem_recessionCone.2 fun p hp t ht => ?_
    simpa [vadd_eq_add, add_comm] using hs.smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone ht
      (hso.mem_nhds hp) (TauCeti.mem_asymptoticCone_of_forall_add_smul_mem hray)
  -- Then `ξ i` is the sum of a point of `s` near `x` and of a recession direction, so it is in `s`.
  have hsum : ∑ j ∈ Finset.univ.erase i, w j • (z - ξ j) ∈ recessionCone ℝ s :=
    _root_.sum_mem fun j _ => (recessionCone ℝ s).smul_mem (hw j) (hrec j)
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, w j • (z - ξ j) = z - x - w i • (z - ξ i) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, x]
  have h := mem_recessionCone.1 hsum _ hy (w i)⁻¹ (inv_nonneg.2 hi.le)
  rw [hsum_eq, smul_sub _ (z - x), inv_smul_smul₀ hi.ne'] at h
  exact (hso.frontier_eq ▸ hξ i).2 (by convert h using 1; module)

end Asymptotic

end Set

namespace AffineEquiv

variable {R V W : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- An affine equivalence transports recession directions by its linear part.
No convexity, closedness or nonemptiness assumption is needed. -/
theorem linear_mem_recessionCone_image (e : V ≃ᵃ[R] W) (P : Set V) (v : V) :
    e.linear v ∈ Set.recessionCone R (e '' P) ↔ v ∈ Set.recessionCone R P := by
  have he (x : V) (t : R) : e (x + t • v) = e x + t • e.linear v :=
    e.toAffineMap.map_add_smul x t v
  constructor
  · intro hv x hx t ht
    apply e.injective.mem_set_image.mp
    rw [he]
    exact hv (e x) ⟨x, hx, rfl⟩ t ht
  · intro hv y hy t ht
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← he]
    exact ⟨x + t • v, hv x hx t ht, rfl⟩

/-- An affine equivalence maps the recession cone by its linear part. -/
theorem recessionCone_image (e : V ≃ᵃ[R] W) (P : Set V) :
    Set.recessionCone R (e '' P) = (Set.recessionCone R P).map e.linear.toLinearMap := by
  ext w
  obtain ⟨v, rfl⟩ := e.linear.surjective w
  rw [e.linear_mem_recessionCone_image, PointedCone.mem_map]
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨u, hu, he⟩
    exact e.linear.injective he ▸ hu

end AffineEquiv

namespace PointedCone

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V]

/-- The recession cone of the carrier of a pointed cone is the cone itself. -/
@[simp]
theorem recessionCone_coe (C : PointedCone R V) : Set.recessionCone R (C : Set V) = C := by
  ext v
  rw [Set.mem_recessionCone]
  constructor
  · intro hv
    simpa using hv 0 C.zero_mem 1 zero_le_one
  · intro hv x hx t ht
    exact C.add_mem hx (PointedCone.smul_mem C ht hv)

end PointedCone

namespace PointedCone

variable {R V : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup V]
  [Module R V] {C : PointedCone R V}

/-- A pointed cone over an ordered field cut out by affine inequalities is already cut out by
their linear parts. -/
theorem mem_iff_forall_linear_nonpos {ι : Type*} (g : ι → (V →ᵃ[R] R))
    (hC : (C : Set V) = {x | ∀ j, g j x ≤ 0}) (x : V) : x ∈ C ↔ ∀ j, (g j).linear x ≤ 0 := by
  have hne : {x : V | ∀ j, g j x ≤ 0}.Nonempty := ⟨0, hC ▸ C.zero_mem⟩
  have hmem := Set.mem_recessionCone_setOf_forall_iff hne (v := x)
  rwa [← hC, recessionCone_coe] at hmem

end PointedCone

namespace AffineMap

open Filter Set

variable {R V : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]

variable {C : Set V} (f : R →ᵃ[R] V)

/-- A single intersection with a set admitting the backward velocity is equivalent
to membership eventually at negative infinity. No convexity, closedness or
nonemptiness is needed. -/
theorem eventually_mem_atBot_iff (hv : -f.linear 1 ∈ recessionCone R C) :
    (∀ᶠ t in atBot, f t ∈ C) ↔ ∃ t, f t ∈ C := by
  constructor
  · exact Filter.Eventually.exists
  · rintro ⟨a, ha⟩
    apply eventually_atBot.mpr
    refine ⟨a, fun t ht => ?_⟩
    have hm := (mem_recessionCone.mp hv) (f a) ha (a - t) (sub_nonneg.mpr ht)
    have he : f t = f a + (a - t) • (-f.linear 1) := by
      have hlin : f.linear (t - a) = (t - a) • f.linear 1 := by
        simpa only [smul_eq_mul, mul_one] using f.linear.map_smul (t - a) (1 : R)
      calc
        f t = f.linear (t - a) + f a := by
          simpa only [vadd_eq_add, sub_add_cancel] using f.map_vadd a (t - a)
        _ = f a + (a - t) • (-f.linear 1) := by rw [hlin]; module
    rwa [← he] at hm


end AffineMap
