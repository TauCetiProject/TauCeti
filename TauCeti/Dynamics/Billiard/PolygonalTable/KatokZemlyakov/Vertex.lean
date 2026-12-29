/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.InteriorAngle
public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov
public import TauCeti.Dynamics.Billiard.Wedge
import Mathlib.Topology.Perfect
import TauCeti.Algebra.Order.Ring.Abs.Sign
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Analysis.Complex.Angle
import TauCeti.Dynamics.Billiard.PolygonalTable.HalfDisc

/-!
# The copies of a polygonal table around a vertex

Near a vertex `v` a polygonal table is a sector with bisector `u` and opening `α`, the interior
angle. Going around the image of `v` in the Katok–Zemlyakov surface one crosses, one after the
other, copies of this sector, each reflected in a side of the previous one. In the coordinate
`z - v` the `j`-th copy is the image of the sector under the isometry `w_j`
(`TauCeti.Billiard.wedgeIsometry`): the rotation by `j α` if `j` is even, and
`z ↦ u² e^{ijα} conj z` if `j` is odd. It maps the point `r u e^{iβ}` of the sector to
`r u e^{i(jα ± β)}`, with the sign `+` for even and `-` for odd `j`.

The isometries `w_j`, `j ∈ ℤ`, are the elements of the isotropy group of `v`. If `α = π m / n` in
lowest terms, then `w_i = w_j` exactly when `2n` divides `i - j`, so `2n` copies meet at the vertex,
with total angle `2n · α = 2π m`.

## Main definitions

* `TauCeti.PolygonalTable.IsVertexRadius`: the radii of the discs about a vertex in which the table
  is a sector and which meet only the sides through the vertex.

## Main results

* `TauCeti.PolygonalTable.exists_isVertexRadius`: small radii have this property.
* `TauCeti.PolygonalTable.IsVertexRadius.mem_isotropy_iff_exists_wedgeIsometry`: the isotropy group
  of a vertex consists of the `w_j`.
* `TauCeti.PolygonalTable.IsVertexRadius.natCard_isotropy`: it has order `2n`.
* `TauCeti.PolygonalTable.IsVertexRadius.isotropy_eq_bot_of_abs_lt`,
  `TauCeti.PolygonalTable.IsVertexRadius.mem_isotropy_iff_eq_one_or_eq_conjReflection`:
  the isotropy groups of the other points of such a disc.
* `TauCeti.PolygonalTable.ncard_setOf_proj_eq_mul`: the number of points of the surface over a
  vertex with angle `π m / n`, times `2n`, is the order of the reflection group.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set Topology Filter Metric
open TauCeti.Billiard
open TauCeti.Complex (conjReflection)
open scoped Real

namespace TauCeti.PolygonalTable

/-! ### Neighbourhoods of a vertex -/

variable {T : PolygonalTable}

/-- The number `ρ > 0` is a *vertex radius* at the point `v`, for the direction `u` and the angle
`α`, if in the disc of radius `ρ` about `v` the table is the sector with vertex `v`, bisector `u`
and opening `α`, and if the disc meets only sides through `v` and contains no vertex other than
`v`. -/
structure IsVertexRadius (T : PolygonalTable) (v : ℂ) (u : Circle) (α ρ : ℝ) : Prop where
  /-- A vertex radius is positive. -/
  pos : 0 < ρ
  /-- The opening of the sector lies in `(0, 2π)`. -/
  mem_Ioo : α ∈ Ioo 0 (2 * π)
  /-- In the disc the table is a closed sector. -/
  mem_carrier_iff : ∀ z ∈ ball v ρ, z ∈ T.carrier ↔ |((z - v) / u).arg| ≤ α / 2
  /-- In the disc the interior of the table is an open sector. -/
  mem_interior_iff : ∀ z ∈ ball v ρ, z ≠ v →
    (z ∈ interior T.carrier ↔ |((z - v) / u).arg| < α / 2)
  /-- A side that meets the disc passes through `v`. -/
  mem_side_of_mem_side : ∀ z ∈ ball v ρ, ∀ t : T.Side, z ∈ T.side t → v ∈ T.side t
  /-- The disc contains no vertex other than `v`. -/
  eq_of_mem_vertexSet : ∀ z ∈ ball v ρ, z ∈ T.vertexSet → z = v

/-- **Around every point of the frontier of a table there are vertex radii**, for its interior
angle. -/
theorem exists_isVertexRadius {v : ℂ} (hv : v ∈ frontier T.carrier) :
    ∃ u ρ, T.IsVertexRadius v u (T.interiorAngle v) ρ := by
  obtain ⟨u, hu⟩ := exists_isSectorAt_interiorAngle hv
  have h₁ : ∀ᶠ z in 𝓝 v, ∀ t : T.Side, z ∈ T.side t → v ∈ T.side t :=
    ((locallyFinite_of_finite T.side).eventually_subset T.isClosed_side v).mono
      fun _ h t ht => h ht
  have h₂ : ∀ᶠ z in 𝓝 v, z ∈ T.vertexSet → z = v :=
    (eventually_nhdsWithin_iff.1 (nhdsNE_le_cofinite v T.finite_vertexSet.compl_mem_cofinite)).mono
      fun _ h hz => by_contra fun hne => h hne hz
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (((hu.eventually_mem_iff.and
    (eventually_nhdsWithin_iff.1 hu.eventually_mem_interior_iff)).and h₁).and h₂)
  exact ⟨u, ρ, hρ, hu.mem_Ioo, fun z hz => (h z hz).1.1.1, fun z hz => (h z hz).1.1.2,
    fun z hz => (h z hz).1.2, fun z hz => (h z hz).2⟩

/-- A side reflection that fixes the direction at angle `ε α / 2` from `u` is determined. -/
private theorem sideReflection_eq_conjReflection {s : T.Side} {r α : ℝ} {ε : ℤ} (hr : r ≠ 0)
    {u : Circle}
    (h : Billiard.sideReflection s.direction (r * (u * Circle.exp (ε * (α / 2)) : Circle)) =
      r * (u * Circle.exp (ε * (α / 2)) : Circle)) :
    Billiard.sideReflection s.direction = conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
  rw [← Complex.real_smul, map_smul] at h
  have h' := smul_right_injective ℂ hr h
  rcases (LinearIsometryEquiv.apply_circle_eq_self_iff _ _).1 h' with h₁ | h₁
  · rw [Billiard.sideReflection_eq_conjReflection_sq, ← map_one rotation] at h₁
    exact absurd h₁ (Complex.conjReflection_ne_rotation _ _)
  · rw [h₁, mul_pow, ← Circle.exp_nsmul]
    congr 3
    rw [nsmul_eq_mul]
    push_cast
    ring

namespace IsVertexRadius

variable {v : ℂ} {u : Circle} {α ρ : ℝ}

/-- Half the opening of the sector at a vertex lies in `(0, π)`. -/
theorem half_mem_Ioo (h : T.IsVertexRadius v u α ρ) : α / 2 ∈ Ioo 0 π :=
  ⟨half_pos h.mem_Ioo.1, by linarith [h.mem_Ioo.2]⟩

/-- If the opening is `π m / n`, then `m` and `n` are not `0`. -/
theorem ne_zero_and_ne_zero (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hα : α = π * m / n) :
    m ≠ 0 ∧ n ≠ 0 := by
  constructor <;> rintro rfl <;> simpa [hα] using h.mem_Ioo.1

/-- An angle at most `α / 2` lies in `(-π, π]`. -/
theorem mem_Ioc_of_abs_le (h : T.IsVertexRadius v u α ρ) {β : ℝ} (hβ : |β| ≤ α / 2) :
    β ∈ Ioc (-π) π :=
  have h₁ := h.half_mem_Ioo.2
  ⟨by linarith [(abs_le.1 hβ).1], by linarith [(abs_le.1 hβ).2]⟩

/-- The points `v + r u e^{iβ}` with `0 ≤ r < ρ` and `|β| ≤ α / 2` lie in the table. -/
theorem add_mul_exp_mem_carrier (h : T.IsVertexRadius v u α ρ) {r β : ℝ} (hr : r ∈ Ico 0 ρ)
    (hβ : |β| ≤ α / 2) : v + r * (u * Circle.exp β : Circle) ∈ T.carrier := by
  refine (h.mem_carrier_iff _ (Complex.add_mul_exp_mem_ball v u hr β)).2 ?_
  rcases hr.1.eq_or_lt with rfl | hr0
  · simpa using h.half_mem_Ioo.1.le
  · rwa [Complex.arg_add_mul_exp_sub_div v u hr0 (h.mem_Ioc_of_abs_le hβ)]

/-- The centre of the disc is a point of the table. -/
theorem mem_carrier (h : T.IsVertexRadius v u α ρ) : v ∈ T.carrier := by
  simpa using h.add_mul_exp_mem_carrier (r := 0) (β := 0) ⟨le_rfl, h.pos⟩
    (by simpa using h.half_mem_Ioo.1.le)

/-- The isotropy groups in the disc are contained in that of its centre. -/
theorem isotropy_le (h : T.IsVertexRadius v u α ρ) {x : T.carrier} (hx : (x : ℂ) ∈ ball v ρ) :
    T.mirrorStructure.isotropy x ≤ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩ :=
  T.mirrorStructure.isotropy_le_iff.2 fun t ht =>
    T.mirrorStructure.reflection_mem_isotropy (mem_mirror_mirrorStructure.2
      (h.mem_side_of_mem_side x hx t (mem_mirror_mirrorStructure.1 ht)))

/-- The isotropy group of a point `x` of the disc fixes the vector `x - v`. -/
theorem apply_sub_eq_of_mem_isotropy (h : T.IsVertexRadius v u α ρ) {x : T.carrier}
    (hx : (x : ℂ) ∈ ball v ρ) {k : T.reflectionGroup} (hk : k ∈ T.mirrorStructure.isotropy x) :
    (k : ℂ ≃ₗᵢ[ℝ] ℂ) (x - v) = x - v := by
  let H : Subgroup T.reflectionGroup :=
    { carrier := {k | (k : ℂ ≃ₗᵢ[ℝ] ℂ) (x - v) = x - v}
      one_mem' := rfl
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) =>
        (congrArg (a : ℂ ≃ₗᵢ[ℝ] ℂ) hb).trans ha
      inv_mem' := fun {a} (ha : _ = _) =>
        (a : ℂ ≃ₗᵢ[ℝ] ℂ).symm_apply_eq.2 ha.symm }
  have hle : T.mirrorStructure.isotropy x ≤ H :=
    T.mirrorStructure.isotropy_le_iff.2 fun t ht =>
      have ht := mem_mirror_mirrorStructure.1 ht
      (congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f (x - v)) (coe_reflection_mirrorStructure t)).trans
        (sideReflection_sub_eq_self ht (h.mem_side_of_mem_side x hx t ht))
  exact hle hk

/-- The points of the disc inside the open sector lie in one copy of the table only. -/
theorem isotropy_eq_bot_of_abs_lt (h : T.IsVertexRadius v u α ρ) {x : T.carrier} {r β : ℝ}
    (hr : r ∈ Ioo 0 ρ) (hβ : |β| < α / 2) (hx : (x : ℂ) = v + r * (u * Circle.exp β : Circle)) :
    T.mirrorStructure.isotropy x = ⊥ := by
  refine isotropy_mirrorStructure_eq_bot_of_mem_interior ?_
  have hr' : r ∈ Ico 0 ρ := ⟨hr.1.le, hr.2⟩
  have harg := Complex.arg_add_mul_exp_sub_div v u hr.1 (h.mem_Ioc_of_abs_le hβ.le)
  rw [hx, h.mem_interior_iff _ (Complex.add_mul_exp_mem_ball v u hr' β), harg]
  · exact hβ
  · exact Complex.add_mul_exp_ne v u hr.1.ne' β

/-- The points of the disc on the sides of the sector, and the centre of the disc, lie on the
frontier of the table. -/
theorem add_mul_exp_mem_frontier (h : T.IsVertexRadius v u α ρ) {r β : ℝ} (hr : r ∈ Ico 0 ρ)
    (hβ : |β| = α / 2) : v + r * (u * Circle.exp β : Circle) ∈ frontier T.carrier := by
  have hside {s : ℝ} (hs : s ∈ Ioo 0 ρ) :
      v + s * (u * Circle.exp β : Circle) ∈ frontier T.carrier := by
    have hs' : s ∈ Ico 0 ρ := ⟨hs.1.le, hs.2⟩
    rw [mem_frontier_iff_notMem_interior (h.add_mul_exp_mem_carrier hs' hβ.le),
      h.mem_interior_iff _ (Complex.add_mul_exp_mem_ball v u hs' β)
        (Complex.add_mul_exp_ne v u hs.1.ne' β),
      Complex.arg_add_mul_exp_sub_div v u hs.1 (h.mem_Ioc_of_abs_le hβ.le), hβ]
    exact lt_irrefl _
  rcases hr.1.eq_or_lt with rfl | hr0
  · -- The centre is the limit of points on a side.
    have hlim : Continuous fun s : ℝ => v + s * (u * Circle.exp β : Circle) := by fun_prop
    exact isClosed_frontier.mem_of_tendsto ((hlim.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT h.pos] with s hs using hside hs)
  · exact hside ⟨hr0, hr.2⟩

/-- At the points of the disc on the side of the sector at angle `ε α / 2`, `ε = ±1`, the isotropy
group consists of the identity and the reflection in this side. -/
theorem mem_isotropy_iff_eq_one_or_eq_conjReflection (h : T.IsVertexRadius v u α ρ)
    {x : T.carrier} {r : ℝ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hr : r ∈ Ioo 0 ρ)
    (hx : (x : ℂ) = v + r * (u * Circle.exp (ε * (α / 2)) : Circle)) {k : T.reflectionGroup} :
    k ∈ T.mirrorStructure.isotropy x ↔
      k = 1 ∨ (k : ℂ ≃ₗᵢ[ℝ] ℂ) = conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
  have hr' : r ∈ Ico 0 ρ := ⟨hr.1.le, hr.2⟩
  have hβ : |(ε : ℝ) * (α / 2)| = α / 2 := by
    rcases hε with rfl | rfl <;> simp [h.half_mem_Ioo.1.le]
  have hxb : (x : ℂ) ∈ ball v ρ := hx ▸ Complex.add_mul_exp_mem_ball v u hr' _
  have hxv : (x : ℂ) ≠ v := hx ▸ Complex.add_mul_exp_ne v u hr.1.ne' _
  have hf : (x : ℂ) ∈ frontier T.carrier := hx ▸ h.add_mul_exp_mem_frontier hr' hβ
  obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hf
    fun hv => hxv (h.eq_of_mem_vertexSet _ hxb hv)
  have hxs := T.sideInterior_subset_side s hs
  have hrefl : Billiard.sideReflection s.direction =
      conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
    refine sideReflection_eq_conjReflection hr.1.ne' ?_
    have := sideReflection_sub_eq_self hxs (h.mem_side_of_mem_side _ hxb s hxs)
    rwa [hx, add_sub_cancel_left] at this
  rw [mem_isotropy_mirrorStructure_iff_of_mem_sideInterior hs, ← hrefl,
    ← coe_reflection_mirrorStructure, Subtype.coe_inj]

/-- The reflection in the side of the sector at angle `ε α / 2` lies in the isotropy group of the
vertex. -/
private theorem exists_mem_isotropy_eq_conjReflection (h : T.IsVertexRadius v u α ρ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : ∃ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩,
      (k : ℂ ≃ₗᵢ[ℝ] ℂ) = conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
  have hr : ρ / 2 ∈ Ioo 0 ρ := ⟨half_pos h.pos, half_lt_self h.pos⟩
  have hβ : |(ε : ℝ) * (α / 2)| = α / 2 := by
    rcases hε with rfl | rfl <;> simp [h.half_mem_Ioo.1.le]
  have hxT := h.add_mul_exp_mem_carrier ⟨hr.1.le, hr.2⟩ hβ.le
  have hxb := Complex.add_mul_exp_mem_ball v u ⟨hr.1.le, hr.2⟩ (ε * (α / 2))
  have hf := h.add_mul_exp_mem_frontier ⟨hr.1.le, hr.2⟩ hβ
  rw [T.frontier_eq_iUnion_side, mem_iUnion] at hf
  obtain ⟨s, hs⟩ := hf
  -- The reflection in a side through the point is not the identity.
  have hk : T.mirrorStructure.reflection s ∈ T.mirrorStructure.isotropy ⟨_, hxT⟩ :=
    T.mirrorStructure.reflection_mem_isotropy (mem_mirror_mirrorStructure.2 hs)
  exact ⟨_, h.isotropy_le hxb hk,
    ((h.mem_isotropy_iff_eq_one_or_eq_conjReflection hε hr rfl).1 hk).resolve_left
      (reflection_mirrorStructure_ne_one s)⟩

/-- The reflection in a side through the vertex is the reflection in one of the sides of the
sector. -/
private theorem exists_sideReflection_eq (h : T.IsVertexRadius v u α ρ) {t : T.Side}
    (ht : v ∈ T.side t) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Billiard.sideReflection t.direction = conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
  -- a point of the side in the disc, other than `v`
  obtain ⟨z, ⟨hzb, hz⟩, hzv⟩ : ∃ z ∈ ball v ρ ∩ T.side t, z ≠ v := by
    rw [side_eq_segment] at ht ⊢
    exact preperfect_iff_nhds.1 ((convex_segment _ _).isPreconnected.preperfect_of_nontrivial
      ⟨_, left_mem_segment ℝ _ _, _, right_mem_segment ℝ _ _, t.start_ne_finish⟩) v ht _
      (ball_mem_nhds v h.pos)
  have hzT := T.side_subset_carrier t hz
  have hzi : z ∉ interior T.carrier := fun hi =>
    Set.disjoint_left.1 disjoint_interior_frontier hi (T.side_subset_frontier t hz)
  have h₁ := (h.mem_carrier_iff z hzb).1 hzT
  rw [h.mem_interior_iff z hzb hzv, not_lt] at hzi
  have habs := le_antisymm h₁ hzi
  obtain ⟨ε, hε, harg⟩ := exists_eq_intCast_mul_of_abs_eq habs
  refine ⟨ε, hε, sideReflection_eq_conjReflection (norm_ne_zero_iff.2 (sub_ne_zero.2 hzv)) ?_⟩
  have h₃ := sideReflection_sub_eq_self hz ht
  have h₄ := Complex.eq_add_norm_mul_exp_arg v z u
  rw [harg] at h₄
  rwa [← sub_eq_iff_eq_add'.2 h₄]

/-- **Every wedge isometry lies in the isotropy group of the vertex.** -/
theorem exists_mem_isotropy_eq_wedgeIsometry (h : T.IsVertexRadius v u α ρ) (j : ℤ) :
    ∃ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩,
      (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α j := by
  have step {j : ℤ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
      (hj : ∃ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩,
        (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α j) :
      ∃ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩,
        (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α (j + j.negOnePow * ε) := by
    obtain ⟨k, hk, he⟩ := hj
    obtain ⟨k', hk', he'⟩ := h.exists_mem_isotropy_eq_conjReflection hε
    exact ⟨k * k', mul_mem hk hk', by
      rw [Subgroup.coe_mul, he, he', wedgeIsometry_mul_conjReflection u α
          (Int.odd_of_eq_one_or_eq_neg_one hε)]⟩
  induction j with
  | zero => exact ⟨1, one_mem _, by rw [wedgeIsometry_zero, Subgroup.coe_one]⟩
  | succ i ih =>
    have := step (Int.isUnit_iff.1 (i : ℤ).negOnePow.isUnit) ih
    rwa [Int.units_coe_mul_self] at this
  | pred i ih =>
    have := step (Int.isUnit_iff.1 (-(-i : ℤ).negOnePow).isUnit) ih
    rwa [Units.val_neg, mul_neg, Int.units_coe_mul_self, ← sub_eq_add_neg] at this

/-- **The isotropy group of a vertex consists of the wedge isometries.** -/
theorem mem_isotropy_iff_exists_wedgeIsometry (h : T.IsVertexRadius v u α ρ)
    {k : T.reflectionGroup} : k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩ ↔
      ∃ j : ℤ, (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α j := by
  constructor
  · intro hk
    rw [T.mirrorStructure.isotropy_eq_closure_image (s := {t | v ∈ T.side t})
      fun t => mem_mirror_mirrorStructure] at hk
    induction hk using Subgroup.closure_induction_right with
    | one => exact ⟨0, by rw [wedgeIsometry_zero, Subgroup.coe_one]⟩
    | mul_right k _ y hy ih =>
      obtain ⟨t, ht, rfl⟩ := hy
      obtain ⟨j, hj⟩ := ih
      obtain ⟨ε, hε, he⟩ := h.exists_sideReflection_eq ht
      exact ⟨_, by rw [Subgroup.coe_mul, hj, coe_reflection_mirrorStructure, he,
        wedgeIsometry_mul_conjReflection u α
          (Int.odd_of_eq_one_or_eq_neg_one hε)]⟩
    | mul_inv_cancel k _ y hy ih =>
      obtain ⟨t, ht, rfl⟩ := hy
      obtain ⟨j, hj⟩ := ih
      obtain ⟨ε, hε, he⟩ := h.exists_sideReflection_eq ht
      exact ⟨_, by rw [Subgroup.coe_mul, hj, Subgroup.coe_inv, coe_reflection_mirrorStructure, he,
        Complex.conjReflection_inv, wedgeIsometry_mul_conjReflection u α
          (Int.odd_of_eq_one_or_eq_neg_one hε)]⟩
  · rintro ⟨j, hj⟩
    obtain ⟨k', hk', he⟩ := h.exists_mem_isotropy_eq_wedgeIsometry j
    rwa [Subtype.ext (hj.trans he.symm)]

/-- **The isotropy group of a vertex with angle `π m / n`, in lowest terms, has order `2n`**: this
is the number of copies of the table around a point of the surface over the vertex. -/
theorem natCard_isotropy (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hmn : m.Coprime n)
    (hα : α = π * m / n) :
    Nat.card (T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩) = 2 * n := by
  have hn := (h.ne_zero_and_ne_zero hα).2
  choose f hf hfw using h.exists_mem_isotropy_eq_wedgeIsometry
  have hbij : Function.Bijective fun i : Fin (2 * n) =>
      (⟨f i, hf i⟩ : T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩) := by
    constructor
    · intro i j hij
      have h₁ : f i = f j := congrArg Subtype.val hij
      have h₂ : (2 * n : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) :=
        (wedgeIsometry_eq_iff u hn hmn hα).1 (by rw [← hfw, h₁, hfw])
      have h₃ := Int.eq_zero_of_abs_lt_dvd h₂
        (by exact_mod_cast Int.abs_sub_lt_of_lt_lt j.isLt i.isLt)
      exact Fin.ext (by exact_mod_cast sub_eq_zero.1 h₃)
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := h.mem_isotropy_iff_exists_wedgeIsometry.1 hk
      have hn' : (0 : ℤ) < 2 * n := by lia
      have h₁ := Int.emod_nonneg j hn'.ne'
      have h₂ := Int.emod_lt_of_pos j hn'
      refine ⟨⟨(j % (2 * n)).toNat, by lia⟩, Subtype.ext (Subtype.ext ?_)⟩
      refine (hfw _).trans (Eq.trans ?_ hj.symm)
      rw [wedgeIsometry_eq_iff u hn hmn hα, Int.toNat_of_nonneg h₁]
      exact Int.modEq_iff_dvd.1 (Int.mod_modEq j (2 * n)).symm
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

end IsVertexRadius

/-- **The number of points of the surface over a vertex.** Over a vertex, or another point of the
frontier, with interior angle `π m / n` in lowest terms, there are `|G| / (2n)` points of the
surface. -/
theorem ncard_setOf_proj_eq_mul {x : T.carrier} (hx : (x : ℂ) ∈ frontier T.carrier) {m n : ℕ}
    (hmn : m.Coprime n) (hα : T.interiorAngle x = π * m / n) :
    {p : T.KatokZemlyakovSurface | T.mirrorStructure.proj p = x}.ncard * (2 * n) =
      Nat.card T.reflectionGroup := by
  obtain ⟨u, ρ, h⟩ := exists_isVertexRadius hx
  rw [← preimage_singleton, ← h.natCard_isotropy hmn hα,
    ← T.mirrorStructure.card_fiber_mul_card_isotropy x, Nat.card_coe_set_eq]

end TauCeti.PolygonalTable
