/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.Flow
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Dynamics.Billiard.PolygonalTable.Unfolding
import Mathlib.Topology.Connected.Clopen

/-!
# The billiard flow is continuous on the regular states

The billiard flow `(t, z) ↦ t +ᵥ z` of a polygonal table is continuous on `ℝ × X_P`, where `X_P` is
the set of regular states, the complement of the singular set, with the topology of the phase space
(`TauCeti.PolygonalTable.continuousOn_vadd`). At a singular state with interior position it is
discontinuous at all small nonzero times
(`TauCeti.PolygonalTable.eventually_not_continuousAt_const_vadd`): the state itself does not move,
but there are regular states arbitrarily near it, which move at unit speed.

The proof is local first. Near an interior point the flow for a short time `t` is
`(x, v) ↦ (x + t v, v)`. Near a point of the relative interior of a side `S` the table is a
half-disc, and the flow for a short time, forward or backward, is `(x, v) ↦ (x + t v, v)` when
`x + t v` lies in the table and `(x, v) ↦ (ρ_S (x + t v), σ_S v)` otherwise, where `ρ_S` is the
reflection of the plane in the line through `S` and `σ_S` its linear part. On that line the two
formulas give the same state of the phase space. So every regular state `z₀` has a radius `r` such
that the flow is continuous at `(t, z)` for all regular `z` with position at distance less than `r`
from that of `z₀` and all `|t| < r`. As states move at most at unit speed, the group law then shows
that the set of times `t` at which the flow is continuous at `(t, z)` is open and closed.

## Main results

* `TauCeti.PolygonalTable.continuousOn_vadd`: the flow is jointly continuous on `ℝ × X_P`.
* `TauCeti.PolygonalTable.continuousOn_const_vadd`: the flow at a fixed time is continuous on `X_P`.
* `TauCeti.PolygonalTable.continuous_vadd_const`: every state moves continuously in time.
* `TauCeti.PolygonalTable.eventually_not_continuousAt_const_vadd`: the flow at a small nonzero time
  is discontinuous at the singular states with interior position.

## References

* N. Chernov, R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs 127, AMS
  (2006), Chapter 2.
* C. Boldrighini, M. Keane, F. Marchetti, *Billiards in polygons*, Ann. Probab. 6 (1978),
  Section 2.
-/

public section

open ComplexConjugate Filter Metric Set Topology

namespace TauCeti

namespace PolygonalTable

variable {T : PolygonalTable}

/-! ### The local form of the flow -/

/-- If the points at the times `0` and `t` of a straight line lie in a disc, so do the points at the
times in between. -/
private theorem add_mul_mem_ball {a x v : ℂ} {r t u : ℝ} (hx : x ∈ ball a r)
    (hy : x + t * v ∈ ball a r) (hu : u ∈ uIcc 0 t) : x + u * v ∈ ball a r := by
  rw [← segment_eq_uIcc] at hu
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hu
  have hcd' : (c : ℂ) + d = 1 := by exact_mod_cast hcd
  have h : x + ((c • (0 : ℝ) + d • t : ℝ) : ℂ) * v = c • x + d • (x + t * v) := by
    simp only [Complex.real_smul, smul_eq_mul, mul_zero, zero_add]
    push_cast
    linear_combination (-x) * hcd'
  rw [h]
  exact convex_ball a r hx hy hc hd hcd

/-- In the time `t` a point moving at unit speed leaves a disc by less than `δ`, if `|t| < δ`. -/
private theorem add_mul_mem_ball_add {a x : ℂ} {v : Circle} {r t δ : ℝ} (hx : dist x a < r)
    (ht : |t| < δ) : x + t * (v : ℂ) ∈ ball a (r + δ) := by
  have h : dist (x + t * (v : ℂ)) x = |t| := by
    rw [dist_self_add_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  exact mem_ball.2 (by linarith [dist_triangle (x + t * (v : ℂ)) x a])

/-- The reflection in the line through a side negates the signed distance from that line. -/
private theorem sideHeight_sideLineReflection {s : T.Side} {a : ℂ} (ha : a ∈ T.side s) (z : ℂ) :
    sideHeight s a (sideLineReflection s z) = -sideHeight s a z := by
  have h := (sideLineReflection s).map_vadd a (z - a)
  rw [linearIsometryEquiv_sideLineReflection, vadd_eq_add, vadd_eq_add, sub_add_cancel,
    sideLineReflection_eq_self ha] at h
  rw [sideHeight_def, sideHeight_def, h, add_sub_cancel_right,
    Billiard.im_conj_mul_sideReflection]

/-- The reflection in the line through a side maps the discs about the points of that side to
themselves. -/
private theorem sideLineReflection_mem_ball {s : T.Side} {a z : ℂ} {r : ℝ} (ha : a ∈ T.side s)
    (hz : z ∈ ball a r) : sideLineReflection s z ∈ ball a r := by
  rw [mem_ball] at hz ⊢
  rwa [← (sideLineReflection s).dist_map z a, sideLineReflection_eq_self ha] at hz

/-- A half-disc about a point of the relative interior of a side: the points of the disc on the line
through the side are points of the relative interior of the side. -/
private theorem exists_halfDisc_sideInterior {s : T.Side} {a : ℂ} (ha : a ∈ T.sideInterior s) :
    ∃ r > 0, ∃ ε : ℝ, ε ≠ 0 ∧ ∀ z ∈ ball a r,
      (z ∈ interior T.carrier ↔ 0 < ε * sideHeight s a z) ∧
      (z ∈ T.carrier ↔ 0 ≤ ε * sideHeight s a z) ∧
      (ε * sideHeight s a z = 0 → z ∈ T.sideInterior s) := by
  obtain ⟨r₁, hr₁, ε, hε, h₁⟩ := T.exists_halfDisc ha
  obtain ⟨r₂, hr₂, h₂⟩ := exists_ball_inter_frontier_subset_side ha
  obtain ⟨r₃, hr₃, h₃⟩ := Metric.mem_nhds_iff.1 <|
    T.finite_vertexSet.isClosed.isOpen_compl.mem_nhds
      (Set.disjoint_left.1 (T.disjoint_sideInterior_vertexSet s) ha)
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ε, ?_, fun z hz => ?_⟩
  · rcases hε with rfl | rfl <;> norm_num
  have hz₁ : z ∈ ball a r₁ := ball_subset_ball (min_le_left _ _) hz
  have hz₂ : z ∈ ball a r₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
  have hz₃ : z ∈ ball a r₃ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz
  refine ⟨(h₁ z hz₁).1, (h₁ z hz₁).2, fun h0 => ?_⟩
  have hzT : z ∈ T.carrier := (h₁ z hz₁).2.2 h0.ge
  have hzi : z ∉ interior T.carrier := fun hi => ((h₁ z hz₁).1.1 hi).ne' h0
  rw [sideInterior_eq_side_sdiff_vertexSet]
  exact ⟨h₂ ⟨hz₂, subset_closure hzT, hzi⟩, h₃ hz₃⟩

section HalfDisc

variable {s : T.Side} {a : ℂ} {r ε : ℝ}

/-- In a half-disc about a point of a side, a regular state moves in a straight line as long as the
line stays in the table. -/
private theorem vadd_mk_of_mem_halfDisc (hε : ε ≠ 0)
    (hball : ∀ z ∈ ball a r, (z ∈ interior T.carrier ↔ 0 < ε * sideHeight s a z) ∧
      (z ∈ T.carrier ↔ 0 ≤ ε * sideHeight s a z) ∧
      (ε * sideHeight s a z = 0 → z ∈ T.sideInterior s))
    {x : T.carrier} {v : Circle} {t : ℝ} (hz : PhaseSpace.mk (x, v) ∉ T.singularSet)
    (ht : 0 ≤ t) (hx : (x : ℂ) ∈ ball a r) (hy : (x : ℂ) + t * (v : ℂ) ∈ ball a r)
    (hmem : (x : ℂ) + t * (v : ℂ) ∈ T.carrier) :
    t +ᵥ PhaseSpace.mk (x, v) = PhaseSpace.mk (⟨_, hmem⟩, v) := by
  set α := ε * sideHeight s a x
  set β := ε * (conj (s.direction : ℂ) * (v : ℂ)).im
  have hα (u : ℝ) : ε * sideHeight s a ((x : ℂ) + u * (v : ℂ)) = α + u * β := by
    rw [sideHeight_add_mul]
    simp only [α, β]
    ring
  have hα0 : 0 ≤ α := (hball _ hx).2.1.1 x.property
  have hβ0 : 0 ≤ α + t * β := by
    rw [← hα]
    exact (hball _ hy).2.1.1 hmem
  refine PhaseSpace.vadd_mk_of_forall_mem_interior hz (fun u hu => ?_) hmem
  have hu' := uIoo_subset_uIcc_self hu
  rw [uIoo_of_le ht] at hu
  rw [(hball _ (add_mul_mem_ball hx hy hu')).1, hα]
  by_contra! hle
  -- Otherwise the state runs along the side.
  have ht0 : 0 < t := hu.1.trans hu.2
  have hsum : t * (α + u * β) = (t - u) * α + u * (α + t * β) := by ring
  have hneg : t * (α + u * β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hle
  have hnn := mul_nonneg hu.1.le hβ0
  have hα1 : α = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => ?_) hα0
    have := mul_pos (sub_pos.2 hu.2) hpos
    linarith
  rw [hα1, zero_add] at hle hβ0
  have hβ1 : β = 0 :=
    le_antisymm (not_lt.1 fun h => (mul_pos hu.1 h).not_ge hle)
      (not_lt.1 fun h => (mul_neg_of_pos_of_neg ht0 h).not_ge hβ0)
  have hv : (conj (s.direction : ℂ) * (v : ℂ)).im = 0 := by
    simpa only [β, mul_eq_zero, hε, false_or] using hβ1
  exact hz (mem_singularSet_iff.2 (Or.inl (mk_mem_forwardSingularSet_of_mem_sideInterior
    (p := (x, v)) ((hball _ hx).2.2 hα1) hv)))

/-- In a half-disc about a point of a side `S`, a regular state on `S` whose direction points out of
the table moves along the reflection of its straight line in `S`. -/
private theorem vadd_mk_of_mem_sideInterior (ha : a ∈ T.side s)
    (hball : ∀ z ∈ ball a r, (z ∈ interior T.carrier ↔ 0 < ε * sideHeight s a z) ∧
      (z ∈ T.carrier ↔ 0 ≤ ε * sideHeight s a z) ∧
      (ε * sideHeight s a z = 0 → z ∈ T.sideInterior s))
    {y : T.carrier} {v : Circle} {t : ℝ} (hz : PhaseSpace.mk (y, v) ∉ T.singularSet)
    (hys : (y : ℂ) ∈ T.sideInterior s) (hy0 : ε * sideHeight s a y = 0)
    (hv : ε * (conj (s.direction : ℂ) * (v : ℂ)).im < 0) (ht : 0 < t)
    (hy : (y : ℂ) ∈ ball a r) (hyt : (y : ℂ) + t * (v : ℂ) ∈ ball a r) :
    ∃ h : sideLineReflection s ((y : ℂ) + t * (v : ℂ)) ∈ T.carrier,
      t +ᵥ PhaseSpace.mk (y, v) =
        PhaseSpace.mk (⟨_, h⟩, Billiard.directionReflection s.direction v) := by
  -- The state is also represented by the reflected direction `w`.
  obtain ⟨w, hw⟩ : ∃ w, w = Billiard.directionReflection s.direction v := ⟨_, rfl⟩
  have hmk : PhaseSpace.mk (y, w) = PhaseSpace.mk (y, v) := by
    rw [hw, PhaseSpace.mk_directionReflection hys v]
  have hR (u : ℝ) : (y : ℂ) + u * (w : ℂ) = sideLineReflection s ((y : ℂ) + u * (v : ℂ)) := by
    rw [← Complex.real_smul, ← Complex.real_smul, AffineIsometryEquiv.map_add_smul,
      linearIsometryEquiv_sideLineReflection,
      sideLineReflection_eq_self (T.sideInterior_subset_side s hys), hw,
      Billiard.coe_directionReflection]
  have hint (u : ℝ) (hu0 : 0 < u) (hut : u ≤ t) :
      (y : ℂ) + u * (w : ℂ) ∈ interior T.carrier := by
    have hb := add_mul_mem_ball hy hyt (by rw [uIcc_of_le ht.le]; exact ⟨hu0.le, hut⟩)
    rw [hR, (hball _ (sideLineReflection_mem_ball ha hb)).1, sideHeight_sideLineReflection ha,
      sideHeight_add_mul]
    linarith [mul_neg_of_pos_of_neg hu0 hv]
  have hend : (y : ℂ) + t * (w : ℂ) ∈ T.carrier := interior_subset (hint t ht le_rfl)
  refine ⟨hR t ▸ hend, ?_⟩
  rw [← hw, ← hmk, PhaseSpace.vadd_mk_of_forall_mem_interior (by rwa [hmk]) (fun u hu => ?_) hend]
  · exact congrArg PhaseSpace.mk (Prod.ext (Subtype.ext (hR t)) rfl)
  · rw [uIoo_of_le ht.le] at hu
    exact hint u hu.1 hu.2.le

/-- In a half-disc about a point of a side `S`, a regular state whose straight line has left the
table at the time `t ≥ 0` has been reflected once in `S`. -/
private theorem vadd_mk_of_notMem_halfDisc (hε : ε ≠ 0) (ha : a ∈ T.side s)
    (hball : ∀ z ∈ ball a r, (z ∈ interior T.carrier ↔ 0 < ε * sideHeight s a z) ∧
      (z ∈ T.carrier ↔ 0 ≤ ε * sideHeight s a z) ∧
      (ε * sideHeight s a z = 0 → z ∈ T.sideInterior s))
    {x : T.carrier} {v : Circle} {t : ℝ} (hz : PhaseSpace.mk (x, v) ∉ T.singularSet)
    (ht : 0 ≤ t) (hx : (x : ℂ) ∈ ball a r) (hy : (x : ℂ) + t * (v : ℂ) ∈ ball a r)
    (hmem : (x : ℂ) + t * (v : ℂ) ∉ T.carrier) :
    ∃ h : sideLineReflection s ((x : ℂ) + t * (v : ℂ)) ∈ T.carrier,
      t +ᵥ PhaseSpace.mk (x, v) =
        PhaseSpace.mk (⟨_, h⟩, Billiard.directionReflection s.direction v) := by
  set α := ε * sideHeight s a x
  set β := ε * (conj (s.direction : ℂ) * (v : ℂ)).im
  have hα (u : ℝ) : ε * sideHeight s a ((x : ℂ) + u * (v : ℂ)) = α + u * β := by
    rw [sideHeight_add_mul]
    simp only [α, β]
    ring
  have hα0 : 0 ≤ α := (hball _ hx).2.1.1 x.property
  have hlt : α + t * β < 0 := by
    rw [← hα]
    exact not_le.1 (mt (hball _ hy).2.1.2 hmem)
  have hβ : β < 0 := by
    by_contra! h
    linarith [mul_nonneg ht h]
  -- The line reaches the side at the time `τ`.
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, α + τ * β = 0 :=
    ⟨-α / β, by rw [div_mul_cancel₀ _ hβ.ne, add_neg_cancel]⟩
  have hτ0 : 0 ≤ τ := by
    by_contra! h
    linarith [mul_pos_of_neg_of_neg h hβ]
  have hτt : τ < t := by
    by_contra! h
    linarith [mul_le_mul_of_nonpos_right h hβ.le]
  have hh : (x : ℂ) + τ * (v : ℂ) ∈ ball a r :=
    add_mul_mem_ball hx hy (by rw [uIcc_of_le ht]; exact ⟨hτ0, hτt.le⟩)
  have hhs : (x : ℂ) + τ * (v : ℂ) ∈ T.sideInterior s := (hball _ hh).2.2 ((hα τ).trans hτ)
  have hhT := T.sideInterior_subset_carrier s hhs
  have hτv := vadd_mk_of_mem_halfDisc hε hball hz hτ0 hx hh hhT
  have hend : (x : ℂ) + τ * (v : ℂ) + ((t - τ : ℝ) : ℂ) * (v : ℂ) = x + t * (v : ℂ) := by
    push_cast
    ring
  have key := vadd_mk_of_mem_sideInterior (y := ⟨_, hhT⟩) (v := v) (t := t - τ) ha hball
    (by rwa [← hτv, vadd_mem_singularSet_iff]) hhs ((hα τ).trans hτ) hβ (sub_pos.2 hτt) hh
    (by rwa [hend])
  rw [← hτv, ← add_vadd, sub_add_cancel] at key
  simpa only [hend] using key

end HalfDisc

/-- The local form of the flow (`exists_local_unfolding`) about a point of the relative interior of
a side. -/
private theorem exists_local_unfolding_of_mem_sideInterior {s : T.Side} {a : ℂ}
    (hs : a ∈ T.sideInterior s) :
    ∃ r > 0, ∃ (φ : ℂ → ℂ) (ψ : Circle → Circle), Continuous φ ∧ Continuous ψ ∧
      (∀ y (hy : y ∈ T.carrier), y ∈ ball a r → y ∉ interior T.carrier →
        φ y = y ∧ ∀ v, PhaseSpace.mk (⟨y, hy⟩, ψ v) = PhaseSpace.mk (⟨y, hy⟩, v)) ∧
      ∀ (x : T.carrier) (v : Circle) (t : ℝ), PhaseSpace.mk (x, v) ∉ T.singularSet →
        (x : ℂ) ∈ ball a r → (x : ℂ) + t * (v : ℂ) ∈ ball a r →
        (∀ h : (x : ℂ) + t * (v : ℂ) ∈ T.carrier,
          t +ᵥ PhaseSpace.mk (x, v) = PhaseSpace.mk (⟨_, h⟩, v)) ∧
        ((x : ℂ) + t * (v : ℂ) ∉ T.carrier →
          ∃ h : φ ((x : ℂ) + t * (v : ℂ)) ∈ T.carrier,
            t +ᵥ PhaseSpace.mk (x, v) = PhaseSpace.mk (⟨_, h⟩, ψ v)) := by
  have has := T.sideInterior_subset_side s hs
  obtain ⟨r, hr, ε, hε, hball⟩ := exists_halfDisc_sideInterior hs
  refine ⟨r, hr, sideLineReflection s, Billiard.directionReflection s.direction,
    (sideLineReflection s).continuous, Billiard.continuous_directionReflection _,
    fun y hy hyb hyi => ?_, fun x v t hz hx hy => ?_⟩
  · have hys : y ∈ T.sideInterior s := (hball y hyb).2.2
      (le_antisymm (not_lt.1 (mt (hball y hyb).1.2 hyi)) ((hball y hyb).2.1.1 hy))
    exact ⟨sideLineReflection_eq_self (T.sideInterior_subset_side s hys),
      fun v => PhaseSpace.mk_directionReflection (x := ⟨y, hy⟩) hys v⟩
  rcases le_total 0 t with ht | ht
  · exact ⟨fun h => vadd_mk_of_mem_halfDisc hε hball hz ht hx hy h,
      fun h => vadd_mk_of_notMem_halfDisc hε has hball hz ht hx hy h⟩
  -- Backward in time, the time-reversed state moves forward.
  have hneg : (x : ℂ) + ((-t : ℝ) : ℂ) * ((-v : Circle) : ℂ) = x + t * (v : ℂ) := by
    rw [Circle.coe_neg]
    push_cast
    ring
  have hflip : PhaseSpace.mk (x, -v) = PhaseSpace.flip (PhaseSpace.mk (x, v)) :=
    (PhaseSpace.flip_mk (x, v)).symm
  have hz' : PhaseSpace.mk (x, -v) ∉ T.singularSet := by
    rwa [hflip, flip_mem_singularSet_iff]
  have hkey : t +ᵥ PhaseSpace.mk (x, v) =
      PhaseSpace.flip (-t +ᵥ PhaseSpace.mk (x, -v)) := by
    rw [PhaseSpace.flip_vadd, neg_neg, hflip, PhaseSpace.flip_flip]
  have hy' : (x : ℂ) + ((-t : ℝ) : ℂ) * ((-v : Circle) : ℂ) ∈ ball a r := by rwa [hneg]
  have ht' : 0 ≤ -t := neg_nonneg.2 ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (x : ℂ) + ((-t : ℝ) : ℂ) * ((-v : Circle) : ℂ) ∈ T.carrier := by rwa [hneg]
    rw [hkey, vadd_mk_of_mem_halfDisc hε hball hz' ht' hx hy' h', PhaseSpace.flip_mk]
    exact congrArg PhaseSpace.mk (Prod.ext (Subtype.ext hneg) (neg_neg v))
  · have h' : (x : ℂ) + ((-t : ℝ) : ℂ) * ((-v : Circle) : ℂ) ∉ T.carrier := by rwa [hneg]
    obtain ⟨hm, he⟩ := vadd_mk_of_notMem_halfDisc hε has hball hz' ht' hx hy' h'
    have hm' : sideLineReflection s ((x : ℂ) + t * (v : ℂ)) ∈ T.carrier := by rwa [← hneg]
    refine ⟨hm', ?_⟩
    rw [hkey, he, PhaseSpace.flip_mk]
    refine congrArg PhaseSpace.mk (Prod.ext (Subtype.ext (congrArg (sideLineReflection s) hneg)) ?_)
    change -Billiard.directionReflection s.direction (-v) = _
    rw [Billiard.directionReflection_apply_neg, neg_neg]

/-- **The local form of the flow.** Every point `a` of the table that is not a vertex is the centre
of a disc in which regular states move, forward and backward, in the following way for some
continuous maps `φ` of the plane and `ψ` of the directions: the state `(x, v)` moves to
`(x + t v, v)` if `x + t v` lies in the table, and to `(φ (x + t v), ψ v)` otherwise. At the points
of the frontier in the disc the two formulas give the same state. If `a` lies on the side `S`, then
`φ` and `ψ` are the reflections `ρ_S` and `σ_S`; at an interior point they play no role. -/
private theorem exists_local_unfolding {a : ℂ} (ha : a ∈ T.carrier) (hav : a ∉ T.vertexSet) :
    ∃ r > 0, ∃ (φ : ℂ → ℂ) (ψ : Circle → Circle), Continuous φ ∧ Continuous ψ ∧
      (∀ y (hy : y ∈ T.carrier), y ∈ ball a r → y ∉ interior T.carrier →
        φ y = y ∧ ∀ v, PhaseSpace.mk (⟨y, hy⟩, ψ v) = PhaseSpace.mk (⟨y, hy⟩, v)) ∧
      ∀ (x : T.carrier) (v : Circle) (t : ℝ), PhaseSpace.mk (x, v) ∉ T.singularSet →
        (x : ℂ) ∈ ball a r → (x : ℂ) + t * (v : ℂ) ∈ ball a r →
        (∀ h : (x : ℂ) + t * (v : ℂ) ∈ T.carrier,
          t +ᵥ PhaseSpace.mk (x, v) = PhaseSpace.mk (⟨_, h⟩, v)) ∧
        ((x : ℂ) + t * (v : ℂ) ∉ T.carrier →
          ∃ h : φ ((x : ℂ) + t * (v : ℂ)) ∈ T.carrier,
            t +ᵥ PhaseSpace.mk (x, v) = PhaseSpace.mk (⟨_, h⟩, ψ v)) := by
  by_cases hai : a ∈ interior T.carrier
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior a hai
    refine ⟨r, hr, id, id, continuous_id, continuous_id,
      fun y _ hyb hyi => (hyi (hsub hyb)).elim, fun x v t hz hx hy => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact PhaseSpace.vadd_mk_of_forall_mem_interior hz
        (fun u hu => hsub (add_mul_mem_ball hx hy (uIoo_subset_uIcc_self hu))) h
    · exact (h (interior_subset (hsub hy))).elim
  obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior ⟨subset_closure ha, hai⟩ hav
  exact exists_local_unfolding_of_mem_sideInterior hs

/-! ### Continuity -/

/-- The states in an open set are the states represented in some open subset of `ℂ × Circle`. -/
private theorem exists_isOpen_mk_mem_iff {O : Set T.PhaseSpace} (hO : IsOpen O) :
    ∃ W : Set (ℂ × Circle), IsOpen W ∧
      ∀ (x : T.carrier) (v : Circle), PhaseSpace.mk (x, v) ∈ O ↔ ((x : ℂ), v) ∈ W := by
  obtain ⟨W, hW, hWO⟩ := (IsInducing.subtypeVal.prodMap IsInducing.id).isOpen_iff.1
    (hO.preimage (PhaseSpace.continuous_mk (T := T)))
  exact ⟨W, hW, fun x v => (Set.ext_iff.1 hWO (x, v)).symm⟩

/-- Let `f` and `g` be continuous maps to the plane and to the directions, `φ` and `ψ` continuous
maps of the plane and of the directions, and `W` an open set. If `(f, g)` is in `W` at `y₀` when
`f y₀` lies in the closed set `K`, and `(φ ∘ f, ψ ∘ g)` is in `W` at `y₀` unless `f y₀` is interior
to `K`, then near `y₀` the first is in `W` where `f` lies in `K`, and the second where it does not.
-/
private theorem eventually_mem_of_mem_and_of_notMem {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {K : Set ℂ} (hK : IsClosed K) {W : Set (ℂ × Circle)} (hW : IsOpen W) {f : Y → ℂ}
    {g : Y → Circle} (hf : Continuous f) (hg : Continuous g) {φ : ℂ → ℂ} {ψ : Circle → Circle}
    (hφ : Continuous φ) (hψ : Continuous ψ) (h₁ : f y₀ ∈ K → (f y₀, g y₀) ∈ W)
    (h₂ : f y₀ ∉ interior K → (φ (f y₀), ψ (g y₀)) ∈ W) :
    ∀ᶠ y in 𝓝 y₀, (f y ∈ K → (f y, g y) ∈ W) ∧ (f y ∉ K → (φ (f y), ψ (g y)) ∈ W) := by
  refine Filter.Eventually.and ?_ ?_
  · by_cases hT : f y₀ ∈ K
    · filter_upwards [(hf.prodMk hg).continuousAt.eventually_mem (hW.mem_nhds (h₁ hT))] with y hy _
        using hy
    · filter_upwards [hf.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds hT)] with y hy h
        using (hy h).elim
  · by_cases hi : f y₀ ∈ interior K
    · filter_upwards [hf.continuousAt.eventually_mem (isOpen_interior.mem_nhds hi)] with y hy h
        using (h (interior_subset hy)).elim
    · filter_upwards [((hφ.comp hf).prodMk (hψ.comp hg)).continuousAt.eventually_mem
        (hW.mem_nhds (h₂ hi))] with y hy _ using hy

/-- **Local continuity of the flow.** Every point `a` of the table that is not a vertex has a radius
`r` such that the flow is continuous along the regular states at `(t, z)`, for every `|t| < r` and
every regular state `z` whose position is at distance less than `r` from `a`. -/
private theorem exists_continuousWithinAt_vadd {a : ℂ} (ha : a ∈ T.carrier)
    (hav : a ∉ T.vertexSet) :
    ∃ r > 0, ∀ (t : ℝ) (z : T.PhaseSpace), z ∉ T.singularSet → |t| < r →
      dist (z.position : ℂ) a < r →
      ContinuousWithinAt (fun y : ℝ × T.PhaseSpace => y.1 +ᵥ y.2) (univ ×ˢ T.singularSetᶜ)
        (t, z) := by
  obtain ⟨r, hr, φ, ψ, hφ, hψ, hfix, hloc⟩ := exists_local_unfolding ha hav
  refine ⟨r / 2, half_pos hr, fun t z hz ht hza => ?_⟩
  intro A hA
  obtain ⟨O, hOA, hO, hzO⟩ := mem_nhds_iff.1 hA
  obtain ⟨W, hW, hWO⟩ := exists_isOpen_mk_mem_iff hO
  rw [Filter.mem_map, mem_nhdsWithin_iff_eventually]
  refine PhaseSpace.eventually_nhds_prod_of_forall_mk (PhaseSpace.position_notMem_vertexSet hz)
    fun p hp => ?_
  obtain ⟨x, v⟩ := p
  subst hp
  rw [PhaseSpace.position_mk] at hza
  change dist (x : ℂ) a < r / 2 at hza
  have hx : (x : ℂ) ∈ ball a r := mem_ball.2 (hza.trans (half_lt_self hr))
  have hy : (x : ℂ) + t * (v : ℂ) ∈ ball a r := by
    simpa only [add_halves] using add_mul_mem_ball_add hza ht
  obtain ⟨h₁, h₂⟩ := hloc x v t hz hx hy
  have cx : Continuous fun y : ℝ × (T.carrier × Circle) => (y.2.1 : ℂ) := by fun_prop
  have cv : Continuous fun y : ℝ × (T.carrier × Circle) => y.2.2 := by fun_prop
  have cy : Continuous fun y : ℝ × (T.carrier × Circle) =>
      (y.2.1 : ℂ) + y.1 * (y.2.2 : ℂ) := by fun_prop
  -- It is enough that the relevant one of the two formulas stays in `W`.
  suffices hev : ∀ᶠ y : ℝ × (T.carrier × Circle) in 𝓝 (t, (x, v)),
      ((y.2.1 : ℂ) + y.1 * (y.2.2 : ℂ) ∈ T.carrier →
        ((y.2.1 : ℂ) + y.1 * (y.2.2 : ℂ), y.2.2) ∈ W) ∧
      ((y.2.1 : ℂ) + y.1 * (y.2.2 : ℂ) ∉ T.carrier →
        (φ ((y.2.1 : ℂ) + y.1 * (y.2.2 : ℂ)), ψ y.2.2) ∈ W) by
    filter_upwards [hev, cx.continuousAt.eventually_mem (isOpen_ball.mem_nhds hx),
      cy.continuousAt.eventually_mem (isOpen_ball.mem_nhds hy)]
    rintro ⟨u, x', v'⟩ hW' hx' hy' hreg
    obtain ⟨g₁, g₂⟩ := hloc x' v' u hreg.2 hx' hy'
    refine hOA ?_
    change u +ᵥ PhaseSpace.mk (x', v') ∈ O
    by_cases hT : (x' : ℂ) + u * (v' : ℂ) ∈ T.carrier
    · rw [g₁ hT, hWO]
      exact hW'.1 hT
    · obtain ⟨hm, he⟩ := g₂ hT
      rw [he, hWO]
      exact hW'.2 hT
  have hzO' : t +ᵥ PhaseSpace.mk (x, v) ∈ O := hzO
  refine eventually_mem_of_mem_and_of_notMem T.isClosed_carrier hW cy cv hφ hψ
    (fun hT => (hWO ⟨_, hT⟩ v).1 (h₁ hT ▸ hzO')) fun hi => ?_
  by_cases hT : (x : ℂ) + t * (v : ℂ) ∈ T.carrier
  · -- On the frontier the two formulas agree.
    obtain ⟨hf, hf'⟩ := hfix _ hT hy hi
    change (φ ((x : ℂ) + t * (v : ℂ)), ψ v) ∈ W
    rw [hf]
    refine (hWO ⟨_, hT⟩ (ψ v)).1 ?_
    rw [hf', ← h₁ hT]
    exact hzO'
  · obtain ⟨hm, he⟩ := h₂ hT
    exact (hWO ⟨_, hm⟩ (ψ v)).1 (he ▸ hzO')

/-- Continuity of the flow along the regular states composes in time, by the group law. -/
private theorem continuousWithinAt_vadd_of_sub {z : T.PhaseSpace} {s u : ℝ}
    (hs : ContinuousWithinAt (fun y : ℝ × T.PhaseSpace => y.1 +ᵥ y.2) (univ ×ˢ T.singularSetᶜ)
      (s - u, u +ᵥ z))
    (hu : ContinuousWithinAt (fun y : ℝ × T.PhaseSpace => y.1 +ᵥ y.2) (univ ×ˢ T.singularSetᶜ)
      (u, z)) :
    ContinuousWithinAt (fun y : ℝ × T.PhaseSpace => y.1 +ᵥ y.2) (univ ×ˢ T.singularSetᶜ)
      (s, z) := by
  have h₂ : ContinuousWithinAt (fun y : ℝ × T.PhaseSpace => u +ᵥ y.2)
      (univ ×ˢ T.singularSetᶜ) (s, z) :=
    ContinuousWithinAt.comp (f := fun y : ℝ × T.PhaseSpace => (u, y.2)) (x := (s, z)) hu
      (continuous_const.prodMk continuous_snd).continuousWithinAt
      fun _ hy => ⟨mem_univ _, hy.2⟩
  have h₃ := ContinuousWithinAt.comp
    (f := fun y : ℝ × T.PhaseSpace => (y.1 - u, u +ᵥ y.2)) (x := (s, z)) hs
    ((continuous_fst.sub continuous_const).continuousWithinAt.prodMk h₂)
    fun _ hy => ⟨mem_univ _, mt vadd_mem_singularSet_iff.1 hy.2⟩
  refine h₃.congr (fun y _ => ?_) ?_ <;>
    simp only [Function.comp_apply, ← add_vadd, sub_add_cancel]

/-- **The billiard flow is jointly continuous in time and state on the regular states**, for the
topology of the phase space. -/
theorem continuousOn_vadd :
    ContinuousOn (fun y : ℝ × T.PhaseSpace => y.1 +ᵥ y.2) (univ ×ˢ T.singularSetᶜ) := by
  rintro ⟨t, z⟩ ⟨-, hz⟩
  set S : Set ℝ := {s | ContinuousWithinAt (fun y : ℝ × T.PhaseSpace => y.1 +ᵥ y.2)
    (univ ×ˢ T.singularSetᶜ) (s, z)}
  have hreg (s : ℝ) : s +ᵥ z ∉ T.singularSet := mt vadd_mem_singularSet_iff.1 hz
  -- Near every time, continuity at one time gives continuity at the others, by the group law.
  have key (t₁ : ℝ) : ∃ δ > 0, ∀ u ∈ ball t₁ δ, ∀ s ∈ ball t₁ δ, u ∈ S → s ∈ S := by
    obtain ⟨r, hr, hloc⟩ := exists_continuousWithinAt_vadd (t₁ +ᵥ z).position.property
      (PhaseSpace.position_notMem_vertexSet (hreg t₁))
    refine ⟨r / 2, half_pos hr, fun u hu s hs huS => ?_⟩
    rw [mem_ball] at hu hs
    have hpos : dist ((u +ᵥ z).position : ℂ) (t₁ +ᵥ z).position < r := by
      have h := (lipschitzWith_position_vadd z).dist_le_mul u t₁
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at h
      linarith
    have hsu : |s - u| < r := by
      rw [← Real.dist_eq]
      linarith [dist_triangle_right s u t₁]
    exact continuousWithinAt_vadd_of_sub (hloc (s - u) (u +ᵥ z) (hreg u) hsu hpos) huS
  have hS : IsClopen S := by
    refine ⟨isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun t₁ ht₁ => ?_),
      Metric.isOpen_iff.2 fun t₁ ht₁ => ?_⟩ <;> obtain ⟨δ, hδ, h⟩ := key t₁
    · exact ⟨δ, hδ, fun s hs hsS => ht₁ (h s hs t₁ (mem_ball_self hδ) hsS)⟩
    · exact ⟨δ, hδ, fun s hs => h t₁ (mem_ball_self hδ) s hs ht₁⟩
  have h0 : (0 : ℝ) ∈ S := by
    obtain ⟨r, hr, hloc⟩ := exists_continuousWithinAt_vadd z.position.property
      (PhaseSpace.position_notMem_vertexSet hz)
    exact hloc 0 z hz (by rwa [abs_zero]) (by rwa [dist_self])
  have htS : t ∈ S := by
    rw [hS.eq_univ ⟨0, h0⟩]
    exact mem_univ t
  exact htS

/-- **The billiard flow at a fixed time is continuous on the regular states.** -/
theorem continuousOn_const_vadd (t : ℝ) :
    ContinuousOn (fun z : T.PhaseSpace => t +ᵥ z) T.singularSetᶜ :=
  continuousOn_vadd.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hz => ⟨mem_univ _, hz⟩

/-- **Every state moves continuously in time** in the phase space. -/
theorem continuous_vadd_const (z : T.PhaseSpace) : Continuous fun t : ℝ => t +ᵥ z := by
  by_cases hz : z ∈ T.singularSet
  · simp only [vadd_eq_self_of_mem_singularSet hz]
    exact continuous_const
  · exact continuousOn_vadd.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ⟨mem_univ _, hz⟩

/-- **The billiard flow is discontinuous at singular states.** At a singular state with interior
position the flow at any sufficiently small nonzero time is not continuous. -/
theorem eventually_not_continuousAt_const_vadd {z : T.PhaseSpace} (hz : z ∈ T.singularSet)
    (hzi : (z.position : ℂ) ∈ interior T.carrier) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ¬ ContinuousAt (fun w : T.PhaseSpace => t +ᵥ w) z := by
  induction z using PhaseSpace.ind with | h p
  obtain ⟨x, v⟩ := p
  rw [PhaseSpace.position_mk] at hzi
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior _ hzi
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 (half_pos hr))]
    with t ht0 htr hc
  rw [mem_ball_zero_iff] at htr
  -- The displacement, in the time `t`, of the states with direction `v`.
  have hmk : Continuous fun y : T.carrier => PhaseSpace.mk (y, v) :=
    PhaseSpace.continuous_mk.comp (continuous_id.prodMk continuous_const)
  have hG : ContinuousAt (fun y : T.carrier => dist (t +ᵥ PhaseSpace.mk (y, v)).position y) x :=
    (ContinuousAt.comp (x := x) (f := fun y : T.carrier => PhaseSpace.mk (y, v))
      (PhaseSpace.continuous_position.continuousAt.comp hc) hmk.continuousAt).dist continuousAt_id
  have hG0 : dist (t +ᵥ PhaseSpace.mk (x, v)).position x < |t| := by
    rw [vadd_eq_self_of_mem_singularSet hz, PhaseSpace.position_mk, dist_self]
    exact abs_pos.2 ht0
  obtain ⟨U, hU, hUG⟩ := (mem_nhds_subtype _ _ _).1 (hG.eventually_lt_const hG0)
  obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.1 hU
  obtain ⟨y, ⟨hyV, hyb⟩, -, hy⟩ := T.exists_mk_notMem_singularSet v
    (hV.inter isOpen_ball) ⟨hxV, mem_ball_self (half_pos hr)⟩ hzi
  -- A regular state near `(x, v)` moves the distance `|t|`.
  have hball (u : ℝ) (hu : |u| ≤ |t|) : (y : ℂ) + u * (v : ℂ) ∈ interior T.carrier := by
    rw [Real.norm_eq_abs] at htr
    refine hsub ?_
    simpa only [add_halves] using add_mul_mem_ball_add (mem_ball.1 hyb) (hu.trans_lt htr)
  have hmove := PhaseSpace.vadd_mk_of_forall_mem_interior hy
    (fun u hu => hball u ?_) (interior_subset (hball t le_rfl))
  · have h : dist (t +ᵥ PhaseSpace.mk (y, v)).position y < |t| := hUG (hVU hyV)
    rw [hmove, PhaseSpace.position_mk, Subtype.dist_eq, dist_self_add_left, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.false
  · simpa using abs_sub_left_of_mem_uIcc (uIoo_subset_uIcc_self hu)

end PolygonalTable

end TauCeti
