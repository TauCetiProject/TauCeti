/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.LowDimTopology.SeifertFibration

/-!
# The standard handlebodies

A handlebody of genus `g` is the orientable compact `3`-manifold obtained from the `3`-ball by
attaching `g` one-handles; equivalently, it is the product `F × [-1, 1]` of the interval with a
compact planar surface `F` of Euler characteristic `1 - g` (Hempel, Chapter 2). This file fixes a
concrete model of the second kind inside `ℂ × ℝ`.

The planar surface `TauCeti.planarSurface g` is the closed disc of radius `g + 1` in `ℂ` with `g`
open discs of radius `1 / 2` removed, centred at the real points `2k + 1 - g` for `k < g`. These
holes are pairwise disjoint and lie in the open disc of radius `g`, so the surface is a closed
disc with `g` holes, of Euler characteristic `1 - g`. The standard handlebody
`TauCeti.handlebody g` is its product with the interval `[-1, 1]`. Its manifold boundary is the
closed orientable surface of genus `g` formed by the two copies of the planar surface and the
annuli over the `g + 1` boundary circles.

Handlebodies are the pieces of a Heegaard splitting of a closed orientable `3`-manifold, and a
subset of a space is a genus-`g` handlebody when it is homeomorphic to `TauCeti.handlebody g`.

## Main definitions

* `TauCeti.planarSurface g`: the closed disc with `g` holes.
* `TauCeti.planarSurface.holeCenter g k`: the centre `2k + 1 - g` of its `k`-th hole.
* `TauCeti.handlebody g`: the standard handlebody of genus `g`, a subset of `ℂ × ℝ`.
* `TauCeti.handlebodyFrontierHomeomorph`: the parametrization of the boundary surface of a
  handlebody in a space by that of the standard handlebody.

## Main results

* `TauCeti.isCompact_handlebody`: the standard handlebodies are compact.
* `TauCeti.isClosed_handlebody`: the standard handlebodies are closed.
* `TauCeti.planarSurface_subset_closure_interior`,
  `TauCeti.closure_interior_handlebody`: the closed disc with `g` holes and the standard handlebody
  are contained in the closure of their interiors.
* `TauCeti.mem_frontier_handlebody_iff`: a point of the handlebody lies on its boundary surface
  exactly when it lies over the boundary of the closed disc with `g` holes or at height `±1`.
* `TauCeti.handlebody_zero`: the genus-zero handlebody is the closed unit ball of `ℂ × ℝ`.
* `TauCeti.nonempty_homeomorph_handlebody_zero`: the closed unit ball of any real normed space of
  dimension three is homeomorphic to the genus-zero handlebody.
* `TauCeti.nonempty_homeomorph_handlebody_one`: the genus-one handlebody is homeomorphic to the
  solid torus `TauCeti.SolidTorus`.

## References

* J. Hempel, *3-Manifolds*, Annals of Mathematics Studies 86, Princeton University Press (1976),
  Chapter 2.
* M. Scharlemann, *Heegaard splittings of compact 3-manifolds*, in *Handbook of Geometric
  Topology*, North-Holland (2002), Section 2.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace TauCeti

/-- The closed disc of radius `g + 1` in `ℂ` with `g` open discs of radius `1 / 2` removed,
centred at the real points `2k + 1 - g` for `k < g`. It is a compact planar surface with
`g + 1` boundary circles. -/
def planarSurface (g : ℕ) : Set ℂ :=
  closedBall 0 (g + 1) \ ⋃ k : Fin g, ball ((2 * k + 1 - g : ℝ) : ℂ) 2⁻¹

namespace planarSurface

/-- The centre `2k + 1 - g` of the `k`-th hole of `TauCeti.planarSurface g`. -/
def holeCenter (g : ℕ) (k : Fin g) : ℝ := 2 * k + 1 - g

theorem holeCenter_def (g : ℕ) (k : Fin g) : holeCenter g k = 2 * k + 1 - g :=
  (rfl)

/-- The centres of the holes lie in the interval `[1 - g, g - 1]`. -/
theorem norm_holeCenter_le {g : ℕ} (k : Fin g) : ‖(holeCenter g k : ℂ)‖ ≤ g - 1 := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le, holeCenter_def]
  constructor <;> linarith

/-- The centres of two distinct holes are at distance at least `2`. -/
theorem two_le_abs_holeCenter_sub {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    2 ≤ |holeCenter g i - holeCenter g j| := by
  have h : (i : ℕ) ≠ j := Fin.val_injective.ne hij
  rcases h.lt_or_gt with h | h
  · have h' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg] <;> simp only [holeCenter_def] <;> linarith
  · have h' : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    rw [abs_of_nonneg] <;> simp only [holeCenter_def] <;> linarith

/-- The centres of two distinct holes are at distance at least `2`, as points of `ℂ`. -/
theorem two_le_norm_holeCenter_sub {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    2 ≤ ‖(holeCenter g i : ℂ) - holeCenter g j‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact two_le_abs_holeCenter_sub hij

/-- Distinct holes have distinct centres. -/
theorem injective_holeCenter {g : ℕ} :
    Function.Injective fun k : Fin g ↦ (holeCenter g k : ℂ) :=
  fun i j hij ↦ by_contra fun h ↦ by
    have := two_le_norm_holeCenter_sub h
    rw [show (holeCenter g i : ℂ) = holeCenter g j from hij, sub_self, norm_zero] at this
    norm_num at this

end planarSurface

open planarSurface

@[simp]
theorem mem_planarSurface {g : ℕ} {z : ℂ} :
    z ∈ planarSurface g ↔ ‖z‖ ≤ g + 1 ∧ ∀ k : Fin g, 2⁻¹ ≤ ‖z - holeCenter g k‖ := by
  simp [planarSurface, dist_eq_norm, holeCenter_def]

/-- A point of the closed disc with `g` holes is not the centre of a hole. -/
theorem ne_holeCenter_of_mem_planarSurface {g : ℕ} {z : ℂ} (hz : z ∈ planarSurface g)
    (k : Fin g) : z ≠ holeCenter g k := fun hzk ↦ by
  have := (mem_planarSurface.1 hz).2 k
  rw [hzk, sub_self, norm_zero] at this
  norm_num at this

/-- A point at distance at most `1 / 2` from the centre of a hole is at distance at least `3 / 2`
from the centre of every other hole. -/
theorem three_halves_le_norm_sub_holeCenter_of_ne {g : ℕ} {z : ℂ} {j k : Fin g} (hjk : j ≠ k)
    (h : ‖z - holeCenter g j‖ ≤ 2⁻¹) : 3 / 2 ≤ ‖z - holeCenter g k‖ := by
  have h2 := two_le_norm_holeCenter_sub hjk
  have := norm_sub_le_norm_sub_add_norm_sub (holeCenter g j : ℂ) z (holeCenter g k)
  rw [norm_sub_rev (holeCenter g j : ℂ) z] at this
  linarith

/-- A point at distance at least `g + 1` from the origin, outside the outer boundary circle or on
it, is at distance at least `2` from the centre of every hole. -/
theorem two_le_norm_sub_holeCenter_of_le_norm {g : ℕ} {z : ℂ} (h : g + 1 ≤ ‖z‖) (k : Fin g) :
    2 ≤ ‖z - holeCenter g k‖ := by
  have := norm_sub_norm_le z (holeCenter g k : ℂ)
  linarith [norm_holeCenter_le k]

/-- A point at distance between `1 / 2` and `1` from the centre of a hole lies in the closed disc
with `g` holes. -/
theorem holeCenter_add_mem_planarSurface {g : ℕ} (k : Fin g) {u : ℂ} (hu₁ : ‖u‖ ≤ 1)
    (hu₂ : 2⁻¹ ≤ ‖u‖) : (holeCenter g k : ℂ) + u ∈ planarSurface g := by
  refine mem_planarSurface.2 ⟨?_, fun j ↦ ?_⟩
  · linarith [norm_add_le (holeCenter g k : ℂ) u, norm_holeCenter_le k]
  · rcases eq_or_ne k j with rfl | hkj
    · simpa using hu₂
    · have h := two_le_norm_holeCenter_sub hkj
      have := norm_sub_norm_le ((holeCenter g k : ℂ) - holeCenter g j) (-u)
      rw [sub_neg_eq_add, sub_add_eq_add_sub, norm_neg] at this
      linarith

/-- The closed disc with `g` holes is compact. -/
theorem isCompact_planarSurface (g : ℕ) : IsCompact (planarSurface g) :=
  (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ ↦ isOpen_ball)

/-- The closed disc with no holes is the closed unit disc. -/
@[simp]
theorem planarSurface_zero : planarSurface 0 = closedBall 0 1 := by
  simp [planarSurface]

/-- The standard handlebody of genus `g`: the product of the closed disc with `g` holes,
`TauCeti.planarSurface g`, with the interval `[-1, 1]`. -/
def handlebody (g : ℕ) : Set (ℂ × ℝ) :=
  planarSurface g ×ˢ Icc (-1) 1

@[simp]
theorem mem_handlebody {g : ℕ} {x : ℂ × ℝ} :
    x ∈ handlebody g ↔ x.1 ∈ planarSurface g ∧ x.2 ∈ Icc (-1) 1 :=
  Iff.rfl

/-- The standard handlebodies are compact. -/
theorem isCompact_handlebody (g : ℕ) : IsCompact (handlebody g) :=
  (isCompact_planarSurface g).prod isCompact_Icc

/-- The standard handlebodies are closed. -/
theorem isClosed_handlebody (g : ℕ) : IsClosed (handlebody g) :=
  (isCompact_handlebody g).isClosed

/-- The genus-zero handlebody is the closed unit ball of `ℂ × ℝ`, for the sup norm. -/
theorem handlebody_zero : handlebody 0 = closedBall 0 1 := by
  rw [handlebody, planarSurface_zero, Prod.zero_eq_mk, ← closedBall_prod_same,
    Real.closedBall_eq_Icc]
  norm_num

/-- **The genus-zero handlebody is a ball.** The closed unit ball of any real normed space of
dimension three is homeomorphic to the genus-zero handlebody. -/
theorem nonempty_homeomorph_handlebody_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : Module.finrank ℝ F = 3) : Nonempty (closedBall (0 : F) 1 ≃ₜ handlebody 0) :=
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  ⟨(closedBallHomeomorphOfFinrankEq (F := ℂ × ℝ) (by simp [hF])).trans
    (Homeomorph.setCongr handlebody_zero.symm)⟩

/-- A point strictly inside the outer boundary circle and strictly outside every hole is an
interior point of the closed disc with `g` holes. -/
theorem mem_interior_planarSurface_of_norm_lt {g : ℕ} {z : ℂ} (h₁ : ‖z‖ < g + 1)
    (h₂ : ∀ k : Fin g, 2⁻¹ < ‖z - holeCenter g k‖) : z ∈ interior (planarSurface g) := by
  refine mem_interior.2 ⟨ball 0 (g + 1) ∩ ⋂ k : Fin g, (closedBall (holeCenter g k : ℂ) 2⁻¹)ᶜ,
    fun w hw ↦ ?_,
    isOpen_ball.inter (isOpen_iInter_of_finite fun _ ↦ isClosed_closedBall.isOpen_compl), ?_⟩
  · simp only [mem_inter_iff, mem_ball_zero_iff, mem_iInter, mem_compl_iff, mem_closedBall,
      dist_eq_norm, not_le] at hw
    exact mem_planarSurface.2 ⟨hw.1.le, fun k ↦ (hw.2 k).le⟩
  · simp only [mem_inter_iff, mem_ball_zero_iff, mem_iInter, mem_compl_iff, mem_closedBall,
      dist_eq_norm, not_le]
    exact ⟨h₁, h₂⟩

/-- A point of the closed disc with `g` holes on its outer boundary circle is not an interior
point. -/
theorem notMem_interior_planarSurface_of_norm_eq {g : ℕ} {z : ℂ} (hz : ‖z‖ = g + 1) :
    z ∉ interior (planarSurface g) := fun h ↦ by
  have hsub : planarSurface g ⊆ closedBall 0 (g + 1) := fun w hw ↦
    mem_closedBall_zero_iff.2 (mem_planarSurface.1 hw).1
  have := interior_mono hsub h
  rw [interior_closedBall _ (by positivity), mem_ball_zero_iff] at this
  linarith

/-- A point of the closed disc with `g` holes on the boundary circle of a hole is not an interior
point. -/
theorem notMem_interior_planarSurface_of_norm_sub_eq {g : ℕ} {z : ℂ} {k : Fin g}
    (hz : ‖z - holeCenter g k‖ = 2⁻¹) : z ∉ interior (planarSurface g) := fun h ↦ by
  have hsub : planarSurface g ⊆ (ball (holeCenter g k : ℂ) 2⁻¹)ᶜ := fun w hw ↦ by
    rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
    exact (mem_planarSurface.1 hw).2 k
  have := interior_mono hsub h
  rw [interior_compl, closure_ball _ (by norm_num), mem_compl_iff, mem_closedBall,
    dist_eq_norm] at this
  exact this hz.le

/-- **The boundary surface of the handlebody.** A point of the handlebody lies on its boundary
surface exactly when its first coordinate is not an interior point of the closed disc with `g`
holes, or its height is `±1`. -/
theorem mem_frontier_handlebody_iff {g : ℕ} {p : ℂ × ℝ} (hp : p ∈ handlebody g) :
    p ∈ frontier (handlebody g) ↔ p.1 ∉ interior (planarSurface g) ∨ 1 ≤ |p.2| := by
  have hH : handlebody g = planarSurface g ×ˢ Icc (-1) 1 :=
    Set.ext fun _ ↦ mem_handlebody.trans mem_prod.symm
  rw [(isClosed_handlebody g).frontier_eq, Set.mem_sdiff, and_iff_right hp, hH, interior_prod_eq,
    interior_Icc, mem_prod, mem_Ioo, ← abs_lt, not_and_or, not_lt]

/-- **The parametrization of the boundary surface of a handlebody in a space.** Let
`e : A ≃ₜ TauCeti.handlebody g` be a homeomorphism from a subset `A` of a space `X`, and let
`T ⊆ A` be the subset corresponding to the boundary surface of the standard handlebody. Then `e⁻¹`
restricts to a homeomorphism from that boundary surface onto `T`. The body is exposed because the
points it computes serve as base points of fundamental groups, whose types depend on them. -/
@[expose]
def handlebodyFrontierHomeomorph {g : ℕ} {X : Type*} [TopologicalSpace X] {A T : Set X}
    (hTA : T ⊆ A) (e : A ≃ₜ handlebody g)
    (hmem : ∀ p : A, (p : X) ∈ T ↔ (e p : ℂ × ℝ) ∈ frontier (handlebody g)) :
    {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)} ≃ₜ T where
  toFun y := ⟨e.symm y, (hmem _).2 (by rw [Homeomorph.apply_symm_apply]; exact y.property)⟩
  invFun p := ⟨e ⟨p, hTA p.property⟩, (hmem ⟨p, hTA p.property⟩).1 p.property⟩
  left_inv y := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem coe_handlebodyFrontierHomeomorph_apply {g : ℕ} {X : Type*} [TopologicalSpace X]
    {A T : Set X} (hTA : T ⊆ A) (e : A ≃ₜ handlebody g)
    (hmem : ∀ p : A, (p : X) ∈ T ↔ (e p : ℂ × ℝ) ∈ frontier (handlebody g))
    (y : {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)}) :
    (handlebodyFrontierHomeomorph hTA e hmem y : X) = e.symm y :=
  rfl

/-- The inverse of the parametrization of the boundary surface reads off the point of the standard
handlebody through `e`. -/
@[simp]
theorem coe_handlebodyFrontierHomeomorph_symm_apply {g : ℕ} {X : Type*} [TopologicalSpace X]
    {A T : Set X} (hTA : T ⊆ A) (e : A ≃ₜ handlebody g)
    (hmem : ∀ p : A, (p : X) ∈ T ↔ (e p : ℂ × ℝ) ∈ frontier (handlebody g)) (p : T) :
    ((handlebodyFrontierHomeomorph hTA e hmem).symm p : handlebody g) =
      e ⟨p, hTA p.property⟩ :=
  rfl

/-- A point of the handlebody at height `1` or `-1`, on its top or bottom face, lies on its boundary
surface. -/
theorem mem_frontier_handlebody_of_abs_eq_one {g : ℕ} {z : ℂ} (hz : z ∈ planarSurface g) {t : ℝ}
    (ht : |t| = 1) : (z, t) ∈ frontier (handlebody g) :=
  (mem_frontier_handlebody_iff (mem_handlebody.2 ⟨hz, abs_le.1 ht.le⟩)).2 (.inr ht.ge)

/-- A point on one of the boundary circles of the closed disc with `g` holes, at any height in
`[-1, 1]`, lies on the boundary surface of the handlebody. -/
theorem mem_frontier_handlebody_of_wall {g : ℕ} {z : ℂ}
    (hw : ‖z‖ = g + 1 ∨ ∃ k : Fin g, ‖z - holeCenter g k‖ = 2⁻¹) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (z, s) ∈ frontier (handlebody g) := by
  have hz : z ∈ planarSurface g := by
    rcases hw with hw | ⟨k, hk⟩
    · exact mem_planarSurface.2 ⟨hw.le, fun k ↦ by
        linarith [two_le_norm_sub_holeCenter_of_le_norm hw.ge k]⟩
    · simpa using holeCenter_add_mem_planarSurface k (u := z - holeCenter g k)
        (by rw [hk]; norm_num) hk.ge
  refine (mem_frontier_handlebody_iff (mem_handlebody.2 ⟨hz, hs⟩)).2 (.inl ?_)
  rcases hw with hw | ⟨k, hk⟩
  · exact notMem_interior_planarSurface_of_norm_eq hw
  · exact notMem_interior_planarSurface_of_norm_sub_eq hk

/-- A point of the boundary surface of height in `(-1, 1)` lies on the outer boundary circle or on
the boundary circle of a hole of the closed disc with `g` holes. -/
theorem norm_eq_or_exists_norm_sub_holeCenter_eq_of_mem_frontier {g : ℕ} {p : ℂ × ℝ}
    (hp : p ∈ frontier (handlebody g)) (hs : |p.2| < 1) :
    ‖p.1‖ = g + 1 ∨ ∃ k : Fin g, ‖p.1 - holeCenter g k‖ = 2⁻¹ := by
  have hpH := (isClosed_handlebody g).frontier_subset hp
  have hF := mem_planarSurface.1 (mem_handlebody.1 hpH).1
  have hint : p.1 ∉ interior (planarSurface g) :=
    ((mem_frontier_handlebody_iff hpH).1 hp).resolve_right (not_le.2 hs)
  by_contra h
  push Not at h
  exact hint (mem_interior_planarSurface_of_norm_lt (lt_of_le_of_ne hF.1 h.1)
    fun k ↦ lt_of_le_of_ne (hF.2 k) (Ne.symm (h.2 k)))

/-- A point of the boundary surface of height in `(-1, 1)` lies on one of the boundary circles of
the closed disc with `g` holes: it is at distance `1 / 2` from the centre of the `k`-th hole, or at
distance at least `3 / 2` from it. -/
theorem norm_sub_holeCenter_eq_or_ge_of_mem_frontier {g : ℕ} {p : ℂ × ℝ}
    (hp : p ∈ frontier (handlebody g)) (hs : |p.2| < 1) (k : Fin g) :
    ‖p.1 - holeCenter g k‖ = 2⁻¹ ∨ 3 / 2 ≤ ‖p.1 - holeCenter g k‖ := by
  rcases norm_eq_or_exists_norm_sub_holeCenter_eq_of_mem_frontier hp hs with h | ⟨j, hj⟩
  · exact .inr (by linarith [two_le_norm_sub_holeCenter_of_le_norm h.ge k])
  · rcases eq_or_ne j k with rfl | hjk
    · exact .inl hj
    · exact .inr (three_halves_le_norm_sub_holeCenter_of_ne hjk hj.le)

/-- Points moved radially off the boundary circle of a hole, away from its centre, are interior
points of the closed disc with `g` holes. -/
private theorem add_smul_sub_holeCenter_mem_interior {g : ℕ} {z : ℂ} {k : Fin g}
    (hk : ‖z - holeCenter g k‖ = 2⁻¹) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    z + t • (z - holeCenter g k) ∈ interior (planarSurface g) := by
  have hn : ‖z + t • (z - holeCenter g k) - holeCenter g k‖ = (1 + t) * 2⁻¹ := by
    rw [show z + t • (z - holeCenter g k) - holeCenter g k = (1 + t) • (z - holeCenter g k) by
      module, norm_smul, hk, Real.norm_of_nonneg (by linarith [ht.1])]
  refine mem_interior_planarSurface_of_norm_lt ?_ fun j ↦ ?_
  · have := norm_le_norm_add_norm_sub' (z + t • (z - holeCenter g k)) (holeCenter g k : ℂ)
    linarith [norm_holeCenter_le k, ht.2]
  · rcases eq_or_ne j k with rfl | hjk
    · rw [hn]
      linarith [ht.1]
    · have := norm_sub_le_norm_sub_add_norm_sub (holeCenter g j : ℂ)
        (z + t • (z - holeCenter g k)) (holeCenter g k)
      rw [norm_sub_rev (holeCenter g j : ℂ) (z + t • (z - holeCenter g k))] at this
      linarith [two_le_norm_holeCenter_sub hjk, ht.2]

/-- Points moved radially inwards off the outer boundary circle, by less than `1`, are interior
points of the closed disc with `g` holes. -/
private theorem sub_smul_mem_interior {g : ℕ} {z : ℂ} (hz : ‖z‖ = g + 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : z - (t * (g + 1 : ℝ)⁻¹) • z ∈ interior (planarSurface g) := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hd : ‖(t * (g + 1 : ℝ)⁻¹) • z‖ = t := by
    rw [norm_smul, hz, Real.norm_of_nonneg (mul_pos ht.1 (inv_pos.2 hg)).le, mul_assoc,
      inv_mul_cancel₀ hg.ne', mul_one]
  refine mem_interior_planarSurface_of_norm_lt ?_ fun k ↦ ?_
  · rw [show z - (t * (g + 1 : ℝ)⁻¹) • z = (1 - t * (g + 1 : ℝ)⁻¹) • z by module, norm_smul, hz]
    have : t * (g + 1 : ℝ)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hg]
      linarith [ht.2]
    rw [Real.norm_of_nonneg (by linarith)]
    nlinarith [ht.1, mul_pos ht.1 (inv_pos.2 hg)]
  · have h₁ := norm_sub_norm_le z (holeCenter g k : ℂ)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub z (z - (t * (g + 1 : ℝ)⁻¹) • z) (holeCenter g k)
    rw [sub_sub_cancel, hd] at h₂
    linarith [norm_holeCenter_le k, ht.2]

/-- Every point of the closed disc with `g` holes is a limit of interior points: a point of a
boundary circle is a limit of points moved radially off that circle into the surface. -/
theorem planarSurface_subset_closure_interior (g : ℕ) :
    planarSurface g ⊆ closure (interior (planarSurface g)) := by
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := mem_planarSurface.1 hz
  -- `z` is a limit of the open segment from `z` to any `w`; choose one inside the interior.
  suffices ∃ w, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • (w - z) ∈ interior (planarSurface g) by
    obtain ⟨w, hw⟩ := this
    refine closure_mono ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ z w))
    rw [openSegment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    exact hw t ht
  by_cases hk : ∃ k, ‖z - holeCenter g k‖ = 2⁻¹
  · -- On the boundary circle of a hole, move radially away from its centre.
    obtain ⟨k, hk⟩ := hk
    exact ⟨z + (z - holeCenter g k), fun t ht ↦ by
      simpa using add_smul_sub_holeCenter_mem_interior hk ht⟩
  push Not at hk
  rcases hz₁.lt_or_eq with hz₁ | hz₁
  · -- An interior point is its own limit.
    have hk' : ∀ k, 2⁻¹ < ‖z - holeCenter g k‖ := fun k ↦ (hz₂ k).lt_of_ne (hk k).symm
    exact ⟨z, fun t _ ↦ by simpa using mem_interior_planarSurface_of_norm_lt hz₁ hk'⟩
  · -- On the outer boundary circle, move radially towards the origin.
    refine ⟨(1 - (g + 1 : ℝ)⁻¹) • z, fun t ht ↦ ?_⟩
    rw [show z + t • ((1 - (g + 1 : ℝ)⁻¹) • z - z) = z - (t * (g + 1 : ℝ)⁻¹) • z by module]
    exact sub_smul_mem_interior hz₁ ht

/-- **The standard handlebody is the closure of its interior** in `ℂ × ℝ`: each point of its
boundary surface is a limit of interior points. -/
theorem closure_interior_handlebody (g : ℕ) :
    closure (interior (handlebody g)) = handlebody g := by
  have hH : handlebody g = planarSurface g ×ˢ Icc (-1) 1 := rfl
  refine (closure_minimal interior_subset (isClosed_handlebody g)).antisymm ?_
  rw [hH, interior_prod_eq, closure_prod_eq, closure_interior_Icc (by norm_num)]
  exact prod_mono (planarSurface_subset_closure_interior g) subset_rfl

/-! ### The genus-one handlebody -/

/-- The closed disc with one hole is the closed annulus `1 / 2 ≤ ‖z‖ ≤ 2`. -/
theorem planarSurface_one : planarSurface 1 = {z : ℂ | 2⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
  ext z
  simp only [mem_planarSurface, Fin.forall_fin_one, holeCenter_def]
  norm_num [and_comm]

/-- A point of the closed disc with one hole is nonzero. -/
private theorem ne_zero_of_mem_planarSurface_one {z : ℂ} (hz : z ∈ planarSurface 1) : z ≠ 0 := by
  rw [planarSurface_one] at hz
  exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hz.1)

/-- The radii `[1 / 2, 2]` of the closed disc with one hole are positive. -/
private theorem pos_of_mem_Icc_inv_two_two {r : ℝ} (hr : r ∈ Icc (2⁻¹ : ℝ) 2) : 0 < r :=
  lt_of_lt_of_le (by norm_num) hr.1

/-- Polar coordinates, restricted from `homeomorphUnitSphereProd ℂ`, identify the closed disc with
one hole with the product of the interval `[1 / 2, 2]` and the circle. -/
private def planarSurfaceOneHomeomorph : planarSurface 1 ≃ₜ Icc (2⁻¹ : ℝ) 2 × Circle :=
  let e : {z : ({0}ᶜ : Set ℂ) | (z : ℂ) ∈ planarSurface 1} ≃ₜ planarSurface 1 :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange <| by
      intro z hz
      exact ⟨⟨z, ne_zero_of_mem_planarSurface_one hz⟩, rfl⟩
  let r : {r : Ioi (0 : ℝ) | (r : ℝ) ∈ Icc (2⁻¹ : ℝ) 2} ≃ₜ Icc (2⁻¹ : ℝ) 2 :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange <| by
      intro r hr
      exact ⟨⟨r, pos_of_mem_Icc_inv_two_two hr⟩, rfl⟩
  e.symm.trans <|
    ((homeomorphUnitSphereProd ℂ).subtype
      (q := fun y ↦ y ∈ (univ : Set (sphere (0 : ℂ) 1)) ×ˢ
        {r : Ioi (0 : ℝ) | (r : ℝ) ∈ Icc (2⁻¹ : ℝ) 2})
      (by intro z; simp [planarSurface_one, homeomorphUnitSphereProd_apply_snd_coe])).trans <|
      (Homeomorph.Set.prod _ _).trans <|
        ((Homeomorph.Set.univ (sphere (0 : ℂ) 1)).prodCongr r).trans (Homeomorph.prodComm _ _)

/-- Polar coordinates on the annulus, and the identity on the interval, identify the genus-one
handlebody with the product of a rectangle and the circle. -/
private def handlebodyOneHomeomorphProd :
    handlebody 1 ≃ₜ (Icc (2⁻¹ : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) × Circle :=
  (Homeomorph.Set.prod (planarSurface 1) (Icc (-1) 1)).trans <|
    (planarSurfaceOneHomeomorph.prodCongr (.refl _)).trans <|
      (Homeomorph.prodAssoc _ _ _).trans <|
        ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)).trans <|
          (Homeomorph.prodAssoc _ _ _).symm.trans <|
            (Homeomorph.Set.prod _ _).symm.prodCongr (.refl _)

/-- **The genus-one handlebody is a solid torus.** The standard handlebody of genus one is
homeomorphic to the solid torus `D² × S¹`. -/
theorem nonempty_homeomorph_handlebody_one : Nonempty (handlebody 1 ≃ₜ SolidTorus) :=
  (nonempty_homeomorph_Icc_prod_closedBall (F := ℂ) (by norm_num : (2⁻¹ : ℝ) < 2)
    (by norm_num : (-1 : ℝ) < 1) (by simp)).map fun e ↦
    handlebodyOneHomeomorphProd.trans (e.prodCongr (.refl Circle))

end TauCeti
