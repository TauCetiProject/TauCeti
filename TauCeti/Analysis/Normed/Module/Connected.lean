/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.AffineSpace.Span
import TauCeti.Topology.ConnectedComponents

/-!
# Connectedness of punctured balls, annuli and thickenings

In an affine space over a real seminormed space of dimension greater than one, removing a countable
set from an open ball of positive radius leaves a path-connected set; in particular so does
removing the centre. This is the local form of Mathlib's
`Set.Countable.isPathConnected_compl_of_one_lt_rank`, to which it reduces through the homeomorphism
`OpenPartialHomeomorph.univBall` of the model vector space onto the ball. The punctured ball is
the local input for showing that removing a discrete set from a connected manifold of dimension
greater than one keeps it connected: through a partial homeomorphism to the affine space, every
point of its source has arbitrarily small neighbourhoods whose punctured versions are connected.
On an open subset of the affine space itself, applying `TauCeti.isPreconnected_compl_of_isDiscrete`
to the open subtype shows that removing a set relatively closed and discrete in `U` from a
preconnected open set `U` keeps it preconnected
(`IsPreconnected.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank`), without manifold machinery.
Likewise an open ball about the origin with a linear subspace of codimension greater than one
removed is path connected, the local form of Mathlib's `isPathConnected_compl_of_one_lt_codim`
(`Submodule.isPathConnected_ball_zero_sdiff_of_one_lt_codim`).

In any real seminormed space, the `δ`-thickening of a preconnected set is again preconnected
(`IsPreconnected.thickening`), because `thickening δ s = s + ball 0 δ` is the continuous sum image
of the product of two preconnected sets. In any real topological vector space, removing a subspace
of codimension at least two from a convex open set leaves it preconnected
(`Convex.isPreconnected_sdiff_of_one_lt_codim`): a radial map built from the gauge of the convex
set carries Mathlib's connected complement of the subspace (`isConnected_compl_of_one_lt_codim`)
onto it. The complement of an affine subspace of codimension at least two in a real topological
affine space is path-connected (`AffineSubspace.isPathConnected_compl_of_one_lt_codim`), the affine
form of Mathlib's `isPathConnected_compl_of_one_lt_codim`.

In a real normed space of dimension greater than one the complement of a countable set `F` is
connected and dense, and it is not contained in a compact set. So a subset of a compact set which is
open and closed at every point outside a closed countable set `F` is contained in `F`
(`Set.Countable.subset_of_forall_mem_nhds_of_forall_mem_closure`). This is an identity principle for
sets, used to show that a set of bad points which propagates away from finitely many exceptional
points is contained in the exceptional ones.

## Main declarations

* `Set.Countable.isPathConnected_ball_sdiff`: an open ball with a countable set removed is path
  connected.
* `TauCeti.isPathConnected_ball_sdiff_singleton`, `TauCeti.isConnected_ball_sdiff_singleton`: a
  punctured open ball is path connected, hence connected.
* `Submodule.isPathConnected_ball_zero_sdiff_of_one_lt_codim`: an open ball about the origin with a
  subspace of codimension greater than one removed is path connected.
* `TauCeti.isPreconnected_setOf_le_norm_sub_le`: closed annuli in real normed spaces of dimension
  at least two are preconnected.
* `TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source`: every point in the
  source of a partial homeomorphism to the affine space has arbitrarily small neighbourhoods whose
  punctured versions are connected.
* `IsPreconnected.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank`: removing a set relatively closed
  and discrete in `U` from a preconnected open subset `U` of a real affine space of dimension
  greater than one keeps it preconnected.
* `IsPreconnected.thickening`: the `δ`-thickening of a preconnected set in a real seminormed space
  is preconnected.
* `Convex.isPreconnected_sdiff_of_one_lt_codim`: removing a subspace of codimension at least two
  from a convex open set of a real topological vector space leaves it preconnected.
* `AffineSubspace.isPathConnected_compl_of_one_lt_codim`: the complement of an affine subspace of
  codimension at least two in a real topological affine space is path-connected.
* `Set.Countable.subset_of_forall_mem_nhds_of_forall_mem_closure`: in a real normed space of
  dimension greater than one, a subset of a compact set which is open and closed off a closed
  countable set `F` is contained in `F`.
* `TauCeti.instConnectedSpaceNonZero`: the nonzero vectors of a nontrivial complex normed space are
  connected, since as a real vector space it has dimension at least two.
-/

public section

open Metric Set Topology
open scoped Pointwise

namespace TauCeti

variable {E P : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace P] [NormedAddTorsor E P]

/-- In an affine space over a real seminormed space of dimension greater than one, an open ball of
positive radius with a countable set removed is path connected. -/
theorem _root_.Set.Countable.isPathConnected_ball_sdiff (h : 1 < Module.rank ℝ E) {s : Set P}
    (hs : s.Countable) (x : P) {r : ℝ} (hr : 0 < r) : IsPathConnected (ball x r \ s) := by
  set e := OpenPartialHomeomorph.univBall x r
  have he : Function.Injective e :=
    e.toPartialEquiv.injective_of_source_eq_univ (OpenPartialHomeomorph.univBall_source x r)
  -- `e` maps the whole vector space onto the ball, so `ball x r \ s` is the image of `(e ⁻¹' s)ᶜ`.
  have hrange : range e = ball x r := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source x r, e.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target x hr]
  rw [← hrange, ← image_compl_preimage]
  exact ((hs.preimage he).isPathConnected_compl_of_one_lt_rank h).image
    (OpenPartialHomeomorph.continuous_univBall x r)

/-- In an affine space over a real seminormed space of dimension greater than one, an open ball of
positive radius with its centre removed is path connected. -/
theorem isPathConnected_ball_sdiff_singleton (h : 1 < Module.rank ℝ E) (x : P) {r : ℝ}
    (hr : 0 < r) : IsPathConnected (ball x r \ {x}) :=
  (countable_singleton x).isPathConnected_ball_sdiff h x hr

/-- In an affine space over a real seminormed space of dimension greater than one, an open ball of
positive radius with its centre removed is connected. -/
theorem isConnected_ball_sdiff_singleton (h : 1 < Module.rank ℝ E) (x : P) {r : ℝ}
    (hr : 0 < r) : IsConnected (ball x r \ {x}) :=
  (isPathConnected_ball_sdiff_singleton h x hr).isConnected

/-- In a real seminormed space, an open ball about the origin with a subspace of codimension
greater than one removed is path connected. -/
theorem _root_.Submodule.isPathConnected_ball_zero_sdiff_of_one_lt_codim {F : Submodule ℝ E}
    (hcodim : 1 < Module.rank ℝ (E ⧸ F)) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : E) r \ F) := by
  -- The radial contraction `v ↦ (r / (1 + ‖v‖)) • v` maps the complement of `F` onto the ball
  -- with `F` removed, since it rescales each vector by a positive factor.
  have himage : (fun v : E ↦ (r / (1 + ‖v‖)) • v) '' (F : Set E)ᶜ = ball 0 r \ F := by
    ext b
    simp only [mem_image, mem_compl_iff, SetLike.mem_coe, mem_sdiff, mem_ball_zero_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hpos : 0 < 1 + ‖v‖ := by positivity
      refine ⟨?_, fun h ↦ hv ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_lt_iff₀ hpos]
        nlinarith [norm_nonneg v]
      · exact (F.smul_mem_iff (by positivity : r / (1 + ‖v‖) ≠ 0)).1 h
    · rintro ⟨hb, hbF⟩
      have hrb : 0 < r - ‖b‖ := sub_pos.2 hb
      refine ⟨(r - ‖b‖)⁻¹ • b, fun h ↦ hbF ?_, ?_⟩
      · exact (F.smul_mem_iff (inv_ne_zero hrb.ne')).1 h
      · have hnorm : 1 + ‖(r - ‖b‖)⁻¹ • b‖ = r / (r - ‖b‖) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrb.le)]
          field_simp
          ring
        rw [hnorm, div_div_cancel₀ hr.ne', smul_inv_smul₀ hrb.ne']
  rw [← himage]
  exact (isPathConnected_compl_of_one_lt_codim hcodim).image
    ((continuous_const.div (continuous_const.add continuous_norm) fun v ↦
      (by positivity : (0 : ℝ) < 1 + ‖v‖).ne').smul
      continuous_id)

/-- If `P` is an affine space over a real seminormed space of dimension greater than one, every
point `x` in the source of a partial homeomorphism `φ : X → P` has arbitrarily small neighbourhoods
`V` with `V \ {x}` connected. -/
theorem exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source
    {X : Type*} [TopologicalSpace X]
    (h : 1 < Module.rank ℝ E) (φ : OpenPartialHomeomorph X P) {x : X} (hx : x ∈ φ.source)
    {U : Set X} (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) := by
  -- The inverse chart carries the balls about `φ x` inside `φ.target` to a basis of `𝓝 x`.
  have hbasis := (nhds_basis_ball.restrict_subset
    (φ.open_target.mem_nhds (φ.map_source hx))).map φ.symm
  rw [φ.symm_map_nhds_eq hx] at hbasis
  obtain ⟨r, ⟨hr, hbt⟩, hrU⟩ := hbasis.mem_iff.1 hU
  have hsdiff : φ.symm '' ball (φ x) r \ {x} = φ.symm '' (ball (φ x) r \ {φ x}) := by
    rw [(φ.symm.injOn.mono hbt).image_sdiff_subset (singleton_subset_iff.2 (mem_ball_self hr)),
      image_singleton, φ.left_inv hx]
  refine ⟨_, hbasis.mem_of_mem ⟨hr, hbt⟩, hrU, ?_⟩
  rw [hsdiff]
  exact (isConnected_ball_sdiff_singleton h (φ x) hr).image _
    (φ.continuousOn_symm.mono (sdiff_subset.trans hbt))

/-- Removing a set relatively closed and discrete in `U` from a preconnected open subset `U` of a
real affine space of dimension greater than one leaves it preconnected. -/
theorem _root_.IsPreconnected.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (h : 1 < Module.rank ℝ E) {U s : Set P} (hUc : IsPreconnected U) (hU : IsOpen U)
    (hs : IsClosed (Subtype.val ⁻¹' s : Set U))
    (hd : IsDiscrete (Subtype.val ⁻¹' s : Set U)) : IsPreconnected (U \ s) :=
  hUc.sdiff_of_isDiscrete hs hd fun x _ _ hW ↦
    exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source h
      ((⟨U, hU⟩ : TopologicalSpace.Opens P).openPartialHomeomorphSubtypeCoe ⟨x⟩)
      (mem_univ x) hW

/-- The `δ`-thickening of a preconnected set in a real seminormed space is preconnected. -/
theorem _root_.IsPreconnected.thickening {s : Set E} (hs : IsPreconnected s) (δ : ℝ) :
    IsPreconnected (thickening δ s) := by
  rw [← add_ball_zero, ← image2_add, ← image_uncurry_prod]
  exact (hs.prod (convex_ball (0 : E) δ).isPreconnected).image _ continuous_add.continuousOn

end TauCeti

namespace TauCeti

section ConvexSdiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- **Removing a subspace of codimension at least two from a convex open set.** If `F` is a
subspace of codimension at least two of a real topological vector space, then removing `F` from a
convex open set `W` leaves it preconnected. After a translation by a point of `W ∩ F`, the set `W`
contains `0`, and the radial map `v ↦ (1 + gauge W v)⁻¹ • v` carries the connected complement of
`F` (`isConnected_compl_of_one_lt_codim`) onto `W \ F`. -/
theorem _root_.Convex.isPreconnected_sdiff_of_one_lt_codim {W : Set E} (hWc : Convex ℝ W)
    (hWo : IsOpen W) {F : Submodule ℝ E} (hF : 1 < Module.rank ℝ (E ⧸ F)) :
    IsPreconnected (W \ F) := by
  rcases (W ∩ F).eq_empty_or_nonempty with h | ⟨p, hpW, hpF⟩
  · rw [(disjoint_iff_inter_eq_empty.2 h).sdiff_eq_left]
    exact hWc.isPreconnected
  -- After translating by `p ∈ W ∩ F`, we may assume that `0 ∈ W`.
  set W' := (p + ·) ⁻¹' W
  have himage : (p + ·) '' (W' \ F) = W \ F := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨w - p, ⟨by simpa [W'] using hw.1,
      fun h ↦ hw.2 ((F.sub_mem_iff_left hpF).1 h)⟩, add_sub_cancel p w⟩⟩
    rintro ⟨v, ⟨hv, hvF⟩, rfl⟩
    exact ⟨hv, fun h ↦ hvF ((F.add_mem_iff_right hpF).1 h)⟩
  have hW'o : IsOpen W' := hWo.preimage (continuous_const_add p)
  have hW'0 : W' ∈ 𝓝 (0 : E) := hW'o.mem_nhds (by simpa [W'] using hpW)
  have hW'c : Convex ℝ W' := hWc.translate_preimage_right p
  have hlt (v : E) : gauge W' v < 1 ↔ v ∈ W' := by
    rw [gauge_lt_one_iff_mem_interior hW'c hW'0, hW'o.interior_eq]
  have hφ : (fun v ↦ (1 + gauge W' v)⁻¹ • v) '' (F : Set E)ᶜ = W' \ F := by
    ext w
    simp only [mem_image, mem_compl_iff, SetLike.mem_coe, Set.mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hpos : 0 < 1 + gauge W' v := by linarith [gauge_nonneg (s := W') v]
      refine ⟨(hlt _).1 ?_, (F.smul_mem_iff (inv_pos.2 hpos).ne').not.2 hv⟩
      rw [gauge_smul_of_nonneg (inv_pos.2 hpos).le, smul_eq_mul, inv_mul_lt_iff₀ hpos]
      linarith
    · rintro ⟨hw, hwF⟩
      have hpos : 0 < 1 - gauge W' w := by linarith [(hlt w).2 hw]
      refine ⟨(1 - gauge W' w)⁻¹ • w, (F.smul_mem_iff (inv_pos.2 hpos).ne').not.2 hwF, ?_⟩
      rw [gauge_smul_of_nonneg (inv_pos.2 hpos).le, smul_eq_mul, smul_smul]
      convert one_smul ℝ w using 2
      field_simp
      ring
  have hcont : Continuous fun v ↦ (1 + gauge W' v)⁻¹ • v :=
    ((continuous_const.add (continuous_gauge hW'c hW'0)).inv₀ fun v ↦
      (add_pos_of_pos_of_nonneg one_pos (gauge_nonneg v)).ne').smul continuous_id
  rw [← himage, ← hφ]
  exact ((isConnected_compl_of_one_lt_codim hF).isPreconnected.image _ hcont.continuousOn).image _
    (continuous_const_add p).continuousOn

end ConvexSdiff

section AffineSubspace

/-- The complement of an affine subspace of codimension at least two of a real topological affine
space is path-connected. The subspace need not be closed. -/
theorem _root_.AffineSubspace.isPathConnected_compl_of_one_lt_codim {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [TopologicalSpace P] [AddTorsor V P] [IsTopologicalAddTorsor P] (S : AffineSubspace ℝ P)
    (hcodim : 1 < Module.rank ℝ (V ⧸ S.direction)) : IsPathConnected (S : Set P)ᶜ := by
  obtain rfl | ⟨p, hp⟩ := S.eq_bot_or_nonempty
  · have : PathConnectedSpace V := IsTopologicalAddGroup.pathConnectedSpace
    let e := Homeomorph.vaddConst (Classical.arbitrary P)
    have : PathConnectedSpace P := e.surjective.pathConnectedSpace e.continuous
    simpa using isPathConnected_univ
  · rw [← AffineSubspace.image_vaddConst_compl_direction hp]
    exact (_root_.isPathConnected_compl_of_one_lt_codim hcodim).image
      (Homeomorph.vaddConst p).continuous

end AffineSubspace

section Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed annulus is preconnected in a real normed space of dimension at least two. -/
theorem isPreconnected_setOf_le_norm_sub_le (hdim : 1 < Module.rank ℝ E)
    (c : E) (a b : ℝ) : IsPreconnected {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} := by
  rcases le_or_gt 0 a with ha | ha
  swap
  · have hball : {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} = closedBall c b := by
      ext x
      simp only [mem_ofPred_eq, mem_closedBall, dist_eq_norm,
        true_and, ha.le.trans (norm_nonneg (x - c))]
    rw [hball]
    exact (convex_closedBall c b).isPreconnected
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hdim)
  let f : E × ℝ → E := fun p ↦ c + p.2 • p.1
  have himage : f '' (sphere (0 : E) 1 ×ˢ Icc a b) =
      {z : E | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b} := by
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, hpt, rfl⟩
      have ht : t ∈ Icc a b := hpt.2
      simpa only [f, mem_ofPred_eq, mem_Icc, add_sub_cancel_left, norm_smul,
        mem_sphere_zero_iff_norm.mp hpt.1, mul_one, Real.norm_of_nonneg (ha.trans ht.1)] using ht
    · intro hx
      rcases eq_or_ne x c with rfl | hx₀
      · obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).mpr zero_le_one
        exact ⟨(p, 0), ⟨hp, by simpa only [mem_ofPred_eq, mem_Icc, sub_self, norm_zero] using hx⟩,
          by simp [f]⟩
      · have hxc := sub_ne_zero.mpr hx₀
        refine ⟨(‖x - c‖⁻¹ • (x - c), ‖x - c‖), ⟨?_, hx⟩, ?_⟩
        · simp [norm_smul, hxc]
        · simp [f, smul_smul, hxc]
  rw [← himage]
  exact ((isPreconnected_sphere hdim (0 : E) 1).prod isPreconnected_Icc).image _
    (by fun_prop : Continuous f).continuousOn

end Annulus

/-- In a real normed space of dimension greater than one, let `F` be a closed countable set and `D`
a subset of a compact set. If `D` is open and closed off `F`, that is, `D` is a neighbourhood of
each of its points outside `F` and contains each point of its closure outside `F`, then
`D ⊆ F`. -/
theorem _root_.Set.Countable.subset_of_forall_mem_nhds_of_forall_mem_closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E) {D F K : Set E}
    (hF : F.Countable) (hFc : IsClosed F) (hK : IsCompact K) (hDK : D ⊆ K)
    (hopen : ∀ x ∈ D, x ∉ F → D ∈ 𝓝 x) (hclosed : ∀ x ∈ closure D, x ∉ F → x ∈ D) : D ⊆ F := by
  by_contra h
  obtain ⟨x₀, h₀, h₀F⟩ := not_subset.1 h
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  have : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  -- The complement of `F` is connected, so it lies in `D`, and hence in `K`.
  have hsub : Fᶜ ⊆ D \ F :=
    (hF.isConnected_compl_of_one_lt_rank hE).isPreconnected.subset_of_closure_inter_subset
      (isOpen_iff_mem_nhds.2 fun x hx ↦ Filter.inter_mem (hopen x hx.1 hx.2)
        (hFc.isOpen_compl.mem_nhds hx.2))
      ⟨x₀, h₀F, h₀, h₀F⟩ fun x hx ↦ ⟨hclosed x (closure_mono sdiff_subset hx.1) hx.2, hx.2⟩
  -- As it is dense, `K` is the whole space.
  refine noncompact_univ E ?_
  rwa [← ((hF.dense_compl ℝ).mono fun x hx ↦ hDK (hsub hx).1).closure_eq,
    hK.isClosed.closure_eq]

/-- The nonzero vectors of a nontrivial complex normed space are connected: as a real vector space
it has dimension at least two. -/
instance instConnectedSpaceNonZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : ConnectedSpace {v : E // v ≠ 0} := by
  have h1 : 1 ≤ Module.rank ℂ E := Cardinal.one_le_iff_pos.mpr rank_pos
  have h : 1 < Module.rank ℝ E := by
    rw [rank_real_of_complex]
    calc (1 : Cardinal) < 2 := Cardinal.one_lt_two
      _ = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * Module.rank ℂ E := by gcongr
  exact isConnected_iff_connectedSpace.mp (isConnected_compl_singleton_of_one_lt_rank h 0)

end TauCeti
