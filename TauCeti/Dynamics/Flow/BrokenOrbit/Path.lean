/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Embedding
public import TauCeti.Topology.PathSpace.Moore
import Mathlib.Topology.UniformSpace.OfCompactT2
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Instances.NNReal.Dist
import TauCeti.Topology.PathSpace.Moore.Equicontinuous
import TauCeti.Topology.PathSpace.Moore.Level

/-!
# The Moore path of a broken orbit

Let `φ` be a flow of `ℝ` on a compact Hausdorff space `X` with finitely many rest points, and let
`f : X → ℝ` be a continuous function that decreases strictly along every orbit that is not a rest
point. A broken orbit from `p` to `q`, parametrized by the values of `f`, is a Moore path of length
`f p - f q` from `p` to `q`: at the time `t` it is at its point of value `f p - t`. This file
constructs this path as a continuous map

  `brokenOrbitSpace φ f c p q → MoorePath X`

on the space of broken orbits (`Flow.brokenOrbitPath`), and shows that it takes the concatenation of
broken orbits to the concatenation of Moore paths. Composed with maps out of `X`, this evaluates
compactified moduli spaces of trajectories into spaces of paths and loops, as in the construction of
the cocycle of Barraud and Cornea.

The space of broken orbits records a broken orbit by its points on the levels `c i` of `f`. The only
assumption on the levels is that they separate the values of `f` at the rest points, so finitely
many levels are enough.

## Proof

The paths of broken orbits are Moore paths `γ` with two properties (`Flow.IsOrbitPath`): at the time
`t` the value of `f` is `f (γ 0) - t`, and the range of `γ` is invariant under the flow. Such a path
passes through each level once, so it is determined by its range. All arguments are about these
paths, and do not mention the components of the broken orbit.

* **Uniqueness.** A point of such a path that is not a rest point lies on an orbit between two rest
  points of the path, and this orbit crosses one of the levels. So the points on the levels
  determine the path at all but finitely many times.
* **Equicontinuity.** All these paths together are uniformly equicontinuous
  (`Flow.uniformEquicontinuous_isOrbitPath`). A short piece of a path either stays near the rest
  points, hence near one rest point since it is connected, or it passes through a point `y` of a
  compact set without rest points. In the second case it is a piece of the orbit of `y` of short
  duration, as `f` decreases along the orbits of such points at a definite rate.
* **Continuity.** By equicontinuity it is enough to know that the point of the path at the time `t`
  depends continuously on the record for a dense set of times. If `f p - t` is not a value at a rest
  point, the point at the time `t` is obtained from a point of the record by flowing until the value
  `f p - t` is reached.

No sequences are extracted, and neither `X` nor the set of levels has to be countable in any sense.

## Main definitions

* `Flow.IsOrbitPath`: the Moore paths parametrized by the values of `f` with invariant range.
* `Flow.brokenOrbitPath`: the map from the space of broken orbits to the space of Moore paths.

## Main results

* `Flow.uniformEquicontinuous_isOrbitPath`: the Moore paths with this property are uniformly
  equicontinuous.
* `Flow.isOrbitPath_brokenOrbitPath`, `Flow.source_brokenOrbitPath`, `Flow.target_brokenOrbitPath`,
  `Flow.coe_apply_mem_range_brokenOrbitPath`, `Flow.eq_brokenOrbitPath`: the path of a broken orbit
  is the unique one from `p` to `q` with this property that contains the points of the record.
* `Flow.brokenOrbitPath_concat`: the path of a concatenation is the concatenation of the paths.
* `Flow.IsBrokenOrbitEmbedding.map_brokenOrbitPath`: an embedding of flows maps the path of a broken
  orbit to the path of its image. So the paths of the concatenations
  `Flow.IsBrokenOrbitEmbedding.concatLeft` and `Flow.IsBrokenOrbitEmbedding.concatRight` with a
  broken orbit of an embedded flow are concatenations of paths too.

## References

* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on trajectories as Moore paths parametrized by the action.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3.
-/

public section

open Filter Function Set Topology Uniformity TauCeti
open scoped NNReal

namespace Flow

variable {X : Type*} [TopologicalSpace X] {φ : _root_.Flow ℝ X} {f : X → ℝ}

/-! ### Moore paths along orbits -/

/-- **Moore paths along orbits, parametrized by the values of `f`.** At the time `t`, up to its
length, the path `γ` is at a point of value `f (γ 0) - t`, and its range is a union of orbits. -/
structure IsOrbitPath (φ : _root_.Flow ℝ X) (f : X → ℝ) (γ : MoorePath X) : Prop where
  /-- At the time `t` the function `f` has decreased by `t`. -/
  apply_eq : ∀ t ≤ γ.length, f (γ t) = f γ.source - t
  /-- The range is a union of orbits. -/
  isInvariant_range : IsInvariant φ (range γ)

/-- The constant path of length zero at a rest point is a path along orbits. -/
theorem isOrbitPath_refl {x : X} (hx : ∀ t, φ t x = x) : IsOrbitPath φ f (MoorePath.refl x) where
  apply_eq t ht := by
    rw [MoorePath.length_refl, nonpos_iff_eq_zero] at ht
    simp [ht]
  isInvariant_range t := by rintro _ ⟨s, rfl⟩; exact ⟨s, by simp [hx]⟩

namespace IsOrbitPath

variable {γ δ : MoorePath X}

/-- Every point of the path is its point at some time up to the length. -/
private theorem exists_le_length {x : X} (hx : x ∈ range γ) : ∃ t ≤ γ.length, γ t = x := by
  rw [← γ.image_Icc_length] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht.2, rfl⟩

/-- The length of the path is the decrease of `f`. -/
theorem coe_length (h : IsOrbitPath φ f γ) : (γ.length : ℝ) = f γ.source - f γ.target := by
  rw [MoorePath.target_def, h.apply_eq _ le_rfl, sub_sub_cancel]

/-- The values of `f` on the path lie between those at its ends. -/
theorem apply_mem_Icc (h : IsOrbitPath φ f γ) {x : X} (hx : x ∈ range γ) :
    f x ∈ Icc (f γ.target) (f γ.source) := by
  obtain ⟨t, ht, rfl⟩ := exists_le_length hx
  have h₁ := h.coe_length
  have h₂ : (t : ℝ) ≤ γ.length := NNReal.coe_le_coe.2 ht
  rw [h.apply_eq t ht]
  exact ⟨by linarith, sub_le_self _ t.coe_nonneg⟩

/-- A point `x` of the path is its point at the time `f (γ 0) - f x`. -/
theorem apply_toNNReal_sub (h : IsOrbitPath φ f γ) {x : X} (hx : x ∈ range γ) :
    γ (f γ.source - f x).toNNReal = x := by
  obtain ⟨t, ht, rfl⟩ := exists_le_length hx
  rw [h.apply_eq t ht, sub_sub_cancel, Real.toNNReal_coe]

/-- The path passes at most once through each level of `f`. -/
theorem injOn_range (h : IsOrbitPath φ f γ) : InjOn f (range γ) := fun x hx y hy hxy ↦ by
  rw [← h.apply_toNNReal_sub hx, hxy, h.apply_toNNReal_sub hy]

/-- The range of a concatenation is the union of the ranges. -/
private theorem range_trans (hγδ : γ.target = δ.source) :
    range (γ.trans δ hγδ) = range γ ∪ range δ := by
  refine (range_subset_iff.2 fun t ↦ ?_).antisymm (union_subset (range_subset_iff.2 fun t ↦ ?_)
    (range_subset_iff.2 fun t ↦ ⟨γ.length + t, MoorePath.trans_apply_length_add ..⟩))
  · rw [MoorePath.trans_apply]
    split_ifs
    exacts [.inl (mem_range_self _), .inr (mem_range_self _)]
  · exact ⟨min t γ.length, by
      rw [MoorePath.trans_apply_of_le _ _ _ (min_le_right _ _), γ.apply_min_length]⟩

/-- Paths along orbits can be put end to end. -/
protected theorem trans (h : IsOrbitPath φ f γ) (h' : IsOrbitPath φ f δ)
    (hγδ : γ.target = δ.source) : IsOrbitPath φ f (γ.trans δ hγδ) where
  apply_eq t ht := by
    rw [MoorePath.source_trans]
    rcases le_total t γ.length with htγ | htγ
    · rw [MoorePath.trans_apply_of_le _ _ _ htγ, h.apply_eq t htγ]
    · obtain ⟨s, rfl⟩ := exists_add_of_le htγ
      rw [MoorePath.length_trans, add_le_add_iff_left] at ht
      rw [MoorePath.trans_apply_length_add, h'.apply_eq s ht, ← hγδ, MoorePath.target_def,
        h.apply_eq _ le_rfl, NNReal.coe_add, sub_sub]
  isInvariant_range t := by
    rw [range_trans]
    exact (h.isInvariant_range t).union_union (h'.isInvariant_range t)

/-- The image of a path along orbits under a map that commutes with the flows and preserves the
functions up to a constant is a path along orbits. -/
protected theorem map {Y : Type*} [TopologicalSpace Y] {ψ : _root_.Flow ℝ Y} {g : Y → ℝ}
    {e : C(X, Y)} {a : ℝ} (h : IsOrbitPath φ f γ) (he : ∀ t x, e (φ t x) = ψ t (e x))
    (hg : ∀ x, g (e x) = f x + a) : IsOrbitPath ψ g (γ.map e) where
  apply_eq t ht := by
    rw [MoorePath.length_map] at ht
    rw [MoorePath.map_apply, MoorePath.source_map, hg, hg, h.apply_eq t ht]
    ring
  isInvariant_range t := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := h.isInvariant_range t (mem_range_self s)
    exact ⟨s', by rw [MoorePath.map_apply, MoorePath.map_apply, hs', he]⟩

/-- If the value of `f` at a point `y` of the path lies between its values at `φ b x` and `φ a x`,
where `x` is a point of the path, then `y` is reached from `x` at a time between `a` and `b`. -/
theorem exists_flow_apply_eq (h : IsOrbitPath φ f γ) (hf : Continuous f) {x y : X}
    (hx : x ∈ range γ) (hy : y ∈ range γ) {a b : ℝ} (hab : a ≤ b)
    (hxy : f y ∈ Icc (f (φ b x)) (f (φ a x))) : ∃ s ∈ Icc a b, φ s x = y := by
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc' hab
    (hf.comp (φ.continuous continuous_id continuous_const)).continuousOn hxy
  exact ⟨s, hs, h.injOn_range (h.isInvariant_range s hx) hy hsy⟩

/-- If `f` decreases by at least `m` along the orbit of `γ r` during the time `τ`, before and after
`γ r`, then the points of `γ` at times at distance less than `m` from `r` are reached from `γ r` in
a time at most `τ`. -/
private theorem exists_flow_apply_eq_of_dist_lt (hγ : IsOrbitPath φ f γ) (hf : Continuous f)
    {m τ : ℝ} (hτ : 0 < τ) {r a : ℝ≥0} (hr : r ≤ γ.length) (ha : a ≤ γ.length)
    (hm : m ≤ f (γ r) - f (φ τ (γ r)) ∧ m ≤ f (φ (-τ) (γ r)) - f (γ r)) (h : dist a r < m) :
    ∃ b ∈ Icc (-τ) τ, φ b (γ r) = γ a := by
  refine hγ.exists_flow_apply_eq hf (mem_range_self r) (mem_range_self a) (by linarith) ?_
  rw [NNReal.dist_eq, abs_lt] at h
  rw [hγ.apply_eq r hr] at hm
  rw [hγ.apply_eq a ha]
  constructor <;> linarith [hm.1, hm.2, h.1, h.2]

end IsOrbitPath

/-! ### Broken orbits as paths along orbits -/

section Exists

variable [T2Space X] (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)
  {p q : X}

include hlt hf

/-- An orbit between two different points is part of a path along orbits between them. -/
private theorem exists_isOrbitPath_of_mem {x : X} (hpq : p ≠ q)
    (hx : x ∈ φ.unstableSet p ∩ φ.stableSet q) :
    ∃ γ, IsOrbitPath φ f γ ∧ γ.source = p ∧ γ.target = q ∧ ∀ t, φ t x ∈ range γ := by
  have hp := mem_unstableSet.1 hx.1
  have hq := mem_stableSet.1 hx.2
  have hφ : Continuous fun t ↦ φ t x := φ.continuous continuous_id continuous_const
  let γ := MoorePath.ofLevel (φ := fun t ↦ f (φ t x)) hφ
    (strictAnti_apply_of_mem_unstableSet_inter_stableSet hlt hpq hx) (hf.comp hφ)
    ((hf.tendsto p).comp hp) ((hf.tendsto q).comp hq) hp hq
  have hs : γ.source = p := MoorePath.source_ofLevel ..
  have ht : γ.target = q := MoorePath.target_ofLevel ..
  have hL : (γ.length : ℝ) = f p - f q := MoorePath.coe_length_ofLevel ..
  have hmem (t : ℝ) : φ t x ∈ range γ := ⟨_, MoorePath.ofLevel_apply_sub ..⟩
  -- The path is at one of its ends or at a point of the orbit.
  have key (t : ℝ≥0) (htL : t ≤ γ.length) : t = 0 ∨ t = γ.length ∨
      ∃ s, f p - f (φ s x) = t ∧ γ t = φ s x := by
    rcases eq_or_ne t 0 with h0 | h0
    · exact .inl h0
    rcases htL.eq_or_lt with h1 | h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (MoorePath.exists_sub_eq_and_ofLevel_apply_eq _ _ _ _ _ _ _ h0
        (hL ▸ NNReal.coe_lt_coe.2 h1)))
  refine ⟨γ, ⟨fun t htL ↦ ?_, fun r ↦ ?_⟩, hs, ht, hmem⟩
  · rcases key t htL with rfl | rfl | ⟨s, hs', hγ⟩
    · rw [← MoorePath.source_def, NNReal.coe_zero, sub_zero]
    · rw [← MoorePath.target_def, hL, hs, ht, sub_sub_cancel]
    · rw [hγ, hs, ← hs', sub_sub_cancel]
  · rintro _ ⟨t, rfl⟩
    rw [← γ.apply_min_length]
    rcases key _ (min_le_right t _) with h | h | ⟨s, -, hγ⟩
    · rw [h, ← MoorePath.source_def, hs, fixed_of_mem_unstableSet hx.1]
      exact hs ▸ MoorePath.source_def γ ▸ mem_range_self _
    · rw [h, ← MoorePath.target_def, ht, fixed_of_mem_stableSet hx.2]
      exact ht ▸ MoorePath.target_def γ ▸ mem_range_self _
    · rw [hγ, ← φ.map_add]
      exact hmem _

/-- **Every broken orbit that starts at a rest point is a path along orbits.** -/
theorem IsBrokenOrbit.exists_isOrbitPath {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X}
    (h : IsBrokenOrbit φ y z) (hy : ∀ t, φ t (y 0) = y 0) :
    ∃ γ, IsOrbitPath φ f γ ∧ γ.source = y 0 ∧ γ.target = y (Fin.last k) ∧
      ∀ j t, φ t (z j) ∈ range γ := by
  induction k with
  | zero => exact ⟨.refl (y 0), isOrbitPath_refl hy, by simp, by simp, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨γ, hγ, hs, ht, hz⟩ := exists_isOrbitPath_of_mem hlt hf (h.ne 0) (h.rel 0)
    obtain ⟨δ, hδ, hs', ht', hz'⟩ := ih h.tail (fixed_of_mem_stableSet (h.rel 0).2)
    have hγδ : γ.target = δ.source := ht.trans hs'.symm
    refine ⟨γ.trans δ hγδ, hγ.trans hδ hγδ, ?_, ?_, fun j t ↦ ?_⟩
    · rw [MoorePath.source_trans, hs, Fin.castSucc_zero]
    · rw [MoorePath.target_trans, ht', Fin.tail, Fin.succ_last]
    · rw [IsOrbitPath.range_trans]
      induction j using Fin.cases with
      | zero => exact .inl (hz t)
      | succ j => exact .inr (hz' j t)

end Exists

/-! ### Equicontinuity -/

section Equicontinuous

variable {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X] {φ : _root_.Flow ℝ X}
  {f : X → ℝ}

omit [T2Space X] in
/-- Points move little under a flow on a compact space during a short time. -/
private theorem exists_pos_forall_mem (φ : _root_.Flow ℝ X) {W : Set (X × X)} (hW : W ∈ 𝓤 X) :
    ∃ τ > 0, ∀ t ∈ Icc (-τ) τ, ∀ x, (x, φ t x) ∈ W := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set X), (x, φ t x) ∈ W := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have hc : Continuous fun z : ℝ × X ↦ (z.2, φ z.1 z.2) :=
      continuous_snd.prodMk (φ.continuous continuous_fst continuous_snd)
    refine hc.continuousAt.eventually (?_ : W ∈ 𝓝 (x, φ 0 x))
    rw [φ.map_zero_apply]
    exact nhds_le_uniformity x hW
  obtain ⟨ε, hε, hεW⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, half_pos hε, fun t ht x ↦ hεW ?_ x (mem_univ x)⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  exact (abs_le.2 ht).trans_lt (half_lt_self hε)

variable (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)

include hlt hf

omit [CompactSpace X] [T2Space X] in
/-- On a compact set without rest points, `f` decreases at a definite rate along the orbits. -/
private theorem exists_pos_forall_le_sub {K : Set X} (hK : IsCompact K)
    (hKφ : ∀ x ∈ K, ¬∀ t, φ t x = x) {τ : ℝ} (hτ : 0 < τ) :
    ∃ m > 0, ∀ x ∈ K, m ≤ f x - f (φ τ x) ∧ m ≤ f (φ (-τ) x) - f x := by
  have hφ (t : ℝ) : Continuous fun x ↦ f (φ t x) :=
    hf.comp (φ.continuous continuous_const continuous_id)
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le'
    (f := fun x ↦ min (f x - f (φ τ x)) (f (φ (-τ) x) - f x)) (a := 0)
    ((hf.sub (hφ τ)).min ((hφ (-τ)).sub hf)).continuousOn fun x hx ↦ by
      have hanti := strictAnti_apply_of_not_forall_eq hlt (hKφ x hx)
      have h₁ := hanti hτ
      have h₂ := hanti (neg_lt_zero.2 hτ)
      simp only [φ.map_zero_apply] at h₁ h₂
      exact lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)
  exact ⟨m, hm, fun x hx ↦ le_min_iff.1 (hmK x hx)⟩

/-- **Moore paths along orbits are uniformly equicontinuous.** On a compact Hausdorff space, let a
flow have finitely many rest points and let the continuous function `f` decrease strictly along all
other orbits. Then all Moore paths along orbits that are parametrized by the values of `f` are
uniformly equicontinuous, whatever their ends and the number of rest points they pass through. -/
theorem uniformEquicontinuous_isOrbitPath (hfin : {x | ∀ t, φ t x = x}.Finite) :
    UniformEquicontinuous fun γ : {γ : MoorePath X // IsOrbitPath φ f γ} ↦ ⇑γ.val := by
  intro U hU
  obtain ⟨W, hW, hWs, hWU⟩ := comp_symm_mem_uniformity_sets hU
  -- Disjoint open neighbourhoods `V x`, small of order `U`, of the rest points `x`.
  obtain ⟨V₀, hV₀, hdisj⟩ := hfin.t2_separation
  let V (x : X) : Set X := V₀ x ∩ interior (SetRel.ball W x)
  have hVo (x : X) : IsOpen (V x) := (hV₀ x).2.inter isOpen_interior
  have hVx (x : X) : x ∈ V x :=
    ⟨(hV₀ x).1, mem_interior_iff_mem_nhds.2 (SetRel.ball_mem_nhds x hW)⟩
  have hVU (x : X) : V x ×ˢ V x ⊆ U := fun y hy ↦
    have h₁ : (y.1, x) ∈ W := interior_subset (s := SetRel.ball W x) hy.1.2
    have h₂ : (y.2, x) ∈ W := interior_subset (s := SetRel.ball W x) hy.2.2
    hWU ⟨x, h₁, hWs.symm _ _ h₂⟩
  -- Away from these neighbourhoods `f` decreases by at least `m` during the time `τ`, in which
  -- points move little.
  obtain ⟨τ, hτ, hτW⟩ := exists_pos_forall_mem φ hW
  obtain ⟨m, hm, hmK⟩ := exists_pos_forall_le_sub hlt hf
    (isOpen_iUnion fun x : {x | ∀ t, φ t x = x} ↦ hVo x).isClosed_compl.isCompact
    (fun x hx h ↦ hx (mem_iUnion.2 ⟨⟨x, h⟩, hVx x⟩)) hτ
  filter_upwards [Metric.dist_mem_uniformity hm] with ⟨s, t⟩ hst ⟨γ, hγ⟩
  -- Both times may be stopped at the length.
  have hst' := (NNReal.dist_min_min_le s t γ.length).trans_lt hst
  simp only
  rw [← γ.apply_min_length s, ← γ.apply_min_length t]
  have hsL := min_le_right s γ.length
  have htL := min_le_right t γ.length
  generalize min s γ.length = s, min t γ.length = t at hst' hsL htL
  by_cases hcov : γ '' uIcc s t ⊆ ⋃ x : {x | ∀ t, φ t x = x}, V x
  · have hs := mem_image_of_mem γ (left_mem_uIcc (a := s) (b := t))
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hcov hs)
    have hsub := (isPreconnected_uIcc.image _ γ.continuous.continuousOn).subset_of_subset_iUnion
      (fun x : {x | ∀ t, φ t x = x} ↦ hVo x)
      (fun x y hxy ↦ (hdisj x.property y.property (Subtype.coe_ne_coe.2 hxy)).mono inter_subset_left
        inter_subset_left) hcov ⟨_, hs, hx⟩
    exact hVU x ⟨hx, hsub (mem_image_of_mem _ right_mem_uIcc)⟩
  -- Otherwise the piece passes through a point `γ r` without rest points nearby.
  · obtain ⟨_, ⟨r, hr, rfl⟩, hrK⟩ := not_subset.1 hcov
    have hrL : r ≤ γ.length := hr.2.trans (max_le hsL htL)
    have hr' : (r : ℝ) ∈ uIcc (s : ℝ) t := NNReal.image_coe_uIcc s t ▸ mem_image_of_mem _ hr
    obtain ⟨b, hb, hbs⟩ := hγ.exists_flow_apply_eq_of_dist_lt hf hτ hrL hsL (hmK _ hrK)
      ((Real.dist_left_le_of_mem_uIcc hr').trans_lt hst')
    obtain ⟨b', hb', hbt⟩ := hγ.exists_flow_apply_eq_of_dist_lt hf hτ hrL htL (hmK _ hrK)
      (((dist_comm _ _).trans_le
        (Real.dist_right_le_of_mem_uIcc hr')).trans_lt hst')
    exact hWU ⟨γ r, hWs.symm _ _ (hbs ▸ hτW b hb _), hbt ▸ hτW b' hb' _⟩

end Equicontinuous

/-! ### The path of a broken orbit -/

section Path

variable {ι : Type*} {c : ι → ℝ} {p q r : X}

/-- The times at which a path along orbits that starts at the value `a` is not at the value of a
rest point are dense. -/
private theorem dense_setOf_forall_ne (hfin : {x | ∀ t, φ t x = x}.Finite) (a : ℝ) :
    Dense {t : ℝ≥0 | ∀ x, (∀ t, φ t x = x) → f x ≠ a - t} := by
  refine (dense_univ.sdiff_finite (hfin.image fun x ↦ (a - f x).toNNReal)).mono ?_
  rintro t ⟨-, ht⟩ x hx hxt
  exact ht ⟨x, hx, by simp only [hxt, sub_sub_cancel, Real.toNNReal_coe]⟩

variable [T2Space X] [CompactSpace X] (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x)
  (hf : Continuous f)
  (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y → ∃ i, c i ∈ Ioo (f x) (f y))
  (hfin : {x | ∀ t, φ t x = x}.Finite)

include hlt hf hsep hfin

/-- On a path along orbits from `p` to `q`, the orbit of every point that is not a rest point
crosses a level between `f q` and `f p`. -/
private theorem IsOrbitPath.exists_apply_flow_eq_level {γ : MoorePath X} (h : IsOrbitPath φ f γ)
    (hp : γ.source = p) (hq : γ.target = q) {x : X} (hx : x ∈ range γ) (hne : ¬∀ t, φ t x = x) :
    ∃ (i : c ⁻¹' Ioo (f q) (f p)) (s : ℝ), f (φ s x) = c i := by
  have hanti := strictAnti_apply_of_not_forall_eq hlt hne
  obtain ⟨y, y', hy, hy', hxy⟩ := exists_mem_unstableSet_inter_stableSet_of_finite hf
    hanti.antitone (fun z hz ↦ by_contra fun hzne ↦ (apply_lt_of_not_forall_eq hlt hzne one_pos).ne
      (hz 1)) hfin
  have hyy' : y ≠ y' := by
    rintro rfl
    have h₁ := le_of_mem_unstableSet_of_antitone hxy.1 hf.continuousAt hanti.antitone
    have h₂ := le_of_mem_stableSet_of_antitone (isInvariant_stableSet φ y 1 hxy.2) hf.continuousAt
      (antitone_apply_of_lt hlt _)
    exact ((h₂.trans_lt (apply_lt_of_not_forall_eq hlt hne one_pos)).trans_le h₁).false
  obtain ⟨i, hi⟩ := hsep y' y hy' hy <|
    have := apply_mem_Ioo_of_mem_unstableSet_inter_stableSet hlt hf hyy' hxy
    this.1.trans this.2
  obtain ⟨s, hs⟩ := exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet_of_continuous hf hxy hi
  have hmem (t : ℝ) := hp ▸ hq ▸ h.apply_mem_Icc (h.isInvariant_range t hx)
  refine ⟨⟨i, ?_⟩, s, hs⟩
  rw [mem_preimage, ← hs]
  exact ⟨(hmem (s + 1)).1.trans_lt (hanti (lt_add_one s)),
    (hanti (sub_one_lt s)).trans_le (hmem (s - 1)).2⟩

/-- **A path along orbits is determined by its ends and its points on separating levels.** -/
theorem IsOrbitPath.eq_of_forall_level {γ δ : MoorePath X} (h : IsOrbitPath φ f γ)
    (h' : IsOrbitPath φ f δ) (hp : γ.source = p) (hq : γ.target = q) (hp' : δ.source = p)
    (hq' : δ.target = q) {w : c ⁻¹' Ioo (f q) (f p) → X} (hw : ∀ i, f (w i) = c i)
    (hγ : ∀ i, w i ∈ range γ) (hδ : ∀ i, w i ∈ range δ) : γ = δ := by
  have hlen : γ.length = δ.length := NNReal.coe_injective <| by
    rw [h.coe_length, h'.coe_length, hp, hq, hp', hq']
  refine MoorePath.ext hlen <| congrFun <| Continuous.ext_on
    (dense_setOf_forall_ne (f := f) hfin (f p)) γ.continuous δ.continuous fun t ht ↦ ?_
  rcases le_total γ.length t with htL | htL
  · rw [γ.apply_of_length_le htL, δ.apply_of_length_le (hlen ▸ htL), hq, hq']
  have hval : f (γ t) = f p - t := hp ▸ h.apply_eq t htL
  obtain ⟨i, s, hs⟩ := h.exists_apply_flow_eq_level hlt hf hsep hfin hp hq (mem_range_self t)
    fun hfix ↦ ht _ hfix hval
  -- The point of `γ` at the time `t` lies on the orbit of `w i`, which is part of `δ` too.
  have hsw : φ s (γ t) = w i :=
    h.injOn_range (h.isInvariant_range s (mem_range_self t)) (hγ i) (hs.trans (hw i).symm)
  have hmem : γ t ∈ range δ := by
    have := h'.isInvariant_range (-s) (hδ i)
    rwa [← hsw, ← φ.map_add, neg_add_cancel, φ.map_zero_apply] at this
  rw [← h'.apply_toNNReal_sub hmem, hval, hp', sub_sub_cancel, Real.toNNReal_coe]

/-- **Paths along orbits depend continuously on their points on separating levels.** -/
theorem continuous_of_isOrbitPath {Z : Type*} [TopologicalSpace Z] {γ : Z → MoorePath X}
    (h : ∀ z, IsOrbitPath φ f (γ z)) (hp : ∀ z, (γ z).source = p) (hq : ∀ z, (γ z).target = q)
    {w : Z → c ⁻¹' Ioo (f q) (f p) → X} (hwc : Continuous w) (hw : ∀ z i, f (w z i) = c i)
    (hmem : ∀ z i, w z i ∈ range (γ z)) : Continuous γ := by
  let := uniformSpaceOfCompactR1 (X := X)
  have hlen (z : Z) : ((γ z).length : ℝ) = f p - f q := by rw [(h z).coe_length, hp, hq]
  have hlen' (z z' : Z) : (γ z).length = (γ z').length :=
    NNReal.coe_injective ((hlen z).trans (hlen z').symm)
  refine MoorePath.continuous_of_equicontinuous
    (continuous_iff_continuousAt.2 fun z ↦
      continuousAt_const.congr (.of_forall fun z' ↦ hlen' z z'))
    ((uniformEquicontinuous_isOrbitPath hlt hf hfin).comp fun z ↦ ⟨γ z, h z⟩).equicontinuous
    (.mono (fun t ht ↦ continuous_iff_continuousAt.2 fun z₀ ↦ ?_)
      (dense_setOf_forall_ne (f := f) hfin (f p)))
  rcases le_total (γ z₀).length t with htL | htL
  · exact continuousAt_const.congr (.of_forall fun z ↦
      ((γ z).apply_of_length_le (hlen' z₀ z ▸ htL)).trans ((hq z).trans (hq z₀).symm) |>.trans
        ((γ z₀).apply_of_length_le htL).symm |>.symm)
  have hval (z : Z) : f (γ z t) = f p - t := hp z ▸ (h z).apply_eq t (hlen' z₀ z ▸ htL)
  have hne : ¬∀ t', φ t' (γ z₀ t) = γ z₀ t := fun hfix ↦ ht _ hfix (hval z₀)
  obtain ⟨i, s, hs⟩ := (h z₀).exists_apply_flow_eq_level hlt hf hsep hfin (hp z₀) (hq z₀)
    (mem_range_self t) hne
  have hsw : φ s (γ z₀ t) = w z₀ i := (h z₀).injOn_range
    ((h z₀).isInvariant_range s (mem_range_self t)) (hmem z₀ i) (hs.trans (hw z₀ i).symm)
  have hflow (a : ℝ) : φ (a + -s) (w z₀ i) = φ a (γ z₀ t) := by
    rw [← hsw, ← φ.map_add, neg_add_cancel_right]
  have hwi : Continuous fun z ↦ w z i := (continuous_apply i).comp hwc
  have hanti := strictAnti_apply_of_not_forall_eq hlt hne
  -- Near `z₀`, the point at the time `t` is reached from `w z i` at a time close to `-s`.
  refine tendsto_iff_forall_eventually_mem.2 fun N hN ↦ ?_
  have hcont : Tendsto (fun x : ℝ × Z ↦ φ x.1 (w x.2 i)) (𝓝 (-s) ×ˢ 𝓝 z₀) (𝓝 (γ z₀ t)) := by
    have hc : Continuous fun x : ℝ × Z ↦ φ x.1 (w x.2 i) :=
      φ.continuous continuous_fst (hwi.comp continuous_snd)
    have := hc.tendsto (-s, z₀)
    have h0 := hflow 0
    rw [zero_add, φ.map_zero_apply] at h0
    rwa [nhds_prod_eq, h0] at this
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hcont hN)
  obtain ⟨ε, hε, hεA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hA
  rw [Real.closedBall_eq_Icc] at hεA
  have hval' (a : ℝ) : Tendsto (fun z ↦ f (φ (a + -s) (w z i))) (𝓝 z₀)
      (𝓝 (f (φ a (γ z₀ t)))) := by
    rw [← hflow a]
    exact (hf.comp (φ.continuous continuous_const hwi)).tendsto z₀
  have h₀ : f (φ 0 (γ z₀ t)) = f p - t := by rw [φ.map_zero_apply, hval]
  filter_upwards [hB, (hval' ε).eventually_lt_const ((hanti hε).trans_eq h₀),
    (hval' (-ε)).eventually_const_lt (h₀.symm.trans_lt (hanti (neg_lt_zero.2 hε)))] with z hz h₁ h₂
  obtain ⟨b, hb, hbz⟩ := (h z).exists_flow_apply_eq hf (hmem z i) (mem_range_self t)
    (a := -ε + -s) (b := ε + -s) (by linarith) (hval z ▸ ⟨h₁.le, h₂.le⟩)
  exact hbz ▸ hAB (mk_mem_prod (hεA ⟨by linarith [hb.1], by linarith [hb.2]⟩) hz)

omit [CompactSpace X] hsep hfin in
/-- Every record of a broken orbit consists of points of a path along orbits. -/
private theorem exists_isOrbitPath_of_mem_brokenOrbitSpace (w : brokenOrbitSpace φ f c p q) :
    ∃ γ, IsOrbitPath φ f γ ∧ γ.source = p ∧ γ.target = q ∧ ∀ i, w.val i ∈ range γ := by
  have hp := left_fixed_of_mem_brokenOrbitSpace w.property
  obtain ⟨-, k, y, z, hb, rfl, rfl, hw⟩ := mem_brokenOrbitSpace.1 w.property
  obtain ⟨γ, hγ, hs, ht, hz⟩ := hb.exists_isOrbitPath hlt hf hp
  refine ⟨γ, hγ, hs, ht, fun i ↦ ?_⟩
  obtain ⟨-, j, t, hjt⟩ := hw i
  exact hjt ▸ hz j t

omit [T2Space X] [CompactSpace X] hlt hf hsep hfin in
/-- The point of a record on the level `c i` has value `c i`. -/
private theorem apply_coe_apply (w : brokenOrbitSpace φ f c p q) (i : c ⁻¹' Ioo (f q) (f p)) :
    f (w.val i) = c i := by
  obtain ⟨-, _, _, _, -, -, -, hw⟩ := mem_brokenOrbitSpace.1 w.property
  exact (hw i).1

/-- **The Moore path of a broken orbit**, parametrized by the values of `f`: the broken orbit from
`p` to `q` is run through at the speed at which `f` decreases, in the time `f p - f q`. It depends
continuously on the record of the broken orbit on levels that separate the values of `f` at the rest
points. -/
noncomputable def brokenOrbitPath : C(brokenOrbitSpace φ f c p q, MoorePath X) where
  toFun w := (exists_isOrbitPath_of_mem_brokenOrbitSpace hlt hf w).choose
  continuous_toFun :=
    have h w := (exists_isOrbitPath_of_mem_brokenOrbitSpace (c := c) (p := p) (q := q) hlt hf
      w).choose_spec
    continuous_of_isOrbitPath hlt hf hsep hfin (fun w ↦ (h w).1) (fun w ↦ (h w).2.1)
      (fun w ↦ (h w).2.2.1) continuous_subtypeVal apply_coe_apply fun w ↦ (h w).2.2.2

private theorem brokenOrbitPath_spec (w : brokenOrbitSpace φ f c p q) :
    IsOrbitPath φ f (brokenOrbitPath hlt hf hsep hfin w) ∧
      (brokenOrbitPath hlt hf hsep hfin w).source = p ∧
      (brokenOrbitPath hlt hf hsep hfin w).target = q ∧
      ∀ i, w.val i ∈ range (brokenOrbitPath hlt hf hsep hfin w) :=
  (exists_isOrbitPath_of_mem_brokenOrbitSpace hlt hf w).choose_spec

/-- The path of a broken orbit is a path along orbits, parametrized by the values of `f`. -/
theorem isOrbitPath_brokenOrbitPath (w : brokenOrbitSpace φ f c p q) :
    IsOrbitPath φ f (brokenOrbitPath hlt hf hsep hfin w) :=
  (brokenOrbitPath_spec hlt hf hsep hfin w).1

/-- The path of a broken orbit from `p` to `q` starts at `p`. -/
@[simp]
theorem source_brokenOrbitPath (w : brokenOrbitSpace φ f c p q) :
    (brokenOrbitPath hlt hf hsep hfin w).source = p :=
  (brokenOrbitPath_spec hlt hf hsep hfin w).2.1

/-- The path of a broken orbit from `p` to `q` ends at `q`. -/
@[simp]
theorem target_brokenOrbitPath (w : brokenOrbitSpace φ f c p q) :
    (brokenOrbitPath hlt hf hsep hfin w).target = q :=
  (brokenOrbitPath_spec hlt hf hsep hfin w).2.2.1

/-- The length of the path of a broken orbit from `p` to `q` is `f p - f q`. -/
@[simp]
theorem length_brokenOrbitPath (w : brokenOrbitSpace φ f c p q) :
    (brokenOrbitPath hlt hf hsep hfin w).length = (f p - f q).toNNReal := by
  rw [← Real.toNNReal_coe (r := MoorePath.length _),
    (isOrbitPath_brokenOrbitPath hlt hf hsep hfin w).coe_length, source_brokenOrbitPath,
    target_brokenOrbitPath]

/-- The path of a broken orbit passes through the points of its record. -/
theorem coe_apply_mem_range_brokenOrbitPath (w : brokenOrbitSpace φ f c p q)
    (i : c ⁻¹' Ioo (f q) (f p)) : w.val i ∈ range (brokenOrbitPath hlt hf hsep hfin w) :=
  (brokenOrbitPath_spec hlt hf hsep hfin w).2.2.2 i

/-- At the time `f p - c i` the path of a broken orbit is at the point of its record on the level
`c i`. -/
@[simp]
theorem brokenOrbitPath_apply_level (w : brokenOrbitSpace φ f c p q)
    (i : c ⁻¹' Ioo (f q) (f p)) :
    brokenOrbitPath hlt hf hsep hfin w (f p - c i).toNNReal = w.val i := by
  have := (isOrbitPath_brokenOrbitPath hlt hf hsep hfin w).apply_toNNReal_sub
    (coe_apply_mem_range_brokenOrbitPath hlt hf hsep hfin w i)
  rwa [source_brokenOrbitPath, apply_coe_apply w i] at this

/-- **The path of a broken orbit is characterized by its record**: it is the only path along orbits
from `p` to `q`, parametrized by the values of `f`, through the points of the record. -/
theorem eq_brokenOrbitPath (w : brokenOrbitSpace φ f c p q) {γ : MoorePath X}
    (h : IsOrbitPath φ f γ) (hp : γ.source = p) (hq : γ.target = q)
    (hw : ∀ i, w.val i ∈ range γ) : γ = brokenOrbitPath hlt hf hsep hfin w :=
  h.eq_of_forall_level hlt hf hsep hfin (isOrbitPath_brokenOrbitPath hlt hf hsep hfin w) hp hq
    (source_brokenOrbitPath hlt hf hsep hfin w) (target_brokenOrbitPath hlt hf hsep hfin w)
    (apply_coe_apply w) hw (coe_apply_mem_range_brokenOrbitPath hlt hf hsep hfin w)

/-- **The path of a concatenation of broken orbits is the concatenation of their paths.** -/
theorem brokenOrbitPath_concat (hr : ∀ i, c i ≠ f r) (u : brokenOrbitSpace φ f c p r)
    (v : brokenOrbitSpace φ f c r q) :
    brokenOrbitPath hlt hf hsep hfin (brokenOrbitSpaceConcat hlt hf hr (u, v)) =
      (brokenOrbitPath hlt hf hsep hfin u).trans (brokenOrbitPath hlt hf hsep hfin v)
        (by rw [target_brokenOrbitPath, source_brokenOrbitPath]) := by
  refine (eq_brokenOrbitPath hlt hf hsep hfin _
    ((isOrbitPath_brokenOrbitPath hlt hf hsep hfin u).trans
      (isOrbitPath_brokenOrbitPath hlt hf hsep hfin v) _) (by simp) (by simp) fun i ↦ ?_).symm
  rw [coe_brokenOrbitSpaceConcat_apply, IsOrbitPath.range_trans]
  exact concatLevelRecords_induction hr u.val v.val (P := fun _ x ↦ x ∈ range _ ∪ range _)
    (fun i ↦ .inl (coe_apply_mem_range_brokenOrbitPath hlt hf hsep hfin u i))
    (fun i ↦ .inr (coe_apply_mem_range_brokenOrbitPath hlt hf hsep hfin v i)) i

end Path

/-! ### Embedded flows -/

namespace IsBrokenOrbitEmbedding

variable {Y ι κ : Type*} [TopologicalSpace Y] {ψ : _root_.Flow ℝ Y} {g : Y → ℝ} {d : κ → ℝ}
  {c : ι → ℝ} {e : Y → X} {j : κ → ι} {a : ℝ} {p q r : Y}
  [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]
  (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
  (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)
  (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y → ∃ i, c i ∈ Ioo (f x) (f y))
  (hfin : {x | ∀ t, φ t x = x}.Finite)
  (hlt' : ∀ y t, 0 < t → ψ t y ≠ y → g (ψ t y) < g y) (hg : Continuous g)
  (hsep' : ∀ x y, (∀ t, ψ t x = x) → (∀ t, ψ t y = y) → g x < g y → ∃ k, d k ∈ Ioo (g x) (g y))
  (hfin' : {y | ∀ t, ψ t y = y}.Finite)

/-- **The path of a broken orbit of an embedded flow is the path of its image.** -/
theorem map_brokenOrbitPath (w : brokenOrbitSpace ψ g d p q) :
    (brokenOrbitPath hlt' hg hsep' hfin' w).map ⟨e, h.isEmbedding.continuous⟩ =
      brokenOrbitPath hlt hf hsep hfin (h.brokenOrbitSpaceHomeomorph p q w) := by
  refine eq_brokenOrbitPath hlt hf hsep hfin _
    ((isOrbitPath_brokenOrbitPath hlt' hg hsep' hfin' w).map (a := a) h.map_flow h.apply_eq)
    (by simp) (by simp) fun ⟨i, hi⟩ ↦ ?_
  obtain ⟨k, rfl⟩ := h.mem_range_of_level_mem_Ioo hi
  rw [coe_brokenOrbitSpaceHomeomorph_apply]
  obtain ⟨t, ht⟩ := coe_apply_mem_range_brokenOrbitPath hlt' hg hsep' hfin' w
    ⟨k, by simpa [h.level_eq, h.apply_eq] using hi⟩
  exact ⟨t, by rw [MoorePath.map_apply, ht, ContinuousMap.coe_mk]⟩

/-- **The path of a concatenation with a broken orbit of the embedded flow in front** is the
concatenation of the image of its path with the path of the second broken orbit. -/
theorem brokenOrbitPath_concatLeft (hr : ∀ i, c i ≠ f (e r)) {x : X}
    (u : brokenOrbitSpace ψ g d p r) (v : brokenOrbitSpace φ f c (e r) x) :
    brokenOrbitPath hlt hf hsep hfin (h.concatLeft hlt hf hr p x (u, v)) =
      ((brokenOrbitPath hlt' hg hsep' hfin' u).map ⟨e, h.isEmbedding.continuous⟩).trans
        (brokenOrbitPath hlt hf hsep hfin v) (by simp) := by
  simp only [h.map_brokenOrbitPath hlt hf hsep hfin, concatLeft_apply, brokenOrbitPath_concat]

/-- **The path of a concatenation with a broken orbit of the embedded flow at the end** is the
concatenation of the path of the first broken orbit with the image of its path. -/
theorem brokenOrbitPath_concatRight (hr : ∀ i, c i ≠ f (e r)) {x : X}
    (u : brokenOrbitSpace φ f c x (e r)) (v : brokenOrbitSpace ψ g d r q) :
    brokenOrbitPath hlt hf hsep hfin (h.concatRight hlt hf hr x q (u, v)) =
      (brokenOrbitPath hlt hf hsep hfin u).trans
        ((brokenOrbitPath hlt' hg hsep' hfin' v).map ⟨e, h.isEmbedding.continuous⟩)
        (by simp) := by
  simp only [h.map_brokenOrbitPath hlt hf hsep hfin, concatRight_apply, brokenOrbitPath_concat]

end IsBrokenOrbitEmbedding

end Flow
