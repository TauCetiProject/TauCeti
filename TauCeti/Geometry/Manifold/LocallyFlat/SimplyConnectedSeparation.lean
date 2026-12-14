/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Manifold.LocallyFlat.Separation
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Circle.Degree

/-!
# Separation by bicollared hypersurfaces in simply connected spaces

In a simply connected, locally path-connected space, a bicollar with a closed band separates
the ends of each transverse segment into distinct components of the complement. A nonempty
collared image therefore has disconnected complement. For a preconnected source,
`TauCeti.IsBicollar.components_of_not_isPreconnected_compl` gives exactly two complementary
components, one on each side, with the collared image as their common boundary.

The proof extends a one-turn circle loop from the collar by a constant and lifts it to the
real line. Between the lift values at the two transverse endpoints is the lift value of the
zero slice.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 15.3.
* DifferentialGeometry formalizes the related
  [circle map](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/DifferentialGeometry/Topology/SphereSeparation/BicollarHomotopy.lean#L72),
  [lift](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/DifferentialGeometry/Topology/SphereSeparation/BicollarHomotopy.lean#L150),
  and [complement components](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/DifferentialGeometry/Topology/SphereSeparation/BicollarComponents.lean#L162).
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Function Real Set Topology

namespace TauCeti.IsBicollar

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {f : N → M} {b : N × ℝ → M}

private theorem exists_circleMap (h : IsBicollar f b)
    (hK : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1))) :
    ∃ g : C(M, Circle), (∀ x : N, ∀ t ∈ Icc (-1 : ℝ) 1,
      g (b (x, t)) = Circle.exp (π * (1 + t))) ∧ g ⁻¹' {Circle.exp π} = range f := by
  let p : N × ℝ → Circle := fun q ↦ Circle.expLoop.extend ((1 + q.2) / 2)
  let g := b.extend p (fun _ ↦ 1)
  have hp : Continuous p :=
    Circle.expLoop.continuous_extend.comp ((continuous_const.add continuous_snd).div_const 2)
  have hb := h.isOpenEmbedding
  have hgb (q : N × ℝ) : g (b q) = p q := hb.injective.extend_apply _ _ _
  have hp₁ (t : ℝ) (ht : t ∉ Icc (-1 : ℝ) 1) (x : N) : p (x, t) = 1 := by
    rcases not_and_or.mp ht with ht | ht
    · exact Circle.expLoop.extend_of_le_zero (by linarith)
    · exact Circle.expLoop.extend_of_one_le (by linarith)
  have hs : mulSupport p ⊆ univ ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, t⟩ ht
    exact ⟨mem_univ _, not_not.mp fun ht' ↦ ht (hp₁ t ht' x)⟩
  have hgs : mulTSupport g ⊆ b '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    hK.closure_subset_iff.mpr (mulSupport_extend_one_subset.trans (image_mono hs))
  have hg : Continuous g := continuous_of_mulTSupport fun y hy ↦ by
    obtain ⟨q, _, rfl⟩ := hgs hy
    rw [← hb.continuousAt_iff, show g ∘ b = p from funext hgb]
    exact hp.continuousAt
  have hband (x : N) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      g (b (x, t)) = Circle.exp (π * (1 + t)) := by
    have ht' : (1 + t) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc
      g (b (x, t)) = Circle.expLoop.extend ((1 + t) / 2) := hgb _
      _ = Circle.exp (2 * π * ((1 + t) / 2)) := by
        rw [Circle.expLoop.extend_apply ht', Circle.expLoop_apply]
      _ = Circle.exp (π * (1 + t)) := by congr 1; ring
  refine ⟨⟨g, hg⟩, hband, ?_⟩
  ext y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hy' : g y = Circle.exp π := by
      simpa only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk] using hy
    have hyv : y ∈ mulSupport g := fun he ↦ Circle.exp_pi_ne_one (hy'.symm.trans he)
    obtain ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩ := hgs ((subset_mulTSupport (f := g)) hyv)
    rw [hband x t ht] at hy'
    have hθ : π * (1 + t) ∈ Icc (0 : ℝ) (2 * π) :=
      ⟨mul_nonneg pi_pos.le (by linarith [ht.1]), by nlinarith [ht.2, pi_pos]⟩
    have hπ : π ∈ Ioo (0 : ℝ) (2 * π) := ⟨pi_pos, by linarith [pi_pos]⟩
    have he := (Circle.exp_eq_exp_iff_of_mem_Icc_of_mem_Ioo (by simp) hθ hπ).1 hy'
    exact h.apply_mem_range_iff.2 (by dsimp; nlinarith [pi_pos])
  · rintro ⟨x, rfl⟩
    rw [← h.apply_zero x]
    exact (hband x 0 (by norm_num)).trans (by simp)

/-- The zero slice of a closed bicollar band is closed. -/
theorem isClosed_range_of_isClosed_band (h : IsBicollar f b)
    (hK : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1))) : IsClosed (range f) := by
  obtain ⟨g, _, hg⟩ := h.exists_circleMap hK
  rw [← hg]
  exact isClosed_singleton.preimage g.continuous

variable [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]

private theorem exists_lift_separating (h : IsBicollar f b)
    (hK : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1))) (x : N) :
    ∃ L : C(M, ℝ), L (b (x, -1)) = 0 ∧ L (b (x, 1)) = 2 * π ∧
      L ⁻¹' {π} ⊆ range f := by
  obtain ⟨g, hg, hmid⟩ := h.exists_circleMap hK
  have hl : (-1 : ℝ) ∈ Icc (-1) 1 := ⟨le_rfl, by norm_num⟩
  have hr : (1 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, le_rfl⟩
  have hzero : Circle.exp 0 = g (b (x, -1)) := by rw [hg _ _ hl]; simp
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    g (b (x, -1)) 0 hzero
  let A := Icc (-1 : ℝ) 1
  let u (t : A) := L (b (x, t))
  let v (t : A) := π * (1 + (t : ℝ))
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hu : Continuous u := L.continuous.comp
    (h.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_subtypeVal))
  have hv : Continuous v :=
    continuous_const.mul (continuous_const.add continuous_subtypeVal)
  have huv : Circle.exp ∘ u = Circle.exp ∘ v := funext fun t ↦
    (congrFun hL (b (x, t))).trans (hg x t t.property)
  have hstart : u ⟨-1, hl⟩ = v ⟨-1, hl⟩ := by simpa [u, v] using hL₀
  have heq := Circle.isCoveringMap_exp.eq_of_comp_eq hu hv huv ⟨-1, hl⟩ hstart
  have hL₁ : L (b (x, 1)) = 2 * π := by
    simpa [u, v, two_mul, mul_add] using congrFun heq ⟨1, hr⟩
  refine ⟨L, hL₀, hL₁, fun y hy ↦ ?_⟩
  have hyπ : L y = π := by simpa only [mem_preimage, mem_singleton_iff] using hy
  rw [← hmid]
  simpa only [mem_preimage, mem_singleton_iff, ← congrFun hL y, comp_apply] using
    congrArg Circle.exp hyπ

private theorem not_subset_compl_range_of_isPreconnected (h : IsBicollar f b)
    (hK : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1))) {s : Set M} (hs : IsPreconnected s)
    (x : N) (hl : b (x, -1) ∈ s) (hr : b (x, 1) ∈ s) : ¬ s ⊆ (range f)ᶜ := by
  obtain ⟨L, hL₀, hL₁, hLπ⟩ := h.exists_lift_separating hK x
  have hπ : π ∈ Icc (L (b (x, -1))) (L (b (x, 1))) := by
    rw [hL₀, hL₁]
    exact ⟨pi_pos.le, by linarith [pi_pos]⟩
  obtain ⟨y, hy, hyL⟩ := hs.intermediate_value hl hr L.continuous.continuousOn hπ
  exact fun hsub ↦ hsub hy (hLπ hyL)

/-- In a simply connected, locally path-connected ambient space, the two ends of a
transverse segment in a closed bicollar band belong to disjoint complementary components. -/
theorem disjoint_connectedComponentIn_compl_range_of_simplyConnectedSpace (h : IsBicollar f b)
    (hK : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1))) (x : N) :
    Disjoint (connectedComponentIn (range f)ᶜ (b (x, 1)))
      (connectedComponentIn (range f)ᶜ (b (x, -1))) := by
  refine disjoint_left.2 fun y hp hm ↦ ?_
  have he := (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hm).symm
  have hl := mem_connectedComponentIn (h.apply_mem_compl_range x (by norm_num : (-1 : ℝ) ≠ 0))
  have hr := mem_connectedComponentIn (h.apply_mem_compl_range x one_ne_zero)
  exact h.not_subset_compl_range_of_isPreconnected hK isPreconnected_connectedComponentIn x
    (he ▸ hl) hr (connectedComponentIn_subset _ _)

/-- The complement of a nonempty bicollared image with a closed band in a simply connected,
locally path-connected ambient space is not preconnected. -/
theorem not_isPreconnected_compl_range_of_simplyConnectedSpace [Nonempty N]
    (h : IsBicollar f b) (hK : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1))) :
    ¬ IsPreconnected (range f)ᶜ := by
  obtain ⟨x⟩ := ‹Nonempty N›
  exact h.not_isPreconnected_compl_range_of_disjoint x
    (h.disjoint_connectedComponentIn_compl_range_of_simplyConnectedSpace hK x)

end TauCeti.IsBicollar
