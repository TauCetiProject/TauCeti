/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Path.Tube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.UnitInterval
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.Flow.ChartContraction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrTarget

/-!
# Tubes around continuous paths

Let `N` be a Hausdorff smooth manifold without boundary, modelled on a finite-dimensional space `E`,
and let `β : ℝ → N` be a continuous path tending to `x` at `-∞` and to `y` at `+∞`. Then the graph
of `β` lies in the image of a tube from `x` to `y`
(`TauCeti.exists_isPathTube_forall_mk_mem_target`): a smooth time-dependent chart of `N`, stationary
near `±∞`, in which `β` is described by a continuous map `ℝ → E`.

The usual argument approximates `β` by a smooth path and takes a tubular neighbourhood of uniform
size for the exponential map of a metric. Here no metric and no approximation is used. A chart ball
`B` at `x` contains `β s` for `s` near `-∞`. It is moved by a smooth family `D s` of diffeomorphisms
of `N` so that `β s ∈ D s '' B` at all times: by compactness `β` runs through finitely many open
sets which some flow contracts into any given neighbourhood of any given one of their points
(`TauCeti.exists_isOpen_forall_exists_flow_mapsTo`), and in each of them the backward flow expands
the moving ball quickly enough to contain the path. The chart ball and the family give the tube,
after a translation in the chart which makes its core end at `y`.

## Main results

* `TauCeti.exists_isPathTube_forall_mk_mem_target`: a continuous path with limits `x` and `y` at
  `-∞` and `+∞` has its graph in the image of a tube from `x` to `y`.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1 and
  Appendix A.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {x y : N} {β : ℝ → N}

/-! ### Moving an open set along a path -/

/-- A smooth family `D` of diffeomorphisms of `N`, equal to the identity for `s ≤ a` and constant
for `s ≥ t`, such that `D s '' B` contains `β s` for every `s ≤ t`. -/
private structure IsMotionAlong (J : ModelWithCorners ℝ E H) (β : ℝ → N) (B : Set N) (a t : ℝ)
    (D : ℝ → N ≃ₘ^∞⟮J, J⟯ N) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun z : ℝ × N ↦ D z.1 z.2
  le : a ≤ t
  eq_refl : ∀ s ≤ a, D s = Diffeomorph.refl J N ∞
  eq_of_le : ∀ s, t ≤ s → D s = D t
  mem_image : ∀ s ≤ t, β s ∈ D s '' B

/-- **Expanding an open set along a path.** Let some smooth flow of `N` contract `W` into every
neighbourhood of `β t`, and let `V` be an open set containing `β t`. For `t < t'` there is a smooth
family of diffeomorphisms, equal to the identity for `s ≤ t` and constant for `s ≥ t'`, which
expands `V` so that it contains `β s` whenever `s ≥ t` and `β s ∈ W`, and all of `W` at time
`t'`. -/
private theorem exists_family_mem_image (hβ : Continuous β) {W V : Set N} {t t' : ℝ} (ht : t < t')
    {ψ : Flow ℝ N} (hψ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun z : ℝ × N ↦ ψ z.1 z.2)
    (hψV : (∃ V' ∈ 𝓝 (β t), ∀ r, 0 ≤ r → MapsTo (ψ r) V' V) ∧ ∀ᶠ r in atTop, MapsTo (ψ r) W V) :
    ∃ D : ℝ → N ≃ₘ^∞⟮J, J⟯ N, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun z : ℝ × N ↦ D z.1 z.2) ∧
      (∀ s ≤ t, D s = Diffeomorph.refl J N ∞) ∧ (∀ s, t' ≤ s → D s = D t') ∧
      (∀ s, t ≤ s → β s ∈ W → β s ∈ D s '' V) ∧ W ⊆ D t' '' V := by
  obtain ⟨⟨V', hV', hV'V⟩, hW⟩ := hψV
  obtain ⟨T, hTW, hT⟩ := (hW.and (eventually_ge_atTop 0)).exists
  -- The path stays in `V'` until some time `t + δ < t'`.
  obtain ⟨ε, hε, hεV'⟩ := Metric.mem_nhds_iff.1 (hβ.continuousAt.preimage_mem_nhds hV')
  set δ := min (ε / 2) (t' - t)
  have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.2 ht)
  -- Flow backwards for a time growing from `0` to `T` over `[t, t + δ]`.
  let r : ℝ → ℝ := fun s ↦ T * Real.smoothTransition ((s - t) / δ)
  have hr : ContDiff ℝ ∞ r :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hr0 (s : ℝ) : 0 ≤ r s := mul_nonneg hT (Real.smoothTransition.nonneg _)
  have hrT {s : ℝ} (hs : t + δ ≤ s) : r s = T := by
    simp only [r]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)), mul_one]
  have hψ' (s : ℝ) : ContMDiff J J ∞ (ψ s) := hψ.curry_right
  let D : ℝ → N ≃ₘ^∞⟮J, J⟯ N := fun s ↦ ψ.toDiffeomorph hψ' (-r s)
  have hD (s : ℝ) (n : N) : D s n = ψ (-r s) n := by simp [D]
  have hmem {s : ℝ} {n : N} (h : ψ (r s) n ∈ V) : n ∈ D s '' V :=
    ⟨_, h, by rw [hD, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]⟩
  have htδ : t + δ ≤ t' := by linarith [min_le_right (ε / 2) (t' - t)]
  refine ⟨D, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs hsW ↦ hmem ?_, fun n hn ↦ hmem ?_⟩
  · simp only [hD]
    exact hψ.comp ((hr.neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · refine Diffeomorph.ext fun n ↦ ?_
    have : r s = 0 := by
      simp only [r]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
        mul_zero]
    rw [hD, this, neg_zero, Flow.map_zero_apply, Diffeomorph.coe_refl, id]
  · simp only [D, hrT (htδ.trans hs), hrT htδ]
  · rcases le_total s (t + δ) with h | h
    · refine hV'V _ (hr0 s) (hεV' ?_)
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left (ε / 2) (t' - t)]
    · rw [hrT h]
      exact hTW hsW
  · rw [hrT htδ]
    exact hTW hn

section Motion

variable {B W : Set N} {a t t' : ℝ} {D : ℝ → N ≃ₘ^∞⟮J, J⟯ N}

/-- Composing a motion of `B` along `β` up to time `t` with a family which is the identity up to
time `t` and expands `D t '' B` along `β` up to time `t'`. -/
private theorem IsMotionAlong.trans (h : IsMotionAlong J β B a t D) (ht : t ≤ t')
    {D' : ℝ → N ≃ₘ^∞⟮J, J⟯ N} (hD' : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun z : ℝ × N ↦ D' z.1 z.2)
    (hrefl : ∀ s ≤ t, D' s = Diffeomorph.refl J N ∞) (heq : ∀ s, t' ≤ s → D' s = D' t')
    (hmem : ∀ s, t ≤ s → s ≤ t' → β s ∈ D' s '' (D t '' B)) :
    IsMotionAlong J β B a t' fun s ↦ (D s).trans (D' s) where
  contMDiff := by
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    exact hD'.comp (contMDiff_fst.prodMk h.contMDiff)
  le := h.le.trans ht
  eq_refl s hs := by
    rw [h.eq_refl s hs, hrefl s (hs.trans h.le)]
    exact Diffeomorph.ext fun _ ↦ rfl
  eq_of_le s hs := by rw [h.eq_of_le s (ht.trans hs), h.eq_of_le t' ht, heq s hs]
  mem_image s hs := by
    rw [Diffeomorph.coe_trans, image_comp]
    rcases le_total s t with hst | hst
    · rw [hrefl s hst, Diffeomorph.coe_refl, image_id]
      exact h.mem_image s hst
    · rw [h.eq_of_le s hst]
      exact hmem s hst hs

/-- **Continuing a motion.** Let some smooth flow of `N` contract `W` into every neighbourhood of
`β t`. A motion of an open set `B` along `β` up to time `t` can be continued to any time `t' > t` up
to which `β` stays in `W`, in such a way that the moved set contains `W` at time `t'`. -/
private theorem IsMotionAlong.exists_extend (h : IsMotionAlong J β B a t D) (hβ : Continuous β)
    (hB : IsOpen B) (ht : t < t') (hW : ∃ ψ : Flow ℝ N,
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun z : ℝ × N ↦ ψ z.1 z.2) ∧
      ∀ V ∈ 𝓝 (β t), (∃ V' ∈ 𝓝 (β t), ∀ r, 0 ≤ r → MapsTo (ψ r) V' V) ∧
        ∀ᶠ r in atTop, MapsTo (ψ r) W V)
    (hβW : ∀ s ∈ Icc t t', β s ∈ W) :
    ∃ D' : ℝ → N ≃ₘ^∞⟮J, J⟯ N, IsMotionAlong J β B a t' D' ∧ W ⊆ D' t' '' B := by
  obtain ⟨ψ, hψ, hψV⟩ := hW
  have hV : D t '' B ∈ 𝓝 (β t) :=
    ((D t).toHomeomorph.isOpenMap _ hB).mem_nhds (h.mem_image t le_rfl)
  obtain ⟨D', hD', hrefl, heq, hmem, hW⟩ := exists_family_mem_image hβ ht hψ (hψV _ hV)
  refine ⟨_, h.trans ht.le hD' hrefl heq fun s hs hs' ↦ hmem s hs (hβW s ⟨hs, hs'⟩), ?_⟩
  rwa [Diffeomorph.coe_trans, image_comp, h.eq_of_le t' ht.le]

end Motion

section Existence

variable [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space N] [IsManifold J ∞ N]

/-- An open set containing the path up to time `a` can be moved along the path up to any time
`b ≥ a`. -/
private theorem exists_isMotionAlong (hβ : Continuous β) {B : Set N} (hB : IsOpen B) {a b : ℝ}
    (hab : a ≤ b) (ha : ∀ s ≤ a, β s ∈ B) :
    ∃ D : ℝ → N ≃ₘ^∞⟮J, J⟯ N, IsMotionAlong J β B a b D := by
  choose W hW hmem hψ using exists_isOpen_forall_exists_flow_mapsTo (I := J) (M := N)
  -- Subdivide `[a, b]` into intervals which the path sends into one of the sets `W q`.
  obtain ⟨t, ht0, htmono, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun q ↦ {s : Icc a b | β s ∈ W q})
    (fun q ↦ (hW q).preimage (hβ.comp continuous_subtypeVal))
    fun s _ ↦ mem_iUnion.2 ⟨β s, hmem _⟩
  have key (n : ℕ) : ∃ D : ℝ → N ≃ₘ^∞⟮J, J⟯ N, IsMotionAlong J β B a (t n) D := by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ Diffeomorph.refl J N ∞, contMDiff_snd, (t 0).property.1, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl, fun s hs ↦ ?_⟩
      rw [Diffeomorph.coe_refl, image_id]
      exact ha s (by simpa [ht0] using hs)
    | succ n ih =>
      obtain ⟨D, hD⟩ := ih
      obtain ⟨q, hq⟩ := ht n
      rcases (htmono n.le_succ).eq_or_lt with h | h
      · exact ⟨D, h ▸ hD⟩
      · have hβW : ∀ s ∈ Icc (t n : ℝ) (t (n + 1)), β s ∈ W q := fun s hs ↦
          hq (a := ⟨s, (t n).property.1.trans hs.1, hs.2.trans (t (n + 1)).property.2⟩) hs
        obtain ⟨D', hD', -⟩ := hD.exists_extend hβ hB (Subtype.coe_lt_coe.2 h)
          (hψ q _ (hβW _ (left_mem_Icc.2 (Subtype.coe_lt_coe.2 h).le))) hβW
        exact ⟨D', hD'⟩
  simpa [hm m le_rfl] using key m

/-- **Moving an open set along a continuous path.** An open neighbourhood `B` of the limit `x` of a
continuous path at `-∞` can be moved by a smooth family `D` of diffeomorphisms, the identity for
`s ≤ a` and constant for `s ≥ b`, so that `β s ∈ D s '' B` for all `s`, and so that the final set
`D b '' B` contains the limit `y` of the path at `+∞`. -/
private theorem exists_family_forall_mem_image (hβ : Continuous β) (hbot : Tendsto β atBot (𝓝 x))
    (htop : Tendsto β atTop (𝓝 y)) {B : Set N} (hB : IsOpen B) (hx : x ∈ B) :
    ∃ a b : ℝ, a < b ∧ ∃ D : ℝ → N ≃ₘ^∞⟮J, J⟯ N,
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun z : ℝ × N ↦ D z.1 z.2) ∧
      (∀ s ≤ a, D s = Diffeomorph.refl J N ∞) ∧ (∀ s, b ≤ s → D s = D b) ∧
      (∀ s, β s ∈ D s '' B) ∧ y ∈ D b '' B := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hbot.eventually_mem (hB.mem_nhds hx))
  obtain ⟨W, hW, hyW, hψ⟩ := exists_isOpen_forall_exists_flow_mapsTo (I := J) y
  obtain ⟨b, hb⟩ := eventually_atTop.1 (htop.eventually_mem (hW.mem_nhds hyW))
  obtain ⟨D, hD⟩ := exists_isMotionAlong (J := J) hβ hB (le_max_left a b) ha
  have hbW : ∀ s, max a b ≤ s → β s ∈ W := fun s hs ↦ hb s ((le_max_right a b).trans hs)
  obtain ⟨D', hD', hWD'⟩ := hD.exists_extend hβ hB (lt_add_one _) (hψ _ (hbW _ le_rfl))
    fun s hs ↦ hbW s hs.1
  refine ⟨a, max a b + 1, by linarith [le_max_left a b], D', hD'.contMDiff, hD'.eq_refl,
    hD'.eq_of_le, fun s ↦ ?_, hWD' hyW⟩
  rcases le_total s (max a b + 1) with h | h
  · exact hD'.mem_image s h
  · rw [hD'.eq_of_le s h]
    exact hWD' (hbW s (by linarith))

end Existence

/-! ### The tube -/

/-- The homeomorphism `(s, v) ↦ (s, v + c s)` of `ℝ × E`, for a continuous path `c` in `E`. -/
private def shear (c : ℝ → E) (hc : Continuous c) : (ℝ × E) ≃ₜ (ℝ × E) where
  toFun z := (z.1, z.2 + c z.1)
  invFun z := (z.1, z.2 - c z.1)
  left_inv z := by simp
  right_inv z := by simp

/-- **The tube of a moving chart.** Let `κ` be a chart of `N` with values in `E`, `D` a smooth
family of diffeomorphisms of `N` and `c` a smooth path in the target of `κ`, both constant for
`s ≤ a` and for `s ≥ b`. Then `(s, v) ↦ (s, D s (κ⁻¹ (v + c s)))` is a tube, whose slice at time `s`
has image `D s '' κ.source`. -/
private theorem exists_isPathTube_of_family [CompleteSpace E] [J.Boundaryless]
    [IsManifold J ∞ N] (κ : PartialDiffeomorph J 𝓘(ℝ, E) N E ∞) {c : ℝ → E}
    (hc : ContDiff ℝ ∞ c) (hcκ : ∀ s, c s ∈ κ.target) {D : ℝ → N ≃ₘ^∞⟮J, J⟯ N}
    (hD : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun z : ℝ × N ↦ D z.1 z.2) {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ s ≤ a, D s = D a ∧ c s = c a) (hb : ∀ s, b ≤ s → D s = D b ∧ c s = c b) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N),
      IsPathTube J (D a (κ.symm (c a))) (D b (κ.symm (c b))) Θ ∧
      ∀ s, ∀ n ∈ D s '' κ.source, (s, n) ∈ Θ.target := by
  set Φ := Diffeomorph.prodCongrRight D hD (by simp)
  set Θ := ((shear c hc.continuous).toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl ℝ).prod κ.symm.toOpenPartialHomeomorph)).trans
      Φ.toHomeomorph.toOpenPartialHomeomorph with hΘ
  have hmem (z : ℝ × E) : z ∈ Θ.source ↔ z.2 + c z.1 ∈ κ.target := by simp [hΘ, shear]
  have hmem' (z : ℝ × N) : z ∈ Θ.target ↔ (Φ.symm z).2 ∈ κ.source := by
    simp [hΘ, shear]
  have happly (z : ℝ × E) : Θ z = Φ (z.1, κ.symm (z.2 + c z.1)) := by simp [hΘ, shear]
  have happly' (z : ℝ × N) : Θ.symm z = (z.1, κ (Φ.symm z).2 - c z.1) := by
    simp [hΘ, shear, Φ]
  -- Both the family and the path are unchanged when the time is truncated to `[a, b]`.
  have hclamp (s : ℝ) : D s = D (max a (min b s)) ∧ c s = c (max a (min b s)) := by
    rcases le_total s a with h | h
    · rw [min_eq_right (h.trans hab), max_eq_left h]
      exact ha s h
    rcases le_total s b with h' | h'
    · rw [min_eq_right h', max_eq_right h]
      exact ⟨rfl, rfl⟩
    · rw [min_eq_left h', max_eq_right hab]
      exact hb s h'
  have hzero (s : ℝ) : (s, (0 : E)) ∈ Θ.source := (hmem _).2 (by simpa using hcκ s)
  have hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c := hc.contMDiff
  refine ⟨Θ, ⟨fun {z} _ ↦ by simp [happly, Φ], ?_, ?_, hzero, a, b, ⟨hab, fun s v ↦ ?_,
    fun {s v} _ ↦ ?_, hzero a, hzero b⟩, by simp [happly, Φ], by simp [happly, Φ]⟩, ?_⟩
  · exact (Φ.contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk (κ.contMDiffOn_invFun.comp
      (contMDiff_snd.add (hc'.comp contMDiff_fst)).contMDiffOn fun z hz ↦ (hmem z).1 hz))).congr
      fun z _ ↦ happly z
  · have hκ : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ (fun z ↦ κ (Φ.symm z).2) Θ.target :=
      κ.contMDiffOn_toFun.comp (contMDiff_snd.comp Φ.symm.contMDiff).contMDiffOn
        fun z hz ↦ (hmem' z).1 hz
    exact (contMDiffOn_fst.prodMk (hκ.sub (hc'.comp contMDiff_fst).contMDiffOn)).congr
      fun z _ ↦ happly' z
  · rw [hmem, hmem, (hclamp s).2]
  · simp [happly, Φ, ← (hclamp s).1, ← (hclamp s).2]
  · rintro s _ ⟨n, hn, rfl⟩
    exact (hmem' _).2 (by simpa [Φ] using hn)

/-- **Tubes exist around every continuous path with limits at `±∞`**: on a Hausdorff smooth manifold
without boundary, modelled on a finite-dimensional space, the graph of a continuous path tending to
`x` at `-∞` and to `y` at `+∞` lies in the image of a tube from `x` to `y`. -/
theorem exists_isPathTube_forall_mk_mem_target [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space N]
    [IsManifold J ∞ N] (hβ : Continuous β) (hbot : Tendsto β atBot (𝓝 x))
    (htop : Tendsto β atTop (𝓝 y)) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N), IsPathTube J x y Θ ∧
      ∀ s, (s, β s) ∈ Θ.target := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- A chart centred at `x`, restricted to a ball.
  let φ := (chartAt H x).centeredPartialDiffeomorph (I := J) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas x) x
  have hxφ : x ∈ φ.source := by simp [φ]
  have hφx : φ x = 0 := (chartAt H x).centeredPartialDiffeomorph_self _ x
  obtain ⟨ρ, hρ, hρφ⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (hφx ▸ φ.map_source hxφ))
  let κ := φ.restrTarget (ball 0 ρ) isOpen_ball
  have hκ : κ.target = ball 0 ρ := by
    rw [φ.restrTarget_target, inter_eq_right.2 hρφ]
  have hxκ : x ∈ κ.source := by
    rw [φ.restrTarget_source]
    exact ⟨hxφ, by simpa [hφx] using hρ⟩
  have hκx : κ x = 0 := by rw [φ.coe_restrTarget, hφx]
  obtain ⟨a, b, hab, D, hD, hDa, hDb, hDβ, y', hy', hDy⟩ :=
    exists_family_forall_mem_image (J := J) hβ hbot htop κ.open_source hxκ
  -- The core of the tube, read in the moving chart, goes from the origin to `κ y'`.
  let c : ℝ → E := fun s ↦ Real.smoothTransition ((s - a) / (b - a)) • κ y'
  have hc : ContDiff ℝ ∞ c :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).smul contDiff_const
  have hca {s : ℝ} (hs : s ≤ a) : c s = 0 := by
    simp only [c]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  have hcb {s : ℝ} (hs : b ≤ s) : c s = κ y' := by
    simp only [c]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), one_smul]
  have hcκ (s : ℝ) : c s ∈ κ.target := by
    have hy'ρ : κ y' ∈ ball 0 ρ := hκ ▸ κ.map_source hy'
    rw [hκ, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
      (mem_ball_zero_iff.1 hy'ρ)
  obtain ⟨Θ, h, hΘ⟩ := exists_isPathTube_of_family κ hc hcκ hD hab.le
    (fun s hs ↦ ⟨by rw [hDa s hs, hDa a le_rfl], by rw [hca hs, hca le_rfl]⟩)
    fun s hs ↦ ⟨hDb s hs, by rw [hcb hs, hcb le_rfl]⟩
  have hxa : D a (κ.symm (c a)) = x := by
    rw [hDa a le_rfl, hca le_rfl, ← hκx]
    exact κ.left_inv hxκ
  have hyb : D b (κ.symm (c b)) = y := by
    rw [hcb le_rfl, ← hDy]
    exact congrArg (D b) (κ.left_inv hy')
  exact ⟨Θ, hxa ▸ hyb ▸ h, fun s ↦ hΘ s _ (hDβ s)⟩

end TauCeti
