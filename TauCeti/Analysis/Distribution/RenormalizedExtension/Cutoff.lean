/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Cutoffs for Taylor subtraction along a set

Let `Ω` be an open subset of a normed space `E`, and let `r : E → E` be continuous on `Ω`. Think of
`r` as a retraction onto a submanifold `S`: a constant map, a linear projection, the map
`(x, y) ↦ (y, y)` onto the diagonal, or the retraction of a tubular neighbourhood `Ω`. To extend a
function singular along `S = {x | r x = x}` to a distribution on `Ω`, one subtracts from a test
function `φ` its Taylor polynomials at the points of `S`, and `x ↦ T^k_{r x} φ x` has to be cut off
away from `S`. If `S` is not compact the cutoff `w` cannot have compact support. What is needed is
that `w` is one near `S` and that `w` vanishes at the points `x`, outside a compact subset of `Ω`,
for which `r x` lies in a given compact subset of `Ω`. Then `x ↦ w x * T^k_{r x} φ x` is supported
in a compact subset of `Ω` for every test function `φ` on `Ω`.

## Main declarations

* `Distribution.IsRenormalizationCutoff Ω r w`: `w` is such a cutoff.
* `Distribution.IsRenormalizationCutoff.of_testFunction`: for a constant map `r = a`, the test
  functions equal to one near `a` are cutoffs.
* `Distribution.IsRenormalizationCutoff.exists_pos_forall_norm_sub_lt`: on a compact subset of `Ω`,
  `w` is one on a uniform neighbourhood of `S`.
* `Distribution.exists_isRenormalizationCutoff`: cutoffs exist, for every `r` continuous on `Ω`.

## References

* H. Epstein, V. Glaser, *The role of locality in perturbation theory*, Ann. Inst. H. Poincaré
  Sect. A 19 (1973), 211–295.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] {Ω : Opens E} {r : E → E} {w : E → ℝ}

/-- A **cutoff for Taylor subtraction** along the fixed points of `r` in the open set `Ω`: a
function `w`, continuous on `Ω` and equal to one near every fixed point of `r` in `Ω`, such that for
every compact `K ⊆ Ω` the points `x` with `r x ∈ K` and `w x ≠ 0` lie in a compact subset of `Ω`.
The map `r` is required to be continuous on `Ω`. -/
structure IsRenormalizationCutoff (Ω : Opens E) (r : E → E) (w : E → ℝ) : Prop where
  /-- The map along whose fixed points the subtraction is made is continuous on `Ω`. -/
  continuousOn_map : ContinuousOn r Ω
  /-- A cutoff is continuous on `Ω`. -/
  continuousOn : ContinuousOn w Ω
  /-- A cutoff is one near the fixed points of `r` in `Ω`. -/
  eventually_eq_one : ∀ x ∈ Ω, r x = x → ∀ᶠ y in 𝓝 x, w y = 1
  /-- The part of the support of a cutoff lying over a compact subset of `Ω` is contained in a
  compact subset of `Ω`. -/
  exists_isCompact : ∀ K : Set E, IsCompact K → K ⊆ Ω →
    ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧ ∀ x, r x ∈ K → w x ≠ 0 → x ∈ L

/-- For a constant map `r = a`, a test function on `Ω` equal to one near `a` is a cutoff. -/
theorem IsRenormalizationCutoff.of_testFunction [NormedSpace ℝ E] {n : ℕ∞} {a : E}
    {w : 𝓓^{n}(Ω, ℝ)} (hw : ∀ᶠ x in 𝓝 a, w x = 1) :
    IsRenormalizationCutoff Ω (fun _ ↦ a) w where
  continuousOn_map := continuousOn_const
  continuousOn := w.continuous.continuousOn
  eventually_eq_one := by
    rintro x - rfl
    exact hw
  exists_isCompact _ _ _ := ⟨tsupport w, w.hasCompactSupport, w.tsupport_subset,
    fun _ _ hx ↦ subset_tsupport w hx⟩

/-- Over a compact subset `L` of `Ω`, a cutoff is one at all points `x` closer than some fixed
`δ > 0` to `r x`. -/
theorem IsRenormalizationCutoff.exists_pos_forall_norm_sub_lt (hw : IsRenormalizationCutoff Ω r w)
    {L : Set E} (hL : IsCompact L) (hLΩ : L ⊆ Ω) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ L, ‖x - r x‖ < δ → w x = 1 := by
  -- The points of `L` near which `w` is not identically one form a compact set without fixed
  -- points.
  set A : Set E := L \ interior {x | w x = 1}
  have hA : IsCompact A := hL.diff isOpen_interior
  have hcont : ContinuousOn (fun x ↦ ‖x - r x‖) A :=
    (continuousOn_id.sub (hw.continuousOn_map.mono (sdiff_subset.trans hLΩ))).norm
  have hpos : ∀ x ∈ A, 0 < ‖x - r x‖ := fun x hx ↦ norm_pos_iff.2 <| sub_ne_zero.2 fun h ↦
    hx.2 (mem_interior_iff_mem_nhds.2 (hw.eventually_eq_one x (hLΩ hx.1) h.symm))
  obtain ⟨δ, hδ, hδA⟩ := hA.exists_forall_le' hcont hpos
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun x hx hxδ ↦ ?_⟩
  by_contra h
  exact (hδA x ⟨hx, fun hx' ↦ h (interior_subset hx')⟩).not_gt (hxδ.trans_le (min_le_left _ _))

/-- There is a continuous function `ρ` with values in `[0, 1]`, positive on `Ω`, such that the
closed ball of radius `ρ y` about every `y ∈ Ω` is contained in `Ω`. -/
private theorem exists_continuous_radius (Ω : Opens E) :
    ∃ ρ : E → ℝ, Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x ≤ 1) ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
      ∀ y ∈ Ω, ∀ x, ‖x - y‖ ≤ ρ y → x ∈ Ω := by
  -- Half the distance to the complement of `Ω`, cut off at one.
  set ρ : E → ℝ := fun x ↦ (min 1 (infEDist x (Ω : Set E)ᶜ)).toReal / 2
  have hle (x : E) : min 1 (infEDist x (Ω : Set E)ᶜ) ≤ 1 := min_le_left _ _
  have hfin (x : E) : min 1 (infEDist x (Ω : Set E)ᶜ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle x)
  have hpos (x : E) (hx : x ∈ Ω) : 0 < ρ x := by
    refine half_pos (ENNReal.toReal_pos (lt_min one_pos ?_).ne' (hfin x))
    exact infEDist_pos_iff_notMem_closure.2 (by simpa [Ω.isOpen.isClosed_compl.closure_eq] using hx)
  refine ⟨ρ, (ENNReal.continuousOn_toReal.comp_continuous
    (continuous_const.min continuous_infEDist) hfin).div_const 2, fun x ↦ by positivity,
    fun x ↦ ?_, hpos, fun y hy x hxy ↦ ?_⟩
  · have := ENNReal.toReal_mono ENNReal.one_ne_top (hle x)
    simp only [ENNReal.toReal_one] at this
    simp only [ρ]
    linarith
  · by_contra hx
    have h : ENNReal.ofReal (2 * ρ y) ≤ ENNReal.ofReal ‖x - y‖ := by
      rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal (hfin y), ← dist_eq_norm,
        ← edist_dist, edist_comm]
      exact (min_le_right _ _).trans (infEDist_le_edist_of_mem hx)
    have := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h
    linarith [hpos y hy]

/-- **Cutoffs exist**, for every open set `Ω` and every map `r` continuous on `Ω`. -/
theorem exists_isRenormalizationCutoff [ProperSpace E] (hr : ContinuousOn r Ω) :
    ∃ w, IsRenormalizationCutoff Ω r w := by
  classical
  obtain ⟨ρ, hρ, hρ0, hρ1, hρpos, hmem⟩ := exists_continuous_radius Ω
  -- `t x` vanishes at the fixed points of `r`, and `t x < 1/2` only if `‖x - r x‖ < ρ (r x)`.
  set t : E → ℝ := fun x ↦ ‖x - r x‖ / (ρ (r x) + ‖x - r x‖)
  have hden {x : E} (hx : x ∈ Ω) : 0 < ρ (r x) + ‖x - r x‖ := by
    rcases eq_or_ne (r x) x with h | h
    · simpa [h] using hρpos x hx
    · exact add_pos_of_nonneg_of_pos (hρ0 _) (norm_pos_iff.2 (sub_ne_zero.2 h.symm))
  have hd : ContinuousOn (fun x ↦ ‖x - r x‖) Ω := (continuousOn_id.sub hr).norm
  have ht : ContinuousOn t Ω :=
    hd.div ((hρ.comp_continuousOn hr).add hd) fun x hx ↦ (hden hx).ne'
  set w : E → ℝ := fun x ↦ if x ∈ Ω then max 0 (min 1 (2 - 4 * t x)) else 0
  have hwΩ : EqOn w (fun x ↦ max 0 (min 1 (2 - 4 * t x))) Ω := fun x hx ↦ ite_eq_left hx
  refine ⟨w, hr, ?_, fun x hx hrx ↦ ?_, fun K hK hKΩ ↦ ?_⟩
  · exact ((by fun_prop : Continuous fun s : ℝ ↦ max 0 (min 1 (2 - 4 * s))).comp_continuousOn
      ht).congr hwΩ
  · have h0 : t x < 1 / 4 := by simp [t, hrx]
    filter_upwards [Ω.isOpen.mem_nhds hx,
      (ht.continuousAt (Ω.isOpen.mem_nhds hx)).eventually_lt_const h0] with y hy hty
    have h1 : 1 ≤ 2 - 4 * t y := by linarith
    simp [hwΩ hy, h1]
  · -- The points over `K` lie in the image of a compact set under addition.
    set P : Set (E × E) := {p | p.1 ∈ K ∧ ‖p.2‖ ≤ ρ p.1}
    have hP : IsCompact P := (hK.prod (isCompact_closedBall (0 : E) 1)).of_isClosed_subset
      ((hK.isClosed.preimage continuous_fst).inter
        (isClosed_le continuous_snd.norm (hρ.comp continuous_fst)))
      fun p hp ↦ ⟨hp.1, by simpa using hp.2.trans (hρ1 _)⟩
    refine ⟨(fun p : E × E ↦ p.1 + p.2) '' P, hP.image (by fun_prop), ?_, fun x hxK hwx ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hmem _ (hKΩ hp.1) _ (by simpa using hp.2)
    · have hx : x ∈ Ω := by
        by_contra hx
        exact hwx (ite_eq_right hx)
      refine ⟨(r x, x - r x), ⟨hxK, ?_⟩, by simp⟩
      by_contra! hlt
      refine hwx ((hwΩ hx).trans (max_eq_left ((min_le_right _ _).trans ?_)))
      have : 1 / 2 ≤ t x := by
        rw [div_le_div_iff₀ two_pos (hden hx)]
        linarith
      linarith

end Distribution
