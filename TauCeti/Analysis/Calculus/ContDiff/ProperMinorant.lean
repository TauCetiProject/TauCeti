/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth functions of a proper function below a given function

Let `w` be a real function with compact sublevel sets on a space `B`, for instance a proper function
bounded below, and `m` a positive continuous function on `B`. There is a positive smooth function
`h` on the line such that `h ∘ w` is at most `m`, and so is `|h'| ∘ w`
(`TauCeti.exists_contDiff_forall_le_of_isCompact`). Only the points of a compact set restrict the
values of `h` near a given point of the line. A partition of unity gives a smooth function `g` below
these bounds, and `h` is the average of `g` over unit intervals, whose derivative is the difference
of two values of `g`.

The bounds hold with a margin: at `x` they hold for `h u` and `h' u` for all `u ≥ w x - 1`.
-/

public section

open Set Filter Topology

open scoped Manifold ContDiff

namespace TauCeti

/-- Let `w` be a function with compact sublevel sets and `m` a positive continuous function on a
space `B`. There is a positive smooth function `h` on the line with `h u ≤ m x` and
`|h' u| ≤ m x` whenever `w x ≤ u + 1`. -/
theorem exists_contDiff_forall_le_of_isCompact {B : Type*} [TopologicalSpace B] {w m : B → ℝ}
    (hw : ∀ c, IsCompact {x | w x ≤ c}) (hm : Continuous m) (hm0 : ∀ x, 0 < m x) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ u, 0 < h u) ∧
      ∀ x u, w x ≤ u + 1 → h u ≤ m x ∧ |deriv h u| ≤ m x := by
  have hbound (c : ℝ) : ∃ δ, 0 < δ ∧ ∀ x, w x ≤ c → δ ≤ m x := by
    rcases {x | w x ≤ c}.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx ↦ (eq_empty_iff_forall_notMem.1 he x hx).elim⟩
    · obtain ⟨x₀, -, hx₀⟩ := (hw c).exists_isMinOn hne hm.continuousOn
      exact ⟨m x₀, hm0 x₀, fun x hx ↦ hx₀ hx⟩
  -- A smooth function below `m` on the sublevel sets, and its averages over unit intervals.
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ) (M := ℝ)
    (n := (⊤ : ℕ∞)) (t := fun u ↦ {c : ℝ | 0 < c ∧ ∀ x, w x ≤ u + 2 → c ≤ m x})
    (fun u ↦ OrdConnected.convex ⟨fun a ha b hb c hc ↦
      ⟨ha.1.trans_le hc.1, fun x hx ↦ hc.2.trans (hb.2 x hx)⟩⟩)
    (fun u ↦ by
      obtain ⟨δ, hδ, h⟩ := hbound (u + 3)
      refine ⟨δ, ?_⟩
      filter_upwards [eventually_lt_nhds (lt_add_one u)] with v hv
      exact ⟨hδ, fun x hx ↦ h x (by linarith)⟩)
  have hgs : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 g.contMDiff
  have hint (s t : ℝ) : IntervalIntegrable g MeasureTheory.volume s t :=
    hgs.continuous.intervalIntegrable s t
  let G (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g s
  have hGd (t : ℝ) : HasDerivAt G (g t) t :=
    (hgs.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun t ↦ (hGd t).differentiableAt, by rwa [funext fun t ↦ (hGd t).deriv]⟩
  have hGsub (u : ℝ) : G (u + 1) - G u = ∫ s in u..u + 1, g s :=
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
  refine ⟨fun u ↦ G (u + 1) - G u, (hG.comp (contDiff_id.add contDiff_const)).sub hG,
    fun u ↦ ?_, fun x u hxu ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    rw [hGsub]
    exact intervalIntegral.intervalIntegral_pos_of_pos (hint _ _) (fun s ↦ (hg s).1) (lt_add_one u)
  · dsimp only
    rw [hGsub]
    calc ∫ s in u..u + 1, g s ≤ ∫ _ in u..u + 1, m x :=
          intervalIntegral.integral_mono_on (lt_add_one u).le (hint _ _)
            intervalIntegrable_const fun s hs ↦ (hg s).2 x (by linarith [hs.1])
      _ = m x := by simp
  · have hd : HasDerivAt (fun u ↦ G (u + 1) - G u) (g (u + 1) - g u) u :=
      ((hGd (u + 1)).comp_add_const u 1).sub (hGd u)
    have h₀ := hg u
    have h₁ := hg (u + 1)
    have h₀' := h₀.2 x (by linarith)
    have h₁' := h₁.2 x (by linarith)
    rw [hd.deriv, abs_le]
    exact ⟨by linarith [h₁.1], by linarith [h₀.1]⟩

end TauCeti
