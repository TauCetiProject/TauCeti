/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.Analysis.Convex.EffectiveDomain.Basic
public import TauCeti.Analysis.Convex.Intrinsic
import Mathlib.Tactic.Linarith

/-!
# Continuity of convex and strongly convex functions

A function `Φ : ℝ → ℝ` that is convex and monotone on `[a, ∞)` is continuous there, including at
the endpoint `a` (`ConvexOn.continuousOn_Ici_of_monotoneOn`). Convexity alone gives continuity on
`(a, ∞)`; monotonicity squeezes `Φ` at `a` between `Φ a` and the chord from `a` to `a + 1`.

A function that is strongly convex on an open subset of a finite-dimensional real inner product
space, with a modulus of either sign, is continuous there (`StrongConvexOn.continuousOn`): it
differs from a convex function by a multiple of `‖x‖ ^ 2`.

For an `EReal`-valued function with convex real epigraph on a finite-dimensional real normed
space, `TauCeti.continuousWithinAt_affineSpan_of_mem_intrinsicInterior` gives continuity on the
relative interior of its effective domain, relative to the affine span of that domain. Its proof
is adapted from B. Braams, `lean-CKMA`, `CKMA/Analysis/Convex/Duality/SumIntrinsic.lean`. It
uses `Convex.apply_eq_bot_of_mem_intrinsicInterior`: on any real topological vector space, such a
function that takes the value `⊥` somewhere is `⊥` on the whole relative interior of its
effective domain (Rockafellar, *Convex Analysis*, Theorem 7.2).
-/

public section

open Set Filter

open scoped Topology

namespace ConvexOn

/-- A monotone function that is convex on `[a, ∞)` is continuous there, including at `a`. -/
theorem continuousOn_Ici_of_monotoneOn {a : ℝ} {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Ici a) Φ)
    (hΦm : MonotoneOn Φ (Ici a)) : ContinuousOn Φ (Ici a) := by
  refine hΦ.continuousOn_Ici ?_
  have hub : Tendsto (fun t : ℝ ↦ Φ a + (t - a) * (Φ (a + 1) - Φ a)) (𝓝[Ici a] a)
      (𝓝 (Φ a)) := by
    have hc : Continuous fun t : ℝ ↦ Φ a + (t - a) * (Φ (a + 1) - Φ a) := by fun_prop
    simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hΦm (mem_Ici.2 le_rfl) ht ht
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one a))] with t ht ht1
    have h := hΦ.2 (mem_Ici.2 le_rfl) (mem_Ici.2 (lt_add_one a).le)
      (sub_nonneg.2 (sub_le_iff_le_add'.2 (mem_Iic.1 ht1))) (sub_nonneg.2 (mem_Ici.1 ht))
      (by ring)
    have hpt : (1 - (t - a)) • a + (t - a) • (a + 1) = t := by
      simp only [smul_eq_mul]
      ring
    rw [hpt] at h
    simp only [smul_eq_mul] at h
    linarith

end ConvexOn

/-- A function that is `m`-strongly convex on an open subset of a finite-dimensional real inner
product space is continuous there, for a modulus `m` of either sign. -/
theorem StrongConvexOn.continuousOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {m : ℝ} {f : E → ℝ} (hf : StrongConvexOn s m f)
    (hs : IsOpen s) : ContinuousOn f s := by
  have hg := (strongConvexOn_iff_convex.1 hf).continuousOn hs
  have hq : ContinuousOn (fun x : E ↦ m / 2 * ‖x‖ ^ 2) s := by fun_prop
  exact (hg.add hq).congr fun x _ ↦ by simp

namespace TauCeti

section Bot

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {f : E → EReal}

/-- A function with convex real epigraph that takes the value `⊥` somewhere is `⊥` at every point
of the relative interior of its effective domain. -/
theorem _root_.Convex.apply_eq_bot_of_mem_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {z x : E} (hz : f z = ⊥)
    (hx : x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) : f x = ⊥ := by
  -- `x` lies inside a segment of the domain starting at `z`.
  obtain ⟨w, hw, a, b, ha, hb, hab, rfl⟩ :=
    exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx (y := z) (by simp [hz])
  exact hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hz hw ha hb.le hab

end Bot

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal}

/-- **Continuity on the relative interior.** A function `f : E → EReal` with convex real epigraph
on a finite-dimensional real normed space is continuous, relative to the affine span of its
effective domain, at every point of the relative interior of that domain. -/
theorem continuousWithinAt_affineSpan_of_mem_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x : E}
    (hx : x ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) :
    ContinuousWithinAt f (affineSpan ℝ {x | f x ≠ ⊤}) x := by
  set D := {x | f x ≠ ⊤}
  have hnhds := intrinsicInterior_mem_nhdsWithin_affineSpan hx
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hnhds
  by_cases hbot : ∀ y, f y ≠ ⊥
  · -- On the relative interior `f` is the real convex function `(f ·).toReal`, continuous there.
    exact (continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
      ((convexOn_toReal hf hbot).continuousOn_intrinsicInterior x hx)).congr
      (fun y hy ↦ (EReal.coe_toReal (intrinsicInterior_subset hy) (hbot y)).symm)
      (EReal.coe_toReal (intrinsicInterior_subset hx) (hbot x)).symm
  -- Otherwise `f z = ⊥` for some `z`, so `f` is `⊥` on the relative interior.
  obtain ⟨z, hz⟩ := not_forall_not.1 hbot
  have hri (y : E) (hy : y ∈ intrinsicInterior ℝ D) : f y = ⊥ :=
    hf.apply_eq_bot_of_mem_intrinsicInterior hz hy
  exact continuousWithinAt_const.congr hri (hri x hx)

end Continuity

end TauCeti
