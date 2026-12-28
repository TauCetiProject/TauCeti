/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation

/-!
# Extending a function which is smooth below a level

Let `f` be a continuous real function on a manifold which is `C^k` only on an open sublevel
`{f < c}`. Squared distances and the energies built from them are of this kind: they are smooth as
long as the points involved are close to each other, and only continuous beyond.

For every `m < c` the restriction of `f` to `{f ≤ m}` extends to a `C^k` function on the whole
manifold which is greater than `m` outside `{f ≤ m}`
(`ContMDiffOn.exists_contMDiff_eqOn_setOf_le`). So the sublevels of `f` below `c` are sublevels of
globally `C^k` functions. The extension is the composition of `f` with a smooth function of one
variable which is the identity up to `m` and constant from some level `w < c` on, the smooth lower
truncation `TauCeti.smoothLowerTruncation` reflected by `t ↦ -t`, so no partition of unity is
involved, and the manifold may be infinite-dimensional, have boundary, or fail to be Hausdorff.

## Main results

* `ContMDiffOn.exists_contMDiff_eqOn_setOf_le`: the extension theorem.
-/

public section

open Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {c m : ℝ}

/-- **Extending a function smooth below a level.** Let `f` be continuous, and `C^k` on `{f < c}`.
For every `m < c` there is a globally `C^k` function equal to `f` on `{f ≤ m}` and greater than `m`
elsewhere. -/
theorem _root_.ContMDiffOn.exists_contMDiff_eqOn_setOf_le {k : ℕ∞}
    (hfc : ContMDiffOn I 𝓘(ℝ) k f {x | f x < c}) (hf : Continuous f) (hmc : m < c) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) k g ∧ EqOn g f {x | f x ≤ m} ∧ ∀ x, m < f x → m < g x := by
  obtain ⟨w, hmw, hwc⟩ := exists_between hmc
  -- The reflected lower truncation `φ` is the identity on `(-∞, m]` and the constant `w` on
  -- `[w, ∞)`.
  set φ : ℝ → ℝ := fun t ↦ -smoothLowerTruncation (-w) (-m) (-t) with hφ
  have hφk : ContDiff ℝ k φ := ((contDiff_smoothLowerTruncation _ _).comp contDiff_neg).neg
  have hwm : -w < -m := neg_lt_neg hmw
  refine ⟨φ ∘ f, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_or_ge (f x) c with hx | hx
    · exact hφk.contMDiff.contMDiffAt.comp x
        (hfc.contMDiffAt ((isOpen_lt hf continuous_const).mem_nhds hx))
    · -- Near a point of `{c ≤ f}` the composition is constant.
      refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hf).mem_nhds (hwc.trans_le hx)] with y hy
      simp [hφ, smoothLowerTruncation_of_le_left hwm.le (neg_le_neg (le_of_lt hy))]
  · have hx : -m ≤ -f x := neg_le_neg hx
    simp [hφ, smoothLowerTruncation_of_right_le hwm hx]
  · exact lt_neg.1 (smoothLowerTruncation_lt_of_lt hwm (neg_lt_neg hx))

end TauCeti
