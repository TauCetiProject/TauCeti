/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Translating `C^n` functions on balls and `C^n` charts

Translating the argument of a function `f` by `a` moves the ball on which `f` is `C^n`:
if `f` is `C^n` on `ball x R`, then `y ↦ f (y + a)` is `C^n` on `ball (x - a) R`. The case
`a = x` recentres a ball computation at the origin. In the same way, a `C^n` chart defined on
displacements from a point `x` is recentred into a chart around `x`, and a `C^n` chart cutting
out a set invariant under a flow with `C^n` time maps is transported along the orbits of the flow.

Since translations commute with derivatives, the mean value inequality bounds the `k`th
derivative of the difference `y ↦ f (y + a) - f y` of a `C^{k+1}` function by
`‖a‖ * sup ‖D^{k+1} f‖`.

## Main declarations

* `ContDiffOn.comp_add_right_ball`: translation of a `C^n` function on a ball.
* `TauCeti.exists_chart_comp_sub`: a `C^n` chart `q` with `0` in its source, precomposed with
  `w ↦ w - x`, is a `C^n` chart around `x` with the same derivative.
* `TauCeti.exists_chart_of_isInvariant`: a `C^n` chart cutting out a set invariant under a flow
  with `C^n` time maps, transported along an orbit, is a `C^n` chart around its starting point.
* `ContDiff.norm_iteratedFDeriv_sub_comp_add_right_le`: the derivative bound for the difference of
  a function and its translate.
-/

public section

namespace ContDiffOn

open Metric

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞} {f : E → F} {x : E} {R : ℝ}

/-- If `f` is `C^n` on the ball `ball x R`, then its translate `y ↦ f (y + a)` is `C^n` on the
translated ball `ball (x - a) R`. -/
theorem comp_add_right_ball (hf : ContDiffOn 𝕜 n f (ball x R)) (a : E) :
    ContDiffOn 𝕜 n (fun y ↦ f (y + a)) (ball (x - a) R) :=
  hf.comp (contDiffOn_id.add contDiffOn_const) (preimage_add_right_ball a x R).superset

end ContDiffOn

namespace ContDiff

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Derivatives of a difference.** If `f` is `C^{k+1}` and `‖iteratedFDeriv 𝕜 (k + 1) f x‖ ≤ M`
for all `x`, then the `k`th derivative of `y ↦ f (y + a) - f y` is bounded by `M * ‖a‖`. -/
theorem norm_iteratedFDeriv_sub_comp_add_right_le {k : ℕ} {f : E → F}
    (hf : ContDiff 𝕜 (k + 1) f) {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv 𝕜 (k + 1) f x‖ ≤ M)
    (a x : E) : ‖iteratedFDeriv 𝕜 k (fun y ↦ f (y + a) - f y) x‖ ≤ M * ‖a‖ := by
  have hfk : ContDiff 𝕜 k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
  have hshift : ContDiff 𝕜 k fun y ↦ f (y + a) := hfk.comp (contDiff_id.add contDiff_const)
  rw [fun_iteratedFDeriv_sub_apply hshift.contDiffAt hfk.contDiffAt,
    iteratedFDeriv_comp_add_right]
  have hdiff : Differentiable 𝕜 (iteratedFDeriv 𝕜 k f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  simpa using Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun y _ ↦ hdiff y)
    (fun y _ ↦ norm_fderiv_iteratedFDeriv.trans_le (hM y)) convex_univ
    (Set.mem_univ x) (Set.mem_univ (x + a))

end ContDiff

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

/-- **Recentring a chart.** Let `q` be a `C^n` chart with `C^n` inverse, with `0` in its source
and derivative `A` at `0`. Precomposing `q` with the translation `w ↦ w - x` and restricting it to
an open set `V` containing `x` gives a `C^n` chart around `x`, with `C^n` inverse and derivative
`A` at `x`. It cuts out a set `S` by `e z ∈ L` as soon as, on `V`, the set `S` is cut out by
`q (w - x) ∈ L`. -/
theorem exists_chart_comp_sub {q : OpenPartialHomeomorph E F} {A : E →L[𝕜] F} {x : E}
    (hq0 : 0 ∈ q.source) (hqd : HasFDerivAt q A 0)
    (hqC : ∀ z ∈ q.source, ContDiffAt 𝕜 n q z) (hqCs : ∀ z ∈ q.target, ContDiffAt 𝕜 n q.symm z)
    {S V : Set E} {L : Set F} (hVo : IsOpen V) (hxV : x ∈ V)
    (hVS : ∀ w ∈ V, w - x ∈ q.source → (w ∈ S ↔ q (w - x) ∈ L)) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ HasFDerivAt e A x ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      ∀ z ∈ e.source, z ∈ S ↔ e z ∈ L := by
  let e := ((Homeomorph.subRight x).toOpenPartialHomeomorph.restrOpen V hVo).trans q
  have hesource : e.source = {z | z ∈ V ∧ z - x ∈ q.source} := by
    ext z
    simp [e]
  have he : (e : E → F) = fun z ↦ q (z - x) := by
    ext z
    simp [e]
  have hes : (e.symm : F → E) = fun z ↦ q.symm z + x := by
    ext z
    simp [e]
  refine ⟨e, by rw [hesource]; exact ⟨hxV, by rwa [sub_self]⟩, ?_, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [he]
    have hqd' : HasFDerivAt q A (x - x) := by rwa [sub_self]
    have hsub : HasFDerivAt (fun z : E ↦ z - x) (ContinuousLinearMap.id 𝕜 E) x :=
      (hasFDerivAt_id x).sub_const x
    simpa [Function.comp_def] using hqd'.comp (f := fun z : E ↦ z - x) x hsub
  · rw [hesource] at hz
    rw [he]
    exact (hqC _ hz.2).comp z (contDiffAt_id.sub contDiffAt_const)
  · rw [OpenPartialHomeomorph.trans_target] at hz
    rw [hes]
    exact (hqCs z hz.1).add contDiffAt_const
  · rw [hesource] at hz
    rw [he]
    exact hVS z hz.1 hz.2

/-- **Transporting a chart along a flow.** Let `φ` be a flow whose time maps are `C^n`, and `S` a
set invariant under it that is cut out on the source of a `C^n` chart `q` with `C^n` inverse by
`q w ∈ L`. If the orbit of `y` reaches the source of `q` at time `T`, then `q` composed with the
time-`T` map is a `C^n` chart around `y`, with `C^n` inverse, cutting out `S` by the same
condition. -/
theorem exists_chart_of_isInvariant {τ : Type*} [TopologicalSpace τ] [AddGroup τ]
    {φ : _root_.Flow τ E} (hφ : ∀ t, ContDiff 𝕜 n (φ t)) {S : Set E}
    (hS : IsInvariant φ S) {q : OpenPartialHomeomorph E F}
    (hqC : ∀ z ∈ q.source, ContDiffAt 𝕜 n q z) (hqCs : ∀ z ∈ q.target, ContDiffAt 𝕜 n q.symm z)
    {L : Set F} (hqS : ∀ w ∈ q.source, w ∈ S ↔ q w ∈ L) {y : E} {T : τ}
    (hT : φ T y ∈ q.source) :
    ∃ e : OpenPartialHomeomorph E F, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      ∀ z ∈ e.source, z ∈ S ↔ e z ∈ L := by
  let e := (φ.toHomeomorph T).toOpenPartialHomeomorph.trans q
  have hesource : e.source = {z | φ T z ∈ q.source} := by
    ext z
    simp [e]
  have he : (e : E → F) = q ∘ φ T := by
    ext z
    simp [e]
  have hes : (e.symm : F → E) = φ (-T) ∘ q.symm := by
    ext z
    simp [e]
  refine ⟨e, by rw [hesource]; exact hT, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hesource] at hz
    rw [he]
    exact (hqC _ hz).comp z (hφ T).contDiffAt
  · rw [OpenPartialHomeomorph.trans_target] at hz
    rw [hes]
    exact (hφ (-T)).contDiffAt.comp z (hqCs z hz.1)
  · rw [hesource] at hz
    rw [he]
    have hinv : z ∈ S ↔ φ T z ∈ S :=
      ⟨fun hz ↦ hS T hz, fun hz ↦ by
        simpa only [← _root_.Flow.map_add, neg_add_cancel, _root_.Flow.map_zero_apply] using
          hS (-T) hz⟩
    exact hinv.trans (hqS _ hz)

end TauCeti
