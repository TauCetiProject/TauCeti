/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiability on a convex set from its interior

Mathlib's `hasFDerivWithinAt_closure_of_tendsto_fderiv` extends a derivative from an open convex
set to its closure, for a function continuous on the closure. Here the function is only given on a
convex set `S` with nonempty interior, which may contain some of its boundary points and miss
others: if it is continuous on `S` and has derivative `f' x` at the interior points, and `f'` is
continuous within `S` at a point `p ∈ S`, then `f' p` is its derivative within `S` at `p`.
-/

public section

open Set Metric Topology

/-- **Extending a derivative from the interior of a convex set.** Let `S` be a convex set with
nonempty interior and `f` a function continuous on `S`, with derivative `f' x` at every interior
point `x` of `S`. If `f'` is continuous within `S` at `p ∈ S`, then `f` has derivative `f' p`
within `S` at `p`. -/
theorem Convex.hasFDerivWithinAt_of_hasFDerivAt_interior {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : Convex ℝ S)
    (hne : (interior S).Nonempty) {f : E → F} {f' : E → E →L[ℝ] F} (hf : ContinuousOn f S)
    (hf' : ∀ x ∈ interior S, HasFDerivAt f (f' x) x) {p : E} (hp : p ∈ S)
    (hc : ContinuousWithinAt f' S p) : HasFDerivWithinAt f (f' p) S p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
  -- The mean value inequality in the open convex set `U`, whose closure contains `S ∩ ball p δ`.
  set U := ball p δ ∩ interior S
  have hUS : U ⊆ S := inter_subset_right.trans interior_subset
  have hcl {x : E} (hx : x ∈ S) (hxp : x ∈ ball p δ) : x ∈ closure U :=
    isOpen_ball.inter_closure ⟨hxp,
      hS.closure_interior_eq_closure_of_nonempty_interior hne ▸ subset_closure hx⟩
  have key : ∀ q ∈ U ×ˢ U, ‖f q.2 - f q.1 - f' p (q.2 - q.1)‖ ≤ ε * ‖q.2 - q.1‖ := fun q hq ↦
    ((convex_ball p δ).inter hS.interior).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (s := U) (f' := f') (φ := f' p)
      (fun x hx ↦ (hf' x hx.2).hasFDerivWithinAt)
      (fun x hx ↦ (dist_eq_norm (f' x) (f' p) ▸ hδε (hUS hx) hx.1).le) hq.1 hq.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)]
    with x hx hxδ
  have hfst : ContinuousWithinAt (fun q : E × E ↦ f q.1) (U ×ˢ U) (p, x) :=
    ((hf p hp).mono hUS).comp continuousWithinAt_fst fun q hq ↦ hq.1
  have hsnd : ContinuousWithinAt (fun q : E × E ↦ f q.2) (U ×ˢ U) (p, x) :=
    ((hf x hx).mono hUS).comp continuousWithinAt_snd fun q hq ↦ hq.2
  exact ContinuousWithinAt.closure_le (s := U ×ˢ U) (x := (p, x))
    (by rw [closure_prod_eq]; exact ⟨hcl hp (mem_ball_self hδ), hcl hx hxδ⟩)
    ((hsnd.sub hfst).sub (by fun_prop)).norm (by fun_prop) key
