/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Sign and monotonicity from derivative bounds

Mathlib's `monotoneOn_of_hasDerivWithinAt_nonneg` asks for continuity on a convex set `D ⊆ ℝ` and
for derivatives within `interior D` at each interior point
(`HasDerivWithinAt f (f' x) (interior D) x`). When the function has a derivative (`HasDerivAt`)
at every point of `D`, both hypotheses follow, and `TauCeti.monotoneOn_of_hasDerivAt_nonneg`
packages this common special case; as in Mathlib, the derivative need only be nonnegative on
`interior D`.

If a map sends the hyperplane `ρ = 0` into `σ = 0` and has positive derivative `σ (Df v)` in a
direction `v` with `ρ v = 1`, then on an open convex set containing the transverse segment from
a point to its projection on the hyperplane it sends `ρ ≥ 0` to `σ ≥ 0` and `ρ = 0` to `σ = 0`,
in both directions (`TauCeti.transverse_nonneg_and_eq_zero_iff_of_mem_convex`).
-/

public section

open Set Topology

namespace TauCeti

/-- A function with a derivative at every point of a convex set `D ⊆ ℝ`, nonnegative on the
interior of `D`, is monotone on `D`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `f` be differentiable on an open convex set `s`, send the zero set of `ρ` in `s` into
the zero set of `σ`, and have positive transverse derivative `σ (Df v)` on `s`, where
`ρ v = 1`. If `x` and its projection `x - ρ x • v` lie in `s`, then `σ (f x) ≥ 0` exactly
when `ρ x ≥ 0`, and `σ (f x) = 0` exactly when `ρ x = 0`. -/
theorem transverse_nonneg_and_eq_zero_iff_of_mem_convex
    {ρ : E →L[ℝ] ℝ} {σ : F →L[ℝ] ℝ} {v x : E} (hv : ρ v = 1)
    {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s)
    {f : E → F} (hf : DifferentiableOn ℝ f s)
    (hseam : ∀ z ∈ s, ρ z = 0 → σ (f z) = 0)
    (hpos : ∀ z ∈ s, 0 < σ (fderiv ℝ f z v))
    (hx : x ∈ s) (hp : x - ρ x • v ∈ s) :
    (0 ≤ σ (f x) ↔ 0 ≤ ρ x) ∧ (σ (f x) = 0 ↔ ρ x = 0) := by
  by_cases h0 : ρ x = 0
  · simp [h0, hseam x hx h0]
  let p := x - ρ x • v
  have hp₀ : ρ p = 0 := by simp [p, map_sub, map_smul, hv]
  let path (t : ℝ) := p + t • (ρ x • v)
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ s := by
    intro t ht
    have heq : path t = AffineMap.lineMap p x t := by
      rw [AffineMap.lineMap_apply_module', show x - p = ρ x • v by dsimp [p]; abel]
      exact add_comm _ _
    exact heq ▸ hconv.segment_subset hp hx (lineMap_mem_segment ℝ p x ht)
  let g (t : ℝ) := ρ x * σ (f (path t))
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((ρ x) ^ 2 * σ (fderiv ℝ f (path t) v)) t := by
    have hdpath : HasDerivAt path (ρ x • v) t := by
      simpa only [path, id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const (ρ x • v)).const_add p
    have hdf : HasDerivAt (f ∘ path) (fderiv ℝ f (path t) (ρ x • v)) t :=
      ((hf (path t) (hpath t ht)).differentiableAt
      (hs.mem_nhds (hpath t ht))).hasFDerivAt.comp_hasDerivAt t hdpath
    have hdσ := (σ.hasFDerivAt.comp_hasDerivAt t hdf).const_mul (ρ x)
    simpa only [g, Function.comp_apply, map_smul, smul_eq_mul, pow_two, mul_assoc] using hdσ
  have hg : StrictMonoOn g (Icc (0 : ℝ) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hder t (interior_subset ht)).deriv]
      exact mul_pos (sq_pos_of_ne_zero h0) (hpos (path t) (hpath t (interior_subset ht)))
  have hg₀ : g 0 = 0 := by simp [g, path, hseam p hp hp₀]
  have hg₁ : g 1 = ρ x * σ (f x) := by simp [g, path, p]
  have hmul := hg (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one
  rw [hg₀, hg₁] at hmul
  rcases mul_pos_iff.mp hmul with ⟨hρ, hσ⟩ | ⟨hρ, hσ⟩
  · exact ⟨iff_of_true hσ.le hρ.le, iff_of_false hσ.ne' hρ.ne'⟩
  · exact ⟨iff_of_false hσ.not_ge hρ.not_ge, iff_of_false hσ.ne hρ.ne⟩

end TauCeti
