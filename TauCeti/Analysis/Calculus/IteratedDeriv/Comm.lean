/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Iterated partial derivatives commute

For a function `f` of two real or complex variables which is `C^(l + m)` at a point, the
derivatives there of order `l` in the first variable and `m` in the second can be taken in either
order (`TauCeti.iteratedDeriv_iteratedDeriv_comm`). The case `l = m = 1` is `deriv_deriv_comm`.
-/

public section

open Filter
open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {f : 𝕜 × 𝕜 → F}

/-- The case of a first derivative in the second variable. -/
private theorem iteratedDeriv_deriv_comm {l : ℕ} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (l + 1 : ℕ) f (s, t)) :
    iteratedDeriv l (fun x ↦ deriv (fun y ↦ f (x, y)) t) s =
      deriv (fun y ↦ iteratedDeriv l (fun x ↦ f (x, y)) s) t := by
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    -- Near `(s, t)` the function is still `C^(l + 1)`, so the induction hypothesis applies there.
    have hev : ∀ᶠ x in 𝓝 s, ContDiffAt 𝕜 (l + 1 : ℕ) f (x, t) :=
      (Continuous.prodMk_left t).continuousAt.eventually
        ((hf.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp))
    have h : ContDiffAt 𝕜 (minSmoothness 𝕜 2)
        (fun z : 𝕜 × 𝕜 ↦ iteratedDeriv l (fun x ↦ f (x, z.2)) z.1) (s, t) := by
      simp only [iteratedDeriv_eq_iterate]
      refine hf.contDiffAt_iterate_deriv_fst ?_
      rw [minSmoothness_of_isRCLikeNormedField]
      exact_mod_cast (by omega : 2 + l ≤ l + 1 + 1)
    simp only [iteratedDeriv_succ]
    rw [EventuallyEq.deriv_eq (hev.mono fun x hx ↦ ih hx)]
    exact deriv_deriv_comm h

/-- **Iterated partial derivatives commute.** For a function of two scalar variables which is
`C^(l + m)` at `(s, t)`, the derivatives of order `l` in the first variable and of order `m` in the
second can be taken in either order at `(s, t)`. -/
theorem iteratedDeriv_iteratedDeriv_comm {l m : ℕ} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (l + m : ℕ) f (s, t)) :
    iteratedDeriv l (fun x ↦ iteratedDeriv m (fun y ↦ f (x, y)) t) s =
      iteratedDeriv m (fun y ↦ iteratedDeriv l (fun x ↦ f (x, y)) s) t := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    -- Near `(s, t)` the function is still `C^(l + 1)`, so the first-order case applies there.
    have hev : ∀ᶠ y in 𝓝 t, ContDiffAt 𝕜 (l + 1 : ℕ) f (s, y) :=
      (Continuous.prodMk_right s).continuousAt.eventually
        ((hf.of_le (by exact_mod_cast (by omega : l + 1 ≤ l + (m + 1)))).eventually (by simp))
    simp only [iteratedDeriv_succ']
    rw [EventuallyEq.iteratedDeriv_eq m (hev.mono fun y hy ↦ (iteratedDeriv_deriv_comm hy).symm)]
    exact ih (hf.contDiffAt_deriv_snd (by exact_mod_cast (by omega : l + m + 1 ≤ l + (m + 1))))

end TauCeti
