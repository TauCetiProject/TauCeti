/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Deriv
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Optimization.NonlinearProgramming.LinearizedCone

/-!
# Examples of tangent and linearized cones

Two feasible sets on which the tangent cone is strictly smaller than the linearized cone.

* The one-point set `{x : ℝ | x ^ 2 ≤ 0} = {0}`: at `0` its tangent cone is `{0}`, while the
  derivative of `x ^ 2` vanishes at `0`, so the linearized cone is all of `ℝ`.
* The cusp `{x : ℝ × ℝ | x.2 ≤ x.1 ^ 3, x.1 ^ 5 ≤ x.2, 0 ≤ x.2}` of Andréasson, Evgrafov and
  Patriksson (*An Introduction to Optimization*, Example 5.6, p. 120): at `0` the gradients of the
  three active constraints are `(0, 1)`, `(0, -1)` and `(0, -1)`, so the linearized cone is the
  line `{d | d.2 = 0}`, while the tangent cone is the half-line `{d | 0 ≤ d.1 ∧ d.2 = 0}`.

In both cases the inclusion `posTangentConeAt (feasibleSet g h) x ⊆ linearizedCone g h x` also
supplies the upper bound on the tangent cone. For `{x ^ 2 ≤ 0}` it is applied to the equality
constraint `x = 0`, which cuts out the same set. For the cusp it is applied to the original
constraints, giving `d.2 = 0`, and to the single constraint `-x.1 ≤ 0`, which cuts out a larger
set, giving `0 ≤ d.1`.
-/

open Set Filter Topology TauCeti.NonlinearProgramming

/-! ### The one-point set `{x ^ 2 ≤ 0}` -/

/-- The feasible set `{x : ℝ | x ^ 2 ≤ 0}` is `{0}`. -/
example : feasibleSet (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2) (Empty.elim : Empty → ℝ → ℝ) = {0} := by
  ext x
  simp

/-- The tangent cone of `{x : ℝ | x ^ 2 ≤ 0}` at `0` is `{0}`. -/
example :
    posTangentConeAt (feasibleSet (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2) (Empty.elim : Empty → ℝ → ℝ))
      0 = {0} := by
  -- The same set is cut out by the single equality constraint `x = 0`.
  have hS : feasibleSet (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2) (Empty.elim : Empty → ℝ → ℝ) =
      feasibleSet (Empty.elim : Empty → ℝ → ℝ) (fun _ : Unit ↦ id) := by
    ext x
    simp
  refine Subset.antisymm (fun d hd ↦ ?_) ?_
  · rw [hS] at hd
    simpa using (mem_linearizedCone.1
      (posTangentConeAt_feasibleSet_subset_linearizedCone _ _ _ hd)).2 ()
  · rw [singleton_subset_iff, zero_mem_tangentConeAt_iff, hS]
    exact subset_closure (by simp)

/-- The linearized cone of `{x : ℝ | x ^ 2 ≤ 0}` at `0` is all of `ℝ`, since the derivative of
`x ^ 2` vanishes at `0`. -/
example :
    linearizedCone (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2) (Empty.elim : Empty → ℝ → ℝ) 0 = ⊤ :=
  linearizedCone_eq_top_iff.2 ⟨fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp, isEmptyElim⟩

/-! ### The cusp -/

/-- On the cusp cut out by `x.2 - x.1 ^ 3 ≤ 0`, `x.1 ^ 5 - x.2 ≤ 0` and `-x.2 ≤ 0`, the
linearized cone at `0` is the line `{d | d.2 = 0}` (the gradients of the active constraints are
`(0, 1)`, `(0, -1)` and `(0, -1)`), while the tangent cone is the half-line
`{d | 0 ≤ d.1 ∧ d.2 = 0}`. -/
example (g : Fin 3 → ℝ × ℝ → ℝ)
    (hg : g = ![fun x ↦ x.2 - x.1 ^ 3, fun x ↦ x.1 ^ 5 - x.2, fun x ↦ -x.2]) :
    (linearizedCone g (Empty.elim : Empty → ℝ × ℝ → ℝ) 0 : Set (ℝ × ℝ)) = {d | d.2 = 0} ∧
      posTangentConeAt (feasibleSet g (Empty.elim : Empty → ℝ × ℝ → ℝ)) 0 =
        {d | 0 ≤ d.1 ∧ d.2 = 0} := by
  subst hg
  have hS {x : ℝ × ℝ} : x ∈ feasibleSet ![fun x ↦ x.2 - x.1 ^ 3, fun x ↦ x.1 ^ 5 - x.2,
      fun x ↦ -x.2] (Empty.elim : Empty → ℝ × ℝ → ℝ) ↔
        x.2 ≤ x.1 ^ 3 ∧ x.1 ^ 5 ≤ x.2 ∧ 0 ≤ x.2 := by
    simp [Fin.forall_fin_succ]
  have hL : (linearizedCone ![fun x ↦ x.2 - x.1 ^ 3, fun x ↦ x.1 ^ 5 - x.2, fun x ↦ -x.2]
      (Empty.elim : Empty → ℝ × ℝ → ℝ) 0 : Set (ℝ × ℝ)) = {d | d.2 = 0} := by
    ext d
    simp only [SetLike.mem_coe, mem_linearizedCone, Fin.forall_fin_succ, IsEmpty.forall_iff,
      and_true]
    simp (disch := first | fun_prop | simp) [fderiv_fun_sub, fderiv_fun_pow, fderiv_snd,
      ← le_antisymm_iff]
  refine ⟨hL, Subset.antisymm (fun d hd ↦ ⟨?_, ?_⟩) fun d ⟨hd₁, hd₂⟩ ↦ ?_⟩
  · -- Every feasible point has `0 ≤ x.1 ^ 3`, so lies in the half-plane `{-x.1 ≤ 0}`.
    have hsub : feasibleSet ![fun x ↦ x.2 - x.1 ^ 3, fun x ↦ x.1 ^ 5 - x.2, fun x ↦ -x.2]
        (Empty.elim : Empty → ℝ × ℝ → ℝ) ⊆
          feasibleSet (fun _ : Unit ↦ fun x : ℝ × ℝ ↦ -x.1) (Empty.elim : Empty → ℝ × ℝ → ℝ) := by
      intro x hx
      rw [hS] at hx
      have : 0 ≤ x.1 := by
        by_contra hneg
        nlinarith [Odd.pow_neg (n := 3) (by decide) (not_le.1 hneg)]
      simpa using this
    have := (mem_linearizedCone.1 (posTangentConeAt_feasibleSet_subset_linearizedCone _ _ _
      (posTangentConeAt_mono hsub hd))).1 () (by simp)
    simpa [fderiv_fst] using this
  · simpa [hL] using posTangentConeAt_feasibleSet_subset_linearizedCone _ _ _ hd
  · -- The curve `τ ↦ (τ * d.1, (τ * d.1) ^ 4)` stays in the cusp for small `τ > 0`.
    have hγ : HasDerivWithinAt (fun τ : ℝ ↦ (τ * d.1, (τ * d.1) ^ 4)) d (Ici 0) 0 := by
      have h := HasDerivAt.prodMk (hasDerivAt_mul_const (x := (0 : ℝ)) d.1)
        ((hasDerivAt_mul_const (x := (0 : ℝ)) d.1).fun_pow 4)
      rw [show d = (d.1, 0) from Prod.ext rfl hd₂]
      simpa using h.hasDerivWithinAt
    have hfeas : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (τ * d.1, (τ * d.1) ^ 4) ∈
        feasibleSet ![fun x ↦ x.2 - x.1 ^ 3, fun x ↦ x.1 ^ 5 - x.2, fun x ↦ -x.2]
          (Empty.elim : Empty → ℝ × ℝ → ℝ) := by
      have hcont : Continuous fun τ : ℝ ↦ τ * d.1 := by fun_prop
      have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * d.1 ≤ 1 :=
        ((hcont.tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds).eventually
          (eventually_le_nhds one_pos)
      filter_upwards [hsmall, self_mem_nhdsWithin] with τ hτ hτpos
      have h0 : 0 ≤ τ * d.1 := mul_nonneg (le_of_lt hτpos) hd₁
      rw [hS]
      exact ⟨pow_le_pow_of_le_one h0 hτ (by norm_num), pow_le_pow_of_le_one h0 hτ (by norm_num),
        by positivity⟩
    have := hγ.mem_posTangentConeAt rfl hfeas
    rwa [show ((0 : ℝ) * d.1, ((0 : ℝ) * d.1) ^ 4) = 0 by simp] at this
