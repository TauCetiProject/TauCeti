/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.DiagonalLimit
public import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Forward and backward limits of a function along an orbit

Let `S` undo one step of `T`. Suppose the values of a function `f` converge
along the forward and backward orbits of `x`. If the backward translates of
`f` lie in a common finite dimensional space, then the forward limit is `f x`.
The state space needs no topology.

In Margulis and Tomanov (1994), §10.5, Step 2, the two maps are conjugations by
inverse elements and the functions are polynomials of bounded degree.
-/

public section

open Filter Topology Function

/-- If the translates `f ∘ S^[n]` span a finite dimensional space and both
sequences of values converge, the forward limit is the initial value. -/
theorem Function.LeftInverse.eq_of_tendsto_iterate_of_finiteDimensional
    {X K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {S T : X → X} (h : LeftInverse S T) {x : X} {f : X → K} {a b : K}
    (V : Submodule K (X → K)) [FiniteDimensional K V] (hv : ∀ n : ℕ, f ∘ S^[n] ∈ V)
    (ha : Tendsto (fun n ↦ f (T^[n] x)) atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ f (S^[n] x)) atTop (𝓝 b)) : f x = a := by
  let u (n : ℕ) := T^[n] x
  let F (m n : ℕ) := f (S^[m] (u n))
  let L := LinearMap.funLeft K K u
  have hm (m : ℕ) : F m ∈ V.map L := by
    refine ⟨_, hv m, ?_⟩
    ext n
    simp only [L, F, u, LinearMap.funLeft_apply, Function.comp_apply]
  have hr (m : ℕ) : Tendsto (F m) atTop (𝓝 a) := by
    apply (tendsto_add_atTop_iff_nat m).mp
    refine ha.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [F, u, Nat.add_comm n m, iterate_add_apply, h.iterate m (T^[n] x)]
  have hc (n : ℕ) : ∃ c, Tendsto (fun m ↦ F m n) atTop (𝓝 c) := by
    refine ⟨b, (tendsto_add_atTop_iff_nat n).mp (hb.congr' ?_)⟩
    exact Eventually.of_forall fun m ↦ by simp only [F, u, iterate_add_apply, h.iterate n x]
  have hd := (V.map L).tendsto_diagonal_sub_of_finiteDimensional hm hr hc
  have he (n : ℕ) : F n n = f x := congrArg f (h.iterate n x)
  simp_rw [he] at hd
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hd)
