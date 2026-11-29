/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Topology.Algebra.MvPolynomial.Walls

/-!
# Quadratic factorization on a wall

The Levi wall factorization for two variables specializes to a factorization of a homogeneous
quadratic that vanishes on a nonempty relatively open piece of the diagonal.
-/

open Finset MvPolynomial

namespace TauCeti

/-- For `|Φ| = 1`, `N = 2` and `p = 1`, a quadratic form vanishing on a nonempty open piece
of the wall `X 0 = X 1` is `(X 1 - X 0) * (α X 0 + β X 1)`. -/
example {P : MvPolynomial (Unit × Fin 2) ℝ} (hP : P.IsHomogeneous 2)
    {U : Set {x : (Unit × Fin 2) → ℝ // x ((), 1) = x ((), 0)}}
    (hU : IsOpen U) (hUne : U.Nonempty) (hwall : ∀ x ∈ U, eval x.val P = 0) :
    ∃ α β : ℝ, P = (X ((), 1) - X ((), 0)) * (C α * X ((), 0) + C β * X ((), 1)) := by
  have hgroup : leviWeylGroup Unit 2 1 = ⊥ := by
    rw [leviWeylGroup_eq_fiberSubgroup]
    apply fiberSubgroup_eq_bot_of_injective
    intro v w h
    refine Prod.ext (congrArg (Prod.fst : Unit × Bool → Unit) h) (Fin.ext ?_)
    have hblock := decide_eq_decide.mp (congrArg Prod.snd h)
    have := v.2.isLt
    have := w.2.isLt
    omega
  obtain ⟨α, β, h⟩ := exists_eq_prod_vandermonde_mul_leviBlockForm_of_vanishesOn (p := 1)
    two_ne_zero hP (fun w hw ↦ by rw [hgroup, Subgroup.mem_bot] at hw; simp [hw])
    fun τ ↦ by cases τ; exact ⟨0, 1, by simp, by simp, U, hU, hUne, hwall⟩
  refine ⟨α (), β (), ?_⟩
  rw [h]
  congr 1
  · have h0 : Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Ioi (1 : Fin 2) = ∅ := by decide
    simp [prodVandermonde_eq_prod, Fin.prod_univ_two, h0, h1]
  · simp [leviBlockForm_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, smul_eq_C_mul]

end TauCeti
