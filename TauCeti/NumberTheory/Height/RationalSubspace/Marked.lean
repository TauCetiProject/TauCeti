/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.RationalSubspace.Basic
public import TauCeti.Order.MarkedFlag

/-!
# Lower bound for the norm of an integer vector at a marked time

A flag of rational subspaces with controlled heights gives a lower bound for
the norm of the image of each nonzero integer vector under a linear map.

See Kleinbock and Margulis, *Flows on homogeneous spaces and Diophantine
approximation on manifolds* (1998), Theorem 5.2.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {δ ρ : ℝ}

/-- Suppose `F` agrees with the height under `T` on the nonzero rational subspaces
at a marked time `t` with thresholds `δ ≤ ρ ≤ 1`. Then every nonzero integer vector
`x` satisfies `δ / (Fintype.card ι + 1) ≤ ‖T x‖`. -/
theorem le_norm_of_isMarked (hδρ : δ ≤ ρ) (hρ : ρ ≤ 1)
    {F : Submodule ℝ (ι → ℝ) → ℝ → ℝ} {t : ℝ}
    (h : TauCeti.IsMarked (rationalSubspaces ι) F δ ρ t)
    (he : ∀ W ∈ rationalSubspaces ι, F W t = rationalSubspaceHeight T W)
    {x : ι → ℝ} (hx : IsIntegralVector x) (hne : x ≠ 0) :
    δ / (Fintype.card ι + 1 : ℝ) ≤ ‖T x‖ := by
  by_contra! hsmall
  have hm := (lt_div_iff₀ (by positivity)).mp hsmall
  have hh : ‖T x‖ < δ :=
    lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) (by simp)) hm
  have hxW :=
    (Polynomial.LocalLattice.Frame.singleton (D := {x | IsIntegralVector x}) hx
      hne).mem_rationalSubspaces
  have hs : F (ℝ ∙ x) t < δ := by
    rw [he _ hxW]
    exact (rationalSubspaceHeight_span_singleton_le T hx).trans_lt hh
  refine hs.not_ge (h.le_of_sup hδρ hxW ?_)
  intro W hW hF hn
  have hu := sup_span_singleton_mem_rationalSubspaces hW hx hn
  refine ⟨hu, ?_⟩
  rw [he _ hu]
  apply (rationalSubspaceHeight_sup_span_singleton_le T hW hx hn).trans_lt
  apply lt_of_le_of_lt _ hm
  rw [mul_comm ‖T x‖ (Fintype.card ι + 1 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [← he _ hW]; exact hF.2.trans hρ)

end TauCeti
