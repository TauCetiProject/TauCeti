/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Data.MultiIndex
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Monomials indexed by multi-indices

The monomial `t ↦ t₁ ^ j₁ ⋯ tₘ ^ jₘ` on `ℝᵐ` of a multi-index `j` in `TauCeti.MultiIndex m d`,
its smoothness, and its affineness in degree at most `1`.

## Main definitions

* `TauCeti.MultiIndex.monomial j`: the monomial `t ↦ t₁ ^ j₁ ⋯ tₘ ^ jₘ` on `ℝᵐ`.

## Main results

* `TauCeti.MultiIndex.contDiff_monomial`: monomials are smooth.
* `TauCeti.MultiIndex.monomial_lineMap`: monomials of degree at most `1` are affine.
-/

public section

namespace TauCeti

variable {m d : ℕ}

/-- The monomial `t ↦ t₁ ^ j₁ ⋯ tₘ ^ jₘ` of a multi-index. -/
noncomputable def MultiIndex.monomial (j : MultiIndex m d) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ k, t k ^ (j.val k : ℕ)

/-- The defining formula of `TauCeti.MultiIndex.monomial`. -/
theorem MultiIndex.monomial_apply (j : MultiIndex m d) (t : EuclideanSpace ℝ (Fin m)) :
    j.monomial t = ∏ k, t k ^ (j.val k : ℕ) := (rfl)

/-- The monomial of the zero multi-index is the constant `1`. -/
@[simp]
theorem MultiIndex.monomial_zero : (0 : MultiIndex m d).monomial = 1 := by
  ext t
  simp [monomial_apply]

/-- A monomial of degree at most `1` is affine: it commutes with taking affine combinations. -/
theorem MultiIndex.monomial_lineMap (j : MultiIndex m 1) (s t : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    j.monomial (AffineMap.lineMap s t r) = AffineMap.lineMap (j.monomial s) (j.monomial t) r := by
  by_cases! h : ∀ k, (j.val k : ℕ) = 0
  · simp [monomial_apply, h]
  · obtain ⟨k, hk⟩ := h
    have hsum := Finset.sum_le_one_iff.1 j.property
    have hk1 : (j.val k : ℕ) = 1 := (hsum k k (Finset.mem_univ k) (Finset.mem_univ k) hk hk).2
    have hl (l : Fin m) (hlk : l ≠ k) : (j.val l : ℕ) = 0 :=
      by_contra fun hl ↦ hlk (hsum l k (Finset.mem_univ l) (Finset.mem_univ k) hl hk).1
    have hj (u : EuclideanSpace ℝ (Fin m)) : j.monomial u = u k := by
      rw [monomial_apply, Finset.prod_eq_single k (fun l _ h ↦ by simp [hl l h]) (by simp), hk1,
        pow_one]
    simp [hj, AffineMap.lineMap_apply]

/-- Monomials are smooth. -/
@[fun_prop]
theorem MultiIndex.contDiff_monomial (j : MultiIndex m d) {n : WithTop ℕ∞} :
    ContDiff ℝ n j.monomial := by
  unfold MultiIndex.monomial
  fun_prop

/-- Monomials are differentiable. -/
@[fun_prop]
theorem MultiIndex.differentiable_monomial (j : MultiIndex m d) :
    Differentiable ℝ j.monomial :=
  (j.contDiff_monomial (n := 1)).differentiable one_ne_zero

end TauCeti
