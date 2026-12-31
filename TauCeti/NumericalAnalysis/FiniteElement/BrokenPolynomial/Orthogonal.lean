/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Vanishing moments of broken polynomials

Orthogonality to the broken space of degree at most `k` amounts to vanishing moments
on each cell separately. In every higher degree there are polynomials of that exact
degree on every cell with all these moments zero. Such pressures cannot be detected
by testing against divergences of Raviart–Thomas fields of order `k`.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {k m : ℕ}

local notation "P" => MvPolynomial (Fin d) ℝ

/-- An L² function is orthogonal to the broken degree-`k` space precisely when its
cell representatives have vanishing moments through degree `k` on each cell. -/
theorem mem_orthogonal_brokenPolyLp_iff {f : Lp ℝ 2 (volume.restrict M.domainOpens)}
    {u : Fin M.numCells → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, ⇑f =ᵐ[volume.restrict (M.cell i).closedInterior] u i) :
    f ∈ (M.brokenPolyLp 2 k)ᗮ ↔
      ∀ i (r : P), r.totalDegree ≤ k →
        ∫ x in (M.cell i).closedInterior, u i x * polynomialEvalₗ (Fin d) r x = 0 := by
  have h := M.sum_setIntegral_mul_brokenPoly_eq_iff (k := k) (u := u) (v := fun _ _ ↦ 0)
  simp only [zero_mul, integral_zero, Finset.sum_const_zero] at h
  rw [← h, Submodule.mem_orthogonal', brokenPolyLp_def]
  simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    M.inner_eq_sum_setIntegral_mul hf (M.coeFn_brokenPolyToLp 2 _)]

/-- For every `m > k`, the orthogonal complement of the degree-`k` space contains a
broken polynomial of degree exactly `m` on every cell. -/
theorem exists_brokenPolyToLp_mem_orthogonal (hkm : k < m) :
    ∃ q : Fin M.numCells → P, (∀ i, (q i).totalDegree = m) ∧
      M.brokenPolyToLp 2 q ∈ (M.brokenPolyLp 2 k)ᗮ := by
  let a : Fin M.numCells → P := fun _ ↦ X 0 ^ m
  let w := M.brokenPolyToLp 2 a
  let v := (M.brokenPolyLp 2 k).starProjection w
  have hp : v ∈ M.brokenPolyLp 2 k := Submodule.starProjection_apply_mem _ _
  rw [brokenPolyLp_def, Submodule.mem_map] at hp
  obtain ⟨r, hr, he⟩ := hp
  refine ⟨a - r, fun i ↦ ?_, ?_⟩
  · have hi := (M.mem_brokenPoly.mp hr i).trans_lt hkm
    rw [Pi.sub_apply, sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt]
    · exact totalDegree_X_pow _ _
    · simpa only [a, totalDegree_neg, totalDegree_X_pow] using hi
  · rw [map_sub, he]
    exact Submodule.sub_starProjection_mem_orthogonal w

end TauCeti.SimplicialMesh
