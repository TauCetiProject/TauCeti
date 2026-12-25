/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

/-!
# Polynomial approximation and nodal bounds in the scaled seminorm of a cell

This file proves two estimates for the scaled seminorm `‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)}`
(`TauCeti.SimplicialMesh.cellSeminorm`) on a cell `K` of a simplicial mesh with `h_K ≤ σ ρ_K`, for
`1 ≤ p ≤ ∞` and with constants independent of the mesh and of the cell:

* `TauCeti.SimplicialMesh.exists_cellSeminorm_firstOrder_sub_le`: a `W^{s+1,p}` function, `s ≤ k`,
  is within `C h_K^(s+1) |u|_{s+1,p,K}` of a polynomial of degree at most `k`;
* `TauCeti.SimplicialMesh.exists_cellSeminorm_lagrangeEquivW1p_le`: a Lagrange function of positive
  degree with nodal values at most `B` on `K` has scaled seminorm at most `C h_K^(d/p) B`.

Together they reduce the approximation properties of an operator into the Lagrange space to the
comparison of its nodal values with those of polynomials.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, (4.3.8) and Section 4.5.
-/

public section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Bramble–Hilbert for the scaled seminorm.** For `s ≤ k`, on a shape-regular cell a `W^{s+1,p}`
function is within `C h_K^(s+1) |u|_{s+1,p,K}` of a polynomial of degree at most `k` in the
scaled seminorm. -/
theorem exists_cellSeminorm_firstOrder_sub_le (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ k, ∀ (M : SimplicialMesh d) (i : Fin M.numCells),
      (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
      ∀ u : Wkp volume M.domainOpens p (s + 1), ∃ q : polynomialsDegLE (Fin d) k,
        M.cellSeminorm i
            (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val) ≤
          C * ((M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
            (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) := by
  choose C hC hBH using fun s ↦ exists_bramble_hilbert_of_cellDiam_le (d := d) (p := p) σ s
  refine ⟨∑ s ∈ Finset.range (k + 1), 2 * C s,
    Finset.sum_nonneg fun s _ ↦ mul_nonneg zero_le_two (hC s), fun s hs M i hi u ↦ ?_⟩
  obtain ⟨q, hq, w, hw, hwj⟩ := hBH s (M.cell i) hi
    (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)
  let r : polynomialsDegLE (Fin d) k := ⟨q, polynomialsDegLE_mono _ hs hq⟩
  refine ⟨r, ?_⟩
  -- The remainder on the cell is the first-order part of `w`.
  have hfirst : W1p.restrictL (M.cellOpen_le_domainOpens i) (Wkp.firstOrder s u -
      (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k r)).val) = Wkp.firstOrder s w := by
    refine W1p.ext_value_ae ?_
    rw [map_sub]
    filter_upwards [W1p.value_sub_ae (W1p.restrictL (M.cellOpen_le_domainOpens i)
        (Wkp.firstOrder s u)) (W1p.restrictL (M.cellOpen_le_domainOpens i)
          (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k r)).val),
      W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) (Wkp.firstOrder s u),
      M.value_restrictL_lagrangeOfPolynomial_ae (p := p) r i, hw,
      Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) (s + 1) u] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.sub_apply, h₂, h₃, Wkp.value_firstOrder, Wkp.value_firstOrder, h₄, h₅]
  have h₀ := hwj 0 (Nat.zero_le _)
  have h₁ := hwj 1 (by omega)
  rw [Wkp.seminorm_zero_apply, Nat.sub_zero] at h₀
  rw [Wkp.seminorm_one_apply, Nat.add_sub_cancel] at h₁
  have h₁' := mul_le_mul_of_nonneg_left h₁ (M.cell i).cellDiam_nonneg
  rw [cellSeminorm_apply, Affine.Simplex.cellSeminorm_apply, hfirst, Wkp.value_firstOrder]
  refine (add_le_add h₀ h₁').trans ?_
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun s ↦ 2 * C s) (fun s _ ↦ mul_nonneg zero_le_two (hC s))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    (mul_nonneg (pow_nonneg (M.cell i).cellDiam_nonneg _) (apply_nonneg _ _)))

/-- **From nodal values to the scaled seminorm.** On a shape-regular cell, a Lagrange function of
positive degree whose values at the global nodes in the cell are at most `B` in absolute value has
scaled seminorm at most `C h_K^(d/p) B`. -/
theorem exists_cellSeminorm_lagrangeEquivW1p_le (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (i : Fin M.numCells),
      (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball → ∀ (v : M.lagrangeSpace k) {B : ℝ},
      (∀ x ∈ M.globalNodes k, x ∈ (M.cell i).closedInterior → |v.val x| ≤ B) →
      M.cellSeminorm i (M.lagrangeEquivW1p k p v).val ≤
        C * (M.cell i).cellDiam ^ ((d : ℝ) / p.toReal) * B := by
  obtain ⟨C, hC, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := d) (p := p) σ k
  refine ⟨C, hC, fun M i hi v B hB ↦ ?_⟩
  rw [cellSeminorm_apply, Affine.Simplex.cellSeminorm_apply]
  refine hpoly (M.cell i) hi _ (M.cellPolynomial k i v).property
    (M.value_restrictL_ae_cellPolynomial v (M.value_lagrangeEquivW1p_ae v) i) fun α ↦ ?_
  have hα := (M.cell i).node_mem_closedInterior hk α
  rw [← M.eqOn_cellPolynomial k v i hα]
  exact hB _ (M.range_node_subset_globalNodes k i (mem_range_self α)) hα

end TauCeti.SimplicialMesh
