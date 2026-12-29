/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.ContinuousRepresentative
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Polynomial approximation and nodal bounds in the scaled seminorm of a cell

This file proves local estimates for the scaled seminorm `‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)}`
(`TauCeti.SimplicialMesh.cellSeminorm`) on a cell `K` of a simplicial mesh with `h_K ≤ σ ρ_K`, for
`1 ≤ p ≤ ∞` and with constants independent of the mesh and of the cell:

* `TauCeti.SimplicialMesh.exists_cellSeminorm_firstOrder_sub_le`: a `W^{s+1,p}` function, `s ≤ k`,
  is within `C h_K^(s+1) |u|_{s+1,p,K}` of a polynomial of degree at most `k`;
* `TauCeti.SimplicialMesh.exists_cellSeminorm_lagrangeEquivW1p_le`: a Lagrange function of positive
  degree with nodal values at most `B` on `K` has scaled seminorm at most `C h_K^(d/p) B`;
* `TauCeti.SimplicialMesh.exists_interval_approximation`: on intervals the nodal interpolant
  gives a conforming approximation with first-order error on every cell.

Together they reduce the approximation properties of an operator into the Lagrange space to the
comparison of its nodal values with those of polynomials.
`TauCeti.SimplicialMesh.exists_sum_mul_cellSeminorm_sq_le_of_abs_le_sum` sums the nodal bound
for `p = 2` on shape-regular meshes with connected stars in dimension at least two, when the
nodal values are controlled by sums over touching cells.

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
  choose C hC happrox using fun s ↦ exists_polynomial_norm_sub_le (d := d) (p := p) σ s
  refine ⟨∑ s ∈ Finset.range (k + 1), 2 * C s,
    Finset.sum_nonneg fun s _ ↦ mul_nonneg zero_le_two (hC s), fun s hs M i hi u ↦ ?_⟩
  obtain ⟨q, P, hP, h₀, h₁, -⟩ := happrox s (M.cell i) hi
    (M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain)
    (M.cellOpen_le_domainOpens i) u
  let r : polynomialsDegLE (Fin d) k := ⟨q, polynomialsDegLE_mono _ hs q.property⟩
  refine ⟨r, ?_⟩
  -- The Lagrange function of the polynomial is its Sobolev version `P` on the mesh domain.
  have hr : (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k r)).val = P :=
    (M.coe_lagrangeEquivW1p_eq_iff _ P).2 (hP.trans (((M.eqOn_lagrangeOfPolynomial k r).symm.mono
      M.domainOpens_subset_domain).aeEq_restrict M.domainOpens.isOpen.measurableSet))
  have h₁' := mul_le_mul_of_nonneg_left h₁ (M.cell i).cellDiam_nonneg
  rw [cellSeminorm_apply, Affine.Simplex.cellSeminorm_apply, hr]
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

open scoped Classical in
/-- On shape-regular meshes with connected stars in dimension at least two, a nodal bound by
sums over touching cells gives a weighted L² estimate for the scaled cell seminorms. The
constant depends only on the dimension `d`, the positive degree `k`, the shape parameter `σ`
and the weight comparison factor `A` for touching cells. The weights may vary globally on a
graded mesh, and the Lagrange function being estimated may itself depend on the cell. -/
theorem exists_sum_mul_cellSeminorm_sq_le_of_abs_le_sum (hk : 0 < k)
    (hd : 2 ≤ d) (σ A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ w y : Fin M.numCells → ℝ, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ y i) →
      (∀ i j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        w i ≤ A * w j) →
      ∀ v : Fin M.numCells → M.lagrangeSpace k,
      (∀ i x, x ∈ M.globalNodes k → x ∈ (M.cell i).closedInterior →
        |(v i).val x| ≤
          ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty, y j) →
      ∑ i, (w i * M.cellSeminorm i (M.lagrangeEquivW1p k 2 (v i)).val) ^ 2 ≤
        C * ∑ j, volume.real (M.cell j).closedInterior * (w j * y j) ^ 2 := by
  obtain ⟨B, hB, hscale⟩ := exists_cellDiam_pow_le_mul_volume (d := d) σ
  obtain ⟨D, hD, hnode⟩ := exists_cellSeminorm_lagrangeEquivW1p_le (d := d) (p := 2) hk σ
  let N : ℝ := ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ)
  refine ⟨(A * D * √B) ^ 2 * (N * N), by unfold N; positivity,
    fun M hσ hM w y hw hy hcmp v hv ↦ ?_⟩
  let z := fun j ↦ √(volume.real (M.cell j).closedInterior) * (w j * y j)
  let X := fun i ↦ w i * M.cellSeminorm i (M.lagrangeEquivW1p k 2 (v i)).val
  have hlocal (i) : X i ≤ A * D * √B *
      ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty, z j := by
    have hi := hnode M i (hσ i) (v i) (hv i)
    rw [ENNReal.toReal_ofNat] at hi
    apply (mul_le_mul_of_nonneg_left hi (hw i)).trans
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij := (Finset.mem_filter.mp hj).2
    have h := Real.sqrt_le_sqrt (hscale M hσ hM (.inr hd) hij)
    rw [Real.sqrt_mul hB, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (M.cell i).cellDiam_nonneg,
      ← mul_div_assoc, mul_one] at h
    calc
      _ ≤ A * w j * (D * (√B * √(volume.real (M.cell j).closedInterior)) * y j) := by
        have := (M.cell i).cellDiam_nonneg
        have := hy j
        exact mul_le_mul (hcmp i j hij) (by gcongr) (by positivity)
          ((hw i).trans (hcmp i j hij))
      _ = _ := by unfold z; ring
  have h := M.sum_rpow_le_of_le_sum_inter_nonempty hσ
    (fun i ↦ mul_nonneg (hw i) (apply_nonneg _ _))
    (fun j ↦ mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hw j) (hy j)))
    (r := 2) one_le_two hlocal
  simpa only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, X, z, N,
    mul_pow, Real.sq_sqrt (measureReal_nonneg)] using h

/-- On interval meshes, nodal interpolation into the continuous Lagrange space of
positive degree controls the scaled error on each cell by its length times the local
Lᵖ norm of the derivative. The constant depends only on `k` and `p`. -/
theorem exists_interval_approximation (hk : 0 < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : SimplicialMesh 1,
      ∀ u : W1p volume M.domainOpens p, ∃ v ∈ M.lagrangeSubmoduleW1p k M.domainOpens p,
        ∀ i, M.cellSeminorm i (u - v) ≤ D * (M.cell i).cellDiam *
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ := by
  obtain ⟨D, hD, h⟩ := exists_globalInterpolation_norm_value_add_mul_norm_gradient_le
    (d := 1) (p := p) 1 hk (Nat.zero_le k) (by
      simpa [or_comm, eq_comm] using (Fact.out : 1 ≤ p).eq_or_lt)
  refine ⟨D, hD, fun M u ↦ ?_⟩
  obtain ⟨f, hf, hu⟩ := M.hasConnectedStars_one.exists_continuousOn_domain_value_ae_eq
    (r := 1) (p := p) (by simpa [or_comm, eq_comm] using (Fact.out : 1 ≤ p).eq_or_lt) u
  obtain ⟨v, hv, he⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes hk f
  refine ⟨_, (M.lagrangeEquivW1p k p ⟨v, hv⟩).property, fun i ↦ ?_⟩
  have hlocal := h M (u : Wkp volume M.domainOpens p 1) hf hu ⟨v, hv⟩ he i
    (by rw [one_mul, (M.cell i).cellDiam_eq_cellInball])
  dsimp only at hlocal
  -- The interpolation estimate has order 0 + 1, with Wkp of order one equal to W1p.
  erw [Wkp.seminorm_one_apply 0, Wkp.firstOrder_zero, Wkp.firstOrder_zero, Wkp.restrictL_one,
    pow_one] at hlocal
  rw [cellSeminorm_apply, Affine.Simplex.cellSeminorm_apply]
  exact hlocal

end TauCeti.SimplicialMesh
