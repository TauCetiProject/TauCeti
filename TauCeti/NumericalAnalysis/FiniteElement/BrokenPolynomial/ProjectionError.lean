/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# Approximation by the broken L² projection

The cellwise Bramble–Hilbert estimate gives an order-`r` L² error bound for the
orthogonal projection onto broken polynomials of degree at least `r - 1`.
It applies both to the pressure and to the divergence in the mixed diffusion method.
The constant is uniform in the mesh and the polynomial degree. At order zero the
bound reduces to contractivity of the complementary projection.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Lemma 4.3.8.
-/

public section

open MeasureTheory

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d]

/-- Uniform L² approximation on shape-regular meshes. For data in Hʳ the error of
the broken L² projection is bounded by the mesh size to power `r` times the top
seminorm, up to a constant depending only on dimension, shape bound and order. -/
theorem exists_norm_sub_starProjection_brokenPolyLp_le (σ : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ k : ℕ, r ≤ k + 1 → ∀ u : Wkp volume M.domainOpens 2 r,
        ‖Wkp.value r u - (M.brokenPolyLp 2 k).starProjection (Wkp.value r u)‖ ≤
          C * M.meshSize ^ r * Wkp.seminorm r r le_rfl u := by
  obtain _ | s := r
  · refine ⟨1, zero_le_one, fun M _ k _ u ↦ ?_⟩
    rw [pow_zero, one_mul, one_mul, Wkp.seminorm_zero_apply,
      ← Submodule.starProjection_orthogonal_val]
    exact Submodule.norm_starProjection_apply_le _ _
  obtain ⟨C, hC, hK⟩ := exists_bramble_hilbert_of_cellDiam_le (d := d) (p := 2) σ s
  refine ⟨C, hC, fun M hM k hk u ↦ ?_⟩
  let v := fun i ↦ Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u
  choose b hb w hw hbound using fun i ↦ hK (M.cell i) (hM i) (v i)
  choose q hq heval using fun i ↦ (mem_polynomialsDegLE_iff (Fin d)).mp (hb i)
  have hmem : q ∈ M.brokenPoly k :=
    M.mem_brokenPoly.mpr fun i ↦ (hq i).trans (Nat.le_of_succ_le_succ hk)
  -- Compare with the family of independent Bramble–Hilbert polynomials.
  refine le_trans (b := ‖Wkp.value (s + 1) u - M.brokenPolyToLp 2 q‖) ?_ ?_
  · rw [← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem (M.brokenPolyToLp_mem_brokenPolyLp.mpr hmem)
  have he (i : Fin M.numCells) :
      ⇑(Wkp.value (s + 1) (w i)) =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)]
        ⇑(Wkp.value (s + 1) u - M.brokenPolyToLp 2 q) := by
    have hsub := Lp.coeFn_sub (Wkp.value (s + 1) u) (M.brokenPolyToLp 2 q)
    have hcell := ae_mono
      (Measure.restrict_mono_set volume (M.cell i).cellOpen_subset_closedInterior)
    filter_upwards [hw i, Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) (s + 1) u,
      (M.coeFn_brokenPolyToLp 2 q i).filter_mono hcell,
      (M.ae_restrict_domainOpens_iff.mp hsub i).filter_mono hcell] with x hx hv hq' hx'
    simp only [hx, v, hv, hx', Pi.sub_apply, hq', heval i]
  -- Sum the squared local bounds, then replace the cell diameters by the mesh size.
  have hp : (2 : ENNReal) ≠ ⊤ := by simp
  have hpos : 0 < (2 : ENNReal).toReal := by simp
  have hnonneg := mul_nonneg (pow_nonneg M.meshSize_nonneg (s + 1))
    (apply_nonneg (Wkp.seminorm (s + 1) (s + 1) le_rfl) u)
  rw [mul_assoc, ← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC hnonneg) hpos,
    M.norm_rpow_eq_sum_of_ae_eq (by simp) hp _ (fun i ↦ Wkp.value (s + 1) (w i)) he,
    Real.mul_rpow hC hnonneg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (M.sum_cellDiam_pow_mul_seminorm_rpow_le hp (s + 1) le_rfl u) (Real.rpow_nonneg hC _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Real.mul_rpow hC (mul_nonneg (pow_nonneg (M.cell i).cellDiam_nonneg _)
    (apply_nonneg _ _))]
  apply Real.rpow_le_rpow (norm_nonneg _) _ hpos.le
  have h := hbound i 0 (Nat.zero_le _)
  rw [Wkp.seminorm_zero_apply, Nat.sub_zero, mul_assoc] at h
  exact h

end TauCeti.SimplicialMesh
