/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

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
  -- Glue the cell estimates with the same constant on every summand.
  have hmesh := M.meshSize_nonneg
  rw [Wkp.seminorm_succ_self_apply, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_mul' (norm_nonneg _)]
  simp only [ofReal_norm, Lp.eNorm_def, M.restrict_domainOpens, M.restrict_domain]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun i ↦ ?_
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen, ← eLpNorm_congr_ae (he i),
    ← eLpNorm_congr_ae (Wkp.iteratedGradient_restrictL_ae (M.cellOpen_le_domainOpens i) s u),
    ← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul' (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h := hbound i 0 (Nat.zero_le _)
  rw [Wkp.seminorm_zero_apply, Nat.sub_zero, Wkp.seminorm_succ_self_apply] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (M.cell i).cellDiam_nonneg
    (by rw [Affine.Simplex.cellDiam_def]; exact M.diam_le_meshSize i) _) hC

end TauCeti.SimplicialMesh
