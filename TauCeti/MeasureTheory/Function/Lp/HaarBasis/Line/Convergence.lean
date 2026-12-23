/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Projection
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.UMD
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Multiplier

/-!
# Unconditional Haar expansions on shifted grids of the line

On every compatible shifted dyadic grid, a finite UMD cube bound gives an unconditional
decomposition of Bochner `Lᵖ(ℝ; E)` for `1 < p < ∞`. The index set consists of individual
cells at all integer generations: convergence is over arbitrary finite sets of cells,
without an ordering of the generations or a common root cell.

The associated bounded scalar multipliers have operator norm at most the cube bound times
the supremum norm of their coefficients. This holds over both real and complex scalars,
with coefficients allowed to vary between cells in the same generation. The existing
`ProjectionFamily.Unconditional` API supplies their series, coordinate and product laws.
These expansions supply the unconditional input decomposition for Haar shifts on the line.

The passage from density and finite bounds to unconditional convergence uses
`TauCeti.ProjectionFamily.unconditional_of_dense_of_bound`, as in the unit-interval
construction in `TauCeti.MeasureTheory.Function.Lp.HaarBasis.Convergence`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal lp

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- Every finite scalar multiplier of the line Haar projections has operator norm at most
the UMD cube bound times a uniform bound on its coefficients. The bound is uniform in
the compatible grid, the cells and their generations, for every finite `p ≥ 1`. -/
theorem CubeBound.norm_sum_smul_gridHaarProjection_le
    (hC : CubeBound 𝕜 E p C) (hp : p ≠ ∞) {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → 𝕜) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ‖∑ i ∈ s, a i • gridHaarProjection 𝕜 E p b i‖ ≤ C * M := by
  have hphase (ε : ℤ × ℤ → 𝕜) (hε : ∀ i, ‖ε i‖ = 1) :
      ‖∑ i ∈ s, ε i • gridHaarProjection 𝕜 E p b i‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
    intro f
    have he : (∑ i ∈ s, ε i • gridHaarProjection 𝕜 E p b i f) =ᵐ[volume]
        fun x ↦ ∑ i ∈ s, ε i • gridPiece b i f x := by
      simpa only [Finset.sum_fn, Pi.smul_apply] using (Lp.coeFn_finsetSum s _).trans
        (eventuallyEq_sum fun i _ ↦
          (Lp.coeFn_smul (ε i) _).trans ((gridHaarProjection_ae_eq (𝕜 := 𝕜) b i f).const_smul _))
    have h := hC.eLpNorm_sum_smul_gridPiece_le Fact.out hp b hb
      ((Lp.memLp f).locallyIntegrable Fact.out) s ε (fun i _ ↦ (hε i).le)
    rw [← eLpNorm_congr_ae he] at h
    simpa only [sum_apply, smul_apply, Lp.norm_def, ENNReal.toReal_mul,
      ENNReal.coe_toReal] using ENNReal.toReal_mono (by finiteness) h
  exact (norm_sum_smul_le_of_forall_norm_eq_one hphase hM ha).trans_eq (mul_comm M C)

/-- For `1 < p < ∞`, the cancellative Haar projections of every compatible shifted grid
of the line give an unconditional decomposition of Bochner `Lᵖ`. Its finite sums run
over arbitrary sets of cells, including cells from different generations. -/
theorem CubeBound.gridHaarProjectionFamily_unconditional
    (hC : CubeBound 𝕜 E p C) (hp1 : 1 < p) (hp : p ≠ ∞)
    {b : ℤ → ℝ} (hb : IsDyadicOffset b) :
    (gridHaarProjectionFamily 𝕜 E p hb).Unconditional := by
  apply (gridHaarProjectionFamily 𝕜 E p hb).unconditional_of_dense_of_bound
    (dense_gridHaarProjectionFamily_finiteSumsOfRanges hb hp1 hp) (C := C)
  intro s
  have he : (gridHaarProjectionFamily 𝕜 E p hb).partialSum s =
      ∑ i ∈ s, gridHaarProjection 𝕜 E p b i := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [ProjectionFamily.partialSum_apply, gridHaarProjectionFamily_component, sum_apply]
  rw [he]
  simpa only [one_smul, mul_one] using hC.norm_sum_smul_gridHaarProjection_le
    hp hb s (fun _ ↦ 1) zero_le_one (by simp)

/-- A bounded scalar multiplier of the unconditional line Haar expansion has norm at most
the UMD cube bound times the supremum norm of its coefficients, with no additional factor. -/
theorem CubeBound.norm_gridHaarProjectionFamily_multiplier_le
    (hC : CubeBound 𝕜 E p C) (hp1 : 1 < p) (hp : p ≠ ∞)
    {b : ℤ → ℝ} (hb : IsDyadicOffset b) (a : ℓ^∞(ℤ × ℤ, 𝕜)) :
    ‖(hC.gridHaarProjectionFamily_unconditional hp1 hp hb).multiplier a‖ ≤ C * ‖a‖ := by
  apply ProjectionFamily.Unconditional.norm_multiplier_le_of_forall_sum_le _ a (by positivity)
  intro s f
  have h := hC.norm_sum_smul_gridHaarProjection_le hp hb s a (norm_nonneg a)
    (fun i _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
  simpa only [sum_apply, smul_apply, gridHaarProjectionFamily_component] using
    (∑ i ∈ s, a i • gridHaarProjection 𝕜 E p b i).le_of_opNorm_le h f

end TauCeti.UMD
