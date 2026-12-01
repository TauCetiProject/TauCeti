/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Hilbert–Schmidt energy of an `L²` operator field

For an `L²` field `U` of operators on a finite-dimensional inner product space, the integral of
the squared pointwise Hilbert–Schmidt norm is the sum, over an orthonormal basis `b`, of the
squared `L²` norms of the fields `x ↦ U x (b i)`. For the gradient of a Sobolev function, these
fields are the directional derivatives.

## Main statements

* `MeasureTheory.Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq`:
  `∫ ‖U x‖_HS² dμ = ∑ i, ‖U(·)(b i)‖²` for `U ∈ L²`.
-/

public section

namespace MeasureTheory

variable {α 𝕜 V W ι : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [Fintype ι]

/-- **The Hilbert–Schmidt energy of an `L²` operator field is the sum of the energies of its
columns.** For `U ∈ L²` and an orthonormal basis `b` of the source, the integral of
`‖U x‖_HS²` is the sum of the squared `L²` norms of `x ↦ U x (b i)`. Completeness of the source is
supplied by the finite basis. -/
theorem Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq (U : Lp (V →L[𝕜] W) 2 μ)
    (b : OrthonormalBasis ι 𝕜 V) :
    letI := b.toBasis.finiteDimensional_of_finite
    letI := FiniteDimensional.completeSpace 𝕜 V
    ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ =
      ∑ i, ‖(ContinuousLinearMap.apply 𝕜 W (b i)).compLpL 2 μ U‖ ^ 2 := by
  simp_rw [ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_sum _ b, ← Lp.integral_norm_sq_eq_norm_sq]
  rw [← integral_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_norm_pow two_ne_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦
    (ContinuousLinearMap.apply 𝕜 W (b i)).coeFn_compLpL U] with x hx
  simp only [hx, ContinuousLinearMap.apply_apply]

end MeasureTheory
