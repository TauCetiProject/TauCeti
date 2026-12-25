/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.RiemannSum
import TauCeti.Examples.Combinatorics.Tiling.Lozenge.CharacteristicFunction
import TauCeti.Examples.Combinatorics.Tiling.Lozenge.GoodTorusSizes
import TauCeti.Examples.Combinatorics.Tiling.Lozenge.KernelAngles

/-!
# Checks: inverse twisted Kasteleyn matrices for uniform weights

For uniform weights the zero angle is `θ₀ = 2π/3`, and every `n ≡ 1` modulo `3` is a good torus size
(`three_mul_add_one_mem_goodTorusSizes_two_pi_div_three` in `Lozenge/GoodTorusSizes.lean`). So on
the square tori of these sizes all four matrices `K_{ab}` are invertible, and
`K_{ab}⁻¹(B(0), W(0)) → G(0) = 1/3`, the density of each type of lozenge. The size `3` is not
good, and on the `3 × 3` torus `det K₀₀ = 0` (see `Torus/Fourier.lean`).
-/

public section

open Filter Topology

namespace TauCeti.Examples.TorusRiemannSumChecks

/-- For uniform weights the good torus sizes include every `n ≡ 1` modulo `3`. -/
theorem three_mul_add_one_mem_goodTorusSizes_lozengeZeroAngleFst (m : ℕ) :
    3 * m + 1 ∈ goodTorusSizes (lozengeZeroAngleFst 1 1 1) := by
  rw [LozengeCharFun.lozengeZeroAngleFst_one_one_one]
  exact GoodTorusSizes.three_mul_add_one_mem_goodTorusSizes_two_pi_div_three m

/-- For uniform weights all four matrices `K_{ab}` are invertible on the torus of size
`(3m + 1) × n₂`. -/
example (m n₂ : ℕ) [NeZero n₂] (a b : Fin 2) :
    (twistedKasteleyn (3 * m + 1) n₂ (fun _ => 1) a b).det ≠ 0 :=
  det_twistedKasteleyn_ne_zero_of_mem_goodTorusSizes (w := fun _ => 1) one_ne_zero one_ne_zero
    (three_mul_add_one_mem_goodTorusSizes_lozengeZeroAngleFst m) a b

/-- For uniform weights `K_{ab}⁻¹(B(0), W(0)) → 1/3` on the square tori of size `3m + 1`, for all
four twists. -/
example (a b : Fin 2) :
    Tendsto (fun m : ℕ => (twistedKasteleyn (3 * m + 1) (3 * m + 1) (fun _ => 1) a b)⁻¹ 0 0) atTop
      (𝓝 (1 / 3)) := by
  have h := IsLiquidWeights.tendsto_inv_twistedKasteleyn (w := fun _ => 1)
    LozengeCharFun.isLiquidWeights_one_one_one (n₁ := fun m : ℕ => 3 * m + 1)
    (n₂ := fun m : ℕ => 3 * m + 1) (l := atTop)
    (tendsto_atTop_mono (fun m => show m ≤ 3 * m + 1 by omega) tendsto_id)
    (.of_forall three_mul_add_one_mem_goodTorusSizes_lozengeZeroAngleFst) (R := 1)
    (.of_forall fun m => (one_mul _).ge) a b 0 (v' := fun _ => 0) (v := fun _ => 0)
    (.of_forall fun m => sub_self _)
  rw [LozengeKernelAngles.lozengeKernel_one_one_one_zero] at h
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h

end TauCeti.Examples.TorusRiemannSumChecks
