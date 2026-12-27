/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.LargeParameter

/-!
# A large-parameter limit of the Kummer function

For arbitrary fixed complex `c` and `z`, the ordinary Kummer function
`Γ(2k + c) 𝐌(k, 2k + c, z)` tends to `exp (z / 2)` as the natural number `k` tends to infinity.
This is the case `a = k`, `b = 2k + c` of the bound
`Complex.norm_Gamma_mul_regularizedHGFun_sub_exp_le`, in which `2a - b = -c` stays fixed.
The real part of `2k + c` is eventually at least `1`, so no restriction on `c` is needed.
This asymptotic is used in minimal-solution arguments for the incomplete-gamma continued
fractions; see [DLMF, §8.9](https://dlmf.nist.gov/8.9).
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- The ordinary Kummer function with upper parameter `k` and lower parameter `2k + c`
converges to `exp (z / 2)` for every fixed pair of complex numbers `c` and `z`. -/
theorem tendsto_Gamma_mul_regularizedHGFun_nhds_exp_div_two (c z : ℂ) :
    Tendsto (fun k : ℕ => Gamma (2 * k + c) *
      regularizedHGFun {(k : ℂ)} {2 * k + c} z) atTop (𝓝 (exp (z / 2))) := by
  have hre : Tendsto (fun k : ℕ => (2 * (k : ℂ) + c).re) atTop atTop := by
    simpa using tendsto_atTop_add_const_right _ c.re
      (tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_two' ℝ))
  have hnorm : Tendsto (fun k : ℕ => ‖2 * (k : ℂ) + c‖) atTop atTop :=
    tendsto_atTop_mono (fun _ => re_le_norm _) hre
  have hbound : Tendsto (fun k : ℕ => (‖c‖ + 1) / ‖2 * (k : ℂ) + c‖ *
      Real.exp (4 * (1 + ‖c‖) * ‖z‖)) atTop (𝓝 0) := by
    simpa using (hnorm.const_div_atTop (‖c‖ + 1)).mul_const (Real.exp (4 * (1 + ‖c‖) * ‖z‖))
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hbound)
  filter_upwards [hre.eventually_ge_atTop 1] with k hk
  simpa using norm_Gamma_mul_regularizedHGFun_sub_exp_le (a := k)
    (norm_le_norm_add_natCast_of_one_le_re hk) le_rfl

end Complex
