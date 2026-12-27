/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power bounds under rescaling and multiplication by a complex power

If `g(x) = O(x^e)` as `x → ∞` along the real line, then `r^s g(kr) = O(r^{Re s + e})` for every
complex exponent `s` and every `k > 0`. This is how the large-argument decay of a special function
passes to a radial profile such as `r^{−ν} H⁽¹⁾_ν(kr)`.

## Main results

* `Asymptotics.IsBigO.cpow_smul_comp_mul_left_rpow`: `g = O(x^e)` implies
  `r^s • g(kr) = O(r^{Re s + e})` as `r → ∞`, for `k > 0`.
-/

public section

open Filter

namespace Asymptotics

/-- **Rescaling a power bound and multiplying by a complex power.** If `g(x) = O(x^e)` as
`x → ∞`, then `r^s g(kr) = O(r^{Re s + e})` as `r → ∞`, for every complex `s` and every `k > 0`. -/
theorem IsBigO.cpow_smul_comp_mul_left_rpow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℝ → E} {e k : ℝ} (hg : g =O[atTop] fun x ↦ x ^ e) (hk : 0 < k) (s : ℂ) :
    (fun r : ℝ ↦ (r : ℂ) ^ s • g (k * r)) =O[atTop] fun r ↦ r ^ (s.re + e) := by
  have hpos := eventually_gt_atTop (0 : ℝ)
  have hs : (fun r : ℝ ↦ (r : ℂ) ^ s) =O[atTop] fun r ↦ r ^ s.re :=
    IsBigO.of_norm_eventuallyLE (hpos.mono fun r hr ↦
      (Complex.norm_cpow_eq_rpow_re_of_pos hr s).le)
  refine (hs.smul (hg.comp_mul_left_rpow hk (tendsto_id.const_mul_atTop hk) hpos)).congr' .rfl
    (hpos.mono fun r hr ↦ ?_)
  exact (Real.rpow_add hr _ _).symm

end Asymptotics
