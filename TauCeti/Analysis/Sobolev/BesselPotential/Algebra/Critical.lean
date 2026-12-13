/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.Local.CriticalProduct

/-!
# `H¹` of the plane is not an algebra

For `s > d / 2`, `d` the dimension of `E`, the real functions in the Sobolev space `H^s(E)` are
closed under pointwise multiplication (`TemperedDistribution.mul_mem_realSobolevFunctions`), because
they are bounded. This file shows that the endpoint `s = d / 2` is excluded: in the plane, `d = 2`,
some real function `f ∈ H¹` has `f ^ 2 ∉ H¹`
(`TemperedDistribution.exists_mul_self_notMem_realSobolevFunctions_one`).

The example is the element of `W^{1,2}(E)` that `TauCeti.exists_w1p_not_exists_w1p_value_ae_eq_mul`
provides, `f(x) = χ(x) (-log ‖x‖) ^ (1/4)` for a bump function `χ` equal to `1` near the origin,
whose square is not the value of any element of `W^{1,2}(E)`. By Calderón's identification of
`H^{k,p}` with `W^{k,p}` for `1 < p < ∞`, `f` lies in `H¹`
(`TauCeti.Wkp.value_mem_realSobolevFunctions`), while every function in `H¹` is the value of an
element of `W^{1,2}(E)`
(`TemperedDistribution.exists_w1p_value_ae_eq_of_mem_realSobolevFunctions`), which `f ^ 2` is not.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, second edition, Theorem 4.39 (the algebra
  property for `kp > n`).
* L. C. Evans, *Partial Differential Equations*, second edition, §5.6.3 (unbounded functions in the
  borderline Sobolev class `W^{1,n}`).
-/

public section

open MeasureTheory Module TauCeti
open scoped ENNReal

namespace TemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`H¹` of the plane is not an algebra.** In dimension two the real functions in the Sobolev
space `H^s` are closed under multiplication for `s > 1`
(`TemperedDistribution.mul_mem_realSobolevFunctions`), but not for `s = 1`: some real `f ∈ H¹`
has `f ^ 2 ∉ H¹`. One example is `f(x) = χ(x) (-log ‖x‖) ^ (1/4)` for a bump function `χ` equal
to `1` near the origin. -/
theorem exists_mul_self_notMem_realSobolevFunctions_one (hE : finrank ℝ E = 2) :
    ∃ f ∈ realSobolevFunctions E 1 2, f * f ∉ realSobolevFunctions E 1 2 := by
  -- Work with the exponent `p = d`, which is `2`.
  suffices h : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p = finrank ℝ E →
      ∃ f ∈ realSobolevFunctions E 1 p, f * f ∉ realSobolevFunctions E 1 p from
    h 2 (by rw [hE, Nat.cast_ofNat])
  intro p _ hp
  have hp1 : 1 < p := by rw [hp, hE]; norm_num
  have hp_top : p ≠ ∞ := by rw [hp]; exact ENNReal.natCast_ne_top _
  subst hp
  obtain ⟨u, hu⟩ := exists_w1p_not_exists_w1p_value_ae_eq_mul (μ := (volume : Measure E))
    (by omega)
  -- The value of `u ∈ W^{1,2}(E)` is in `H¹` by Calderón's identification.
  have hf := Wkp.value_mem_realSobolevFunctions hp1 hp_top (k := 1) u
  have e : Wkp.value 1 u = W1p.value u := Wkp.value_one u
  rw [Nat.cast_one, e] at hf
  -- If its square were in `H¹`, it would be the value of an element of `W^{1,2}(E)`.
  refine ⟨W1p.value u, hf, fun hff ↦ hu ?_⟩
  obtain ⟨w, hw⟩ := exists_w1p_value_ae_eq_of_mem_realSobolevFunctions hp1 hp_top le_rfl hff
  exact ⟨w, hw⟩

end TemperedDistribution
