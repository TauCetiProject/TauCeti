/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Interval
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Symmetrizer
import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Positive Markov traces at real Hecke parameters

For a real nonzero parameter `q`, the Ocneanu trace with Markov parameter `z` is positive
exactly when its native projection parameter `(z + q⁻¹) / (q + q⁻¹)` is real and belongs to
`TauCeti.positiveMarkovSet (q²)`: Wenzl's closed interval together with the discrete values
`TauCeti.wenzlParam d (q²)` for nonzero integers `d`.

This includes `q = ±1`. At these parameters the interval collapses to the projection parameter
`1/2`, or Markov parameter `0`. Positivity there follows by taking the limit of the positive
finite-colour traces with Markov parameters `q / (r + 1)`. Polynomial dependence of the
Ocneanu trace on its Markov parameter makes this a pointwise limit on the entire algebra.
The discrete traces at `q = ±1` are already supplied by the finite geometric atomic models.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Theorem 3.6(a), for the classification away from `q² = 1`.
* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, Remark after Theorem 1.1, for the group-algebra case.
-/

public section

open Filter Topology
open scoped ComplexOrder

namespace TauCeti.InfiniteTypeAHeckeAlgebra

variable (q : ℂˣ) [hq : Fact (IsSelfAdjoint (q : ℂ))]

/-- At `q² = 1`, the Ocneanu trace with Markov parameter zero is positive. It is the limit
of the finite positive-colour traces with uniform weights as the number of colours grows. -/
theorem ocneanuTrace_zero_star_mul_self_nonneg_of_sq_eq_one (hQ : (q : ℂ) ^ 2 = 1)
    (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    0 ≤ ocneanuTrace ℂ q 0 (star x * x) := by
  have hpos (r : ℕ) :
      0 ≤ ocneanuTrace ℂ q ((q : ℂ) / (r + 1)) (star x * x) := by
    have hc : ((r + 1 : ℂ)⁻¹) * ∑ a ∈ Finset.range (r + 1), ((q : ℂ) ^ 2) ^ a = 1 := by
      have hr : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      simpa [hQ] using inv_mul_cancel₀ hr
    have hp : (q : ℂ) ^ (2 * r + 1) = q := by
      rw [pow_add, pow_mul, hQ]
      simp
    have h := ocneanuTrace_star_mul_self_nonneg_geometric hc x
    rw [hp] at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hz : Tendsto (fun r : ℕ => (q : ℂ) / (r + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (q : ℂ)).comp (tendsto_add_atTop_nat 1)
  have hlim := (ocneanuPoly ℂ q (star x * x)).continuous.continuousAt.tendsto.comp hz
  simp only [eval_ocneanuPoly] at hlim
  exact ge_of_tendsto' hlim hpos

private theorem nonneg_of_interval {z : ℂ} {η : ℝ}
    (hη : η ∈ Set.Icc
      (min (1 / (1 + ((q : ℂ) ^ 2).re)) (((q : ℂ) ^ 2).re / (1 + ((q : ℂ) ^ 2).re)))
      (max (1 / (1 + ((q : ℂ) ^ 2).re)) (((q : ℂ) ^ 2).re / (1 + ((q : ℂ) ^ 2).re))))
    (hs : (q : ℂ) * z = (((1 + ((q : ℂ) ^ 2).re) * η - 1 : ℝ) : ℂ))
    (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    0 ≤ ocneanuTrace ℂ q z (star x * x) := by
  let Q := ((q : ℂ) ^ 2).re
  have hQc : (Q : ℂ) = (q : ℂ) ^ 2 :=
    (Complex.re_eq_ofReal_of_isSelfAdjoint (hq.out.pow 2)).1 rfl |>.symm
  have hQ₀ : 0 ≤ Q := (Complex.nonneg_iff.mp hq.out.sq_nonneg).1
  have hd : 0 < 1 + Q := by positivity
  rcases lt_trichotomy Q 1 with hQ | hQ | hQ
  · have hb : Q / (1 + Q) ≤ 1 / (1 + Q) :=
      div_le_div_of_nonneg_right hQ.le hd.le
    rw [min_eq_right hb, max_eq_left hb] at hη
    apply ocneanuTrace_star_mul_self_nonneg_of_lt_one q (by rw [← hQc]; exact_mod_cast hQ)
    · rw [hs, ← hQc, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact_mod_cast (by linarith [(div_le_iff₀ hd).mp hη.1] : Q - 1 ≤ (1 + Q) * η - 1)
    · rw [hs]
      exact_mod_cast (by linarith [(le_div_iff₀ hd).mp hη.2] : (1 + Q) * η - 1 ≤ 0)
  · have hQ' : ((q : ℂ) ^ 2).re = 1 := hQ
    have hη' : η = 1 / 2 := by
      norm_num [hQ'] at hη
      exact hη
    have hz : z = 0 := by
      have hs₀ : (q : ℂ) * z = 0 := by
        rw [hQ', hη'] at hs
        norm_num at hs ⊢
        exact hs
      exact (mul_eq_zero.mp hs₀).resolve_left q.ne_zero
    rw [hz]
    exact ocneanuTrace_zero_star_mul_self_nonneg_of_sq_eq_one q
      (by rw [← hQc, hQ]; norm_num) x
  · have hb : 1 / (1 + Q) ≤ Q / (1 + Q) :=
      div_le_div_of_nonneg_right hQ.le hd.le
    rw [min_eq_left hb, max_eq_right hb] at hη
    apply ocneanuTrace_star_mul_self_nonneg_of_one_lt q (by rw [← hQc]; exact_mod_cast hQ)
    · rw [hs]
      exact_mod_cast (by linarith [(div_le_iff₀ hd).mp hη.1] : 0 ≤ (1 + Q) * η - 1)
    · rw [hs, ← hQc, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact_mod_cast (by linarith [(le_div_iff₀ hd).mp hη.2] : (1 + Q) * η - 1 ≤ Q - 1)

/-- **Wenzl's classification at real parameters, including `q = ±1`.** The Ocneanu trace is
positive for the involution fixing the generators exactly when its native projection parameter
is real and lies in Wenzl's interval or is one of his discrete parameters. -/
theorem ocneanuTrace_nonneg_iff_of_isSelfAdjoint (z : ℂ) :
    (∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) ↔
      ∃ η ∈ positiveMarkovSet ((q : ℂ) ^ 2).re,
        (z + ((q⁻¹ : ℂˣ) : ℂ)) / ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) = η := by
  refine ⟨exists_mem_positiveMarkovSet_of_ocneanuTrace_nonneg q z, ?_⟩
  rintro ⟨η, hη, hz⟩ x
  have hQ : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one hq.out.sq_nonneg).ne'
  have hqq : (q : ℂ) * ↑q⁻¹ = 1 := q.mul_inv
  have hd : (q : ℂ) + ↑q⁻¹ ≠ 0 := by
    intro h
    apply hQ
    linear_combination (q : ℂ) * h - hqq
  have hz' := (div_eq_iff hd).mp hz
  have hQc : ((((q : ℂ) ^ 2).re : ℝ) : ℂ) = (q : ℂ) ^ 2 :=
    (Complex.re_eq_ofReal_of_isSelfAdjoint (hq.out.pow 2)).1 rfl |>.symm
  rcases mem_positiveMarkovSet.mp hη with hη | ⟨d, _, hdη⟩
  · apply nonneg_of_interval q hη ?_ x
    push_cast
    rw [hQc]
    linear_combination (q : ℂ) * hz' + ((η : ℂ) - 1) * hqq
  · apply ocneanuTrace_star_mul_self_nonneg_of_wenzlParam d ?_ x
    have hηc : wenzlParam d ((q : ℂ) ^ 2) = (η : ℂ) := by
      have hm : ((wenzlParam d ((q : ℂ) ^ 2).re : ℝ) : ℂ) =
          wenzlParam d (((q : ℂ) ^ 2).re : ℂ) :=
        map_wenzlParam Complex.ofRealHom d ((q : ℂ) ^ 2).re
      rw [hQc, hdη] at hm
      exact hm.symm
    rw [hηc]
    linear_combination hz'

end TauCeti.InfiniteTypeAHeckeAlgebra
