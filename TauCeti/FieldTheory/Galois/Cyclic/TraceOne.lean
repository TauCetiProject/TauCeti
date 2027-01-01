/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Elements of trace one for a field endomorphism

Let `σ` be an endomorphism of a field `L` with an element of minimal period `m > 0`. Some element
`c` fixed by `σ ^ m` has orbit sum `c + σ c + ⋯ + σ ^ (m - 1) c = 1`. Such an element is used to
average semilinear data over a cyclic orbit in Galois descent.

## Main results

* `RingHom.exists_sum_iterate_eq_one`: existence of `c`, under the hypotheses above.

## References

* S. Lang, *Algebra*, Chapter VI (independence of characters and the trace).
-/

public section

open Finset Function

namespace RingHom

/-- If `σ` has an element of minimal period `m > 0`, some element `c` fixed by `σ ^ m` has
`∑ k < m, σ ^ k c = 1`. -/
theorem exists_sum_iterate_eq_one {L : Type*} [Field L] (σ : L →+* L) {m : ℕ} (hm : 0 < m)
    {c₀ : L} (hc₀ : minimalPeriod σ c₀ = m) :
    ∃ c : L, σ^[m] c = c ∧ ∑ k ∈ Finset.range m, σ^[k] c = 1 := by
  -- the orbit of `c₀` consists of distinct nodes, so some power sum over it does not vanish
  obtain ⟨n, -, hn⟩ := TauCeti.exists_lt_card_sum_mul_pow_ne_zero (s := Finset.range m)
    (θ := fun i ↦ σ^[i] c₀) (w := 1)
    (by simpa only [Finset.coe_range, hc₀] using iterate_injOn_Iio_minimalPeriod (f := σ) (x := c₀))
    ⟨0, Finset.mem_range.2 hm, one_ne_zero⟩
  simp only [Pi.one_apply, one_mul, ← iterate_map_pow σ] at hn
  set d : L := c₀ ^ n
  set s : L := ∑ k ∈ Finset.range m, σ^[k] d with hs
  have hdm : σ^[m] d = d := by rw [iterate_map_pow, ← hc₀, iterate_minimalPeriod]
  have hσs : σ s = s :=
    isFixedPt_sum_range_iterate_of_isPeriodicPt (τ := σ.toAddMonoidHom) (p := m) hdm
  have hfix (k : ℕ) : σ^[k] (d * s⁻¹) = σ^[k] d * s⁻¹ := by
    rw [iterate_map_mul, ← coe_pow, map_inv₀, coe_pow, iterate_fixed hσs]
  refine ⟨d * s⁻¹, by rw [hfix, hdm], ?_⟩
  simp only [hfix]
  rw [← sum_mul, ← hs, mul_inv_cancel₀ hn]

end RingHom
