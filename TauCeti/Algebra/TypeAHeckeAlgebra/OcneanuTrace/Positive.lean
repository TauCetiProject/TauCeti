/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Basic
import TauCeti.Algebra.Ring.Units
import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Interval
import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Symmetrizer

/-!
# Positive Markov traces at real Hecke parameters

For a real nonzero parameter `q`, the Ocneanu trace with Markov parameter `z` is positive
exactly when its native projection parameter `(z + q⁻¹) / (q + q⁻¹)` is real and belongs to
`TauCeti.positiveMarkovSet (q²)`: Wenzl's closed interval together with the discrete values
`TauCeti.wenzlParam d (q²)` for nonzero integers `d`.

This includes `q = ±1`. At these parameters the interval collapses to the projection parameter
`1/2`, or Markov parameter `0`, whose positivity is part of
`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_star_mul_self_nonneg_of_mem_uIcc`. The discrete
traces at `q = ±1` are already supplied by the finite geometric atomic models.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Theorem 3.6(a), for the classification away from `q² = 1`.
* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, Remark after Theorem 1.1, for the group-algebra case.
-/

public section

open scoped ComplexOrder

namespace TauCeti.InfiniteTypeAHeckeAlgebra

variable (q : ℂˣ) [hq : Fact (IsSelfAdjoint (q : ℂ))]

/-- **Positive Markov traces at real parameters, including `q = ±1`.** The Ocneanu trace is
positive for the involution fixing the generators exactly when its native projection parameter
is real and lies in Wenzl's interval or is one of his discrete parameters. For `q² ≠ 1` this is
Wenzl's classification. -/
theorem ocneanuTrace_nonneg_iff_of_isSelfAdjoint (z : ℂ) :
    (∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) ↔
      ∃ η ∈ positiveMarkovSet ((q : ℂ) ^ 2).re,
        (z + ((q⁻¹ : ℂˣ) : ℂ)) / ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) = η := by
  refine ⟨exists_mem_positiveMarkovSet_of_ocneanuTrace_nonneg q z, ?_⟩
  rintro ⟨η, hη, hz⟩ x
  set Q := ((q : ℂ) ^ 2).re
  have hQc : (Q : ℂ) = (q : ℂ) ^ 2 :=
    ((Complex.re_eq_ofReal_of_isSelfAdjoint (hq.out.pow 2)).1 rfl).symm
  have hQ : 0 < 1 + Q := by
    have : 0 ≤ Q := (Complex.nonneg_iff.mp hq.out.sq_nonneg).1
    positivity
  have hu : (q : ℂ) * ((q : ℂ) + ↑q⁻¹) = 1 + (Q : ℂ) := by
    rw [hQc, q.val_mul_val_add_val_inv]
  have hd : (q : ℂ) + ↑q⁻¹ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact hQ.ne' (by exact_mod_cast hu.symm)
  have hz' := (div_eq_iff hd).mp hz
  rcases mem_positiveMarkovSet.mp hη with hη | ⟨d, _, hdη⟩
  · -- The affine map `t ↦ (1 + Q) * t - 1` sends Wenzl's interval onto `[0, Q - 1]`.
    have hmono : Monotone fun t : ℝ => (1 + Q) * t - 1 := fun a b hab => by
      simpa using mul_le_mul_of_nonneg_left hab hQ.le
    rw [Set.Icc_min_max] at hη
    have hs := hmono.mapsTo_uIcc hη
    rw [show (1 + Q) * (1 / (1 + Q)) - 1 = 0 by field_simp; ring,
      show (1 + Q) * (Q / (1 + Q)) - 1 = Q - 1 by field_simp] at hs
    refine ocneanuTrace_star_mul_self_nonneg_of_mem_uIcc q hs ?_ x
    push_cast
    rw [← hu]
    linear_combination (q : ℂ) * hz' - q.mul_inv
  · apply ocneanuTrace_star_mul_self_nonneg_of_wenzlParam d ?_ x
    have hηc : wenzlParam d ((q : ℂ) ^ 2) = (η : ℂ) := by
      have hm : ((wenzlParam d Q : ℝ) : ℂ) = wenzlParam d (Q : ℂ) := by
        simpa only [Complex.ofRealHom_eq_coe] using map_wenzlParam Complex.ofRealHom d Q
      rw [hQc, hdη] at hm
      exact hm.symm
    rw [hηc]
    linear_combination hz'

end TauCeti.InfiniteTypeAHeckeAlgebra
