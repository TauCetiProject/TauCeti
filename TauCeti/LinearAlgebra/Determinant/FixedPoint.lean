/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.FiniteOrder
public import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign

/-!
# The fixed-point determinant of a finite-order real action

For a finite-order endomorphism `f` of a finite-dimensional real vector space, the
determinant of `1 - f` is nonnegative. It is positive exactly when `f` has no nonzero
fixed vector, including on the zero-dimensional space.

This gives the positive normal sign in the local fixed-point index of a finite-order
diffeomorphism along a fixed submanifold. No orientation or invariant inner product is needed.
The tangent action itself can have fixed vectors and hence determinant zero.

The proof uses the existing determinant sign criterion from the location of real eigenvalues:
finite order forces every real eigenvalue at least one to equal one.

## References

* S. Shen, *Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*,
  Progress in Mathematics 338 (2021), §2.1, pp.256–257, for the fixed-point index
  and its normal determinant sign.
-/

public section

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A finite-order real endomorphism has positive fixed-point determinant exactly when
it has no nonzero fixed vector. -/
theorem det_one_sub_pos_iff_of_pow_eq_one (f : V →ₗ[ℝ] V) {n : ℕ}
    (hn : 0 < n) (hf : f ^ n = 1) :
    0 < LinearMap.det (1 - f) ↔ ∀ v, f v = v → v = 0 := by
  constructor
  · intro hpos
    have hk : ker (1 - f) = ⊥ := by
      simpa only [ne_eq, det_eq_zero_iff_ker_ne_bot, not_not] using hpos.ne'
    intro v hv
    exact (ker_eq_bot'.mp hk) v (by simp [hv])
  · intro hfix
    apply det_one_sub_pos_of_not_hasEigenvalue
    intro μ hμ he
    have hμ1 : μ = 1 := (pow_eq_one_iff_of_nonneg (zero_le_one.trans hμ) hn.ne').mp
      (Module.End.pow_eq_one_of_hasEigenvalue hf he)
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    exact hv.2 (hfix v (by simpa [hμ1] using hv.apply_eq_smul))

/-- The fixed-point determinant of a finite-order real endomorphism is nonnegative.
It can vanish when the endomorphism has a nonzero fixed vector. -/
theorem det_one_sub_nonneg_of_pow_eq_one (f : V →ₗ[ℝ] V) {n : ℕ}
    (hn : 0 < n) (hf : f ^ n = 1) : 0 ≤ LinearMap.det (1 - f) := by
  by_cases h : LinearMap.det (1 - f) = 0
  · exact h ▸ le_rfl
  · have hk : ker (1 - f) = ⊥ := by
      simpa only [ne_eq, det_eq_zero_iff_ker_ne_bot, not_not] using h
    exact ((det_one_sub_pos_iff_of_pow_eq_one f hn hf).mpr fun v hv ↦
      (ker_eq_bot'.mp hk) v (by simp [hv])).le

end LinearMap
