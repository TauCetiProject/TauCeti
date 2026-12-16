/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.GradedSimple
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.Duality
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.GradedTrilinearProduct

/-!
# Degrees of the coinvariant Poincaré pairing

With variables in degree two, integration on the coinvariants of `n` variables is supported
in degree `2 * n.choose 2`. Consequently its perfect Poincaré pairing pairs complementary
degrees. Orthogonality against all other degrees detects homogeneous coinvariant classes,
which allows the grading of maps transposed under this pairing to be computed.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the graded coinvariant representation.
-/

public section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Integration on polynomial coinvariants vanishes outside the top polynomial degree. -/
theorem longestDemazure_eq_zero_of_mem_coinvariantGrading_piece {d : ℤ}
    {q : PolynomialCoinvariant R (Fin n)} (hq : q ∈ (coinvariantGrading R n).piece d)
    (hd : d ≠ 2 * (n.choose 2 : ℤ)) : PolynomialCoinvariant.longestDemazure R n q = 0 := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_coinvariantGrading_piece_iff.mp hq
  rw [PolynomialCoinvariant.longestDemazure_mk]
  have hz : homogeneousComponent (n.choose 2) p = 0 := by
    ext a
    rw [coeff_homogeneousComponent]
    split_ifs with ha
    · apply hp.coeff_eq_zero
      have hw : Finsupp.weight (fun _ : Fin n ↦ (2 : ℤ)) a = 2 * (a.degree : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum, mul_comm]
      rw [hw, ha]
      exact hd.symm
    · rfl
  have h := congrArg constantCoeff (homogeneousComponent_demazurePerm
    (R := R) (Fin.revPerm (n := n)) 0 p)
  simpa [homogeneousComponent_zero, permCoxeterSystem_length_revPerm, hz, constantCoeff_eq] using h

/-- The Poincaré pairing on coinvariants is supported in complementary degrees. -/
theorem longestDemazure_mul_eq_zero_of_mem_coinvariantGrading_piece {d e : ℤ}
    {p q : PolynomialCoinvariant R (Fin n)}
    (hp : p ∈ (coinvariantGrading R n).piece d)
    (hq : q ∈ (coinvariantGrading R n).piece e)
    (hde : d + e ≠ 2 * (n.choose 2 : ℤ)) :
    PolynomialCoinvariant.longestDemazure R n (p * q) = 0 :=
  longestDemazure_eq_zero_of_mem_coinvariantGrading_piece (SetLike.mul_mem_graded hp hq) hde

/-- A coinvariant class has degree `d` exactly when it pairs to zero with every degree
other than the complementary degree. -/
theorem mem_coinvariantGrading_piece_iff_longestDemazure_mul_eq_zero (d : ℤ)
    (p : PolynomialCoinvariant R (Fin n)) :
    p ∈ (coinvariantGrading R n).piece d ↔
      ∀ e, ∀ q ∈ (coinvariantGrading R n).piece e,
        d + e ≠ 2 * (n.choose 2 : ℤ) →
          PolynomialCoinvariant.longestDemazure R n (p * q) = 0 := by
  constructor
  · exact fun hp _ _ hq hde ↦
      longestDemazure_mul_eq_zero_of_mem_coinvariantGrading_piece hp hq hde
  · intro hp
    let B := (LinearMap.mul R (PolynomialCoinvariant R (Fin n))).compr₂
      (PolynomialCoinvariant.longestDemazure R n)
    exact B.mem_of_forall_mem_apply_eq_zero
      (LinearMap.IsPerfPair.separatingLeft inferInstance)
      (fun _ _ _ hx _ hy hde ↦
        longestDemazure_mul_eq_zero_of_mem_coinvariantGrading_piece hx hy hde)
      (fun e hde q hq ↦ hp e q hq hde)

open scoped TensorProduct

/-- The tensor Poincaré pairing is supported in the sum of the two top degrees. -/
theorem outerCoinvariantPairing_eq_zero_of_mem_tensorProduct_piece {m : ℕ} {d e : ℤ}
    {u v : PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)}
    (hu : u ∈ ((coinvariantGrading R n).tensorProduct (coinvariantGrading R m)).piece d)
    (hv : v ∈ ((coinvariantGrading R n).tensorProduct (coinvariantGrading R m)).piece e)
    (hde : d + e ≠ 2 * (n.choose 2 : ℤ) + 2 * (m.choose 2 : ℤ)) :
    outerCoinvariantPairing R n m u v = 0 := by
  apply ((coinvariantGrading R n).tensorProduct_piece_le_of_add_eq (coinvariantGrading R m)
    (C := (outerCoinvariantPairing R n m).flip v |>.ker) ?_) hu
  intro a b hab p hp q hq
  apply ((coinvariantGrading R n).tensorProduct_piece_le_of_add_eq (coinvariantGrading R m)
    (C := (outerCoinvariantPairing R n m (p ⊗ₜ q)).ker) ?_) hv
  intro c f hcf p' hp' q' hq'
  rw [LinearMap.mem_ker, outerCoinvariantPairing_tmul]
  by_cases hac : a + c = 2 * (n.choose 2 : ℤ)
  · rw [longestDemazure_mul_eq_zero_of_mem_coinvariantGrading_piece hq hq' (by omega), zero_mul]
  · rw [longestDemazure_mul_eq_zero_of_mem_coinvariantGrading_piece hp hp' hac, mul_zero]

end TauCeti.NilHeckeAlgebra
