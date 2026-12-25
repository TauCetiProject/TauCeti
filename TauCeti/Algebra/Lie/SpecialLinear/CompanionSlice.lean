/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.GenericMatrix
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Slice
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# The slice of companion matrices for the adjoint action of `sl_n`

Let `n = m + 1` be invertible in the commutative ring `R`, and identify `sl_n` with its dual by the
trace form. The symmetric algebra `S(sl_n)` is then the algebra of polynomial functions on `sl_n`,
and the coefficients of the characteristic polynomial of the generic trace-zero matrix
`TauCeti.genericSlMatrix` are invariant under the adjoint action.

The companion matrices with trace zero form a slice for this action, on which the coefficients
`P₀, …, P_(m-1)` of the characteristic polynomial restrict to coordinates up to sign. We show that
the slice is transversal to the adjoint orbits: the span `TauCeti.SymmetricAlgebra.sliceTangentSpan`
of the directions tangent to the slice and to the orbits consists of all vector fields along the
slice.

## Main definitions

* `TauCeti.slCompanion`: the general companion matrix with trace zero.
* `TauCeti.slCompanionSlice`: restriction of functions to the companion matrices of trace zero.
* `TauCeti.slCharpolyCoeffHom`: the map from a polynomial ring to `S(sl_n)` with values the
  coefficients of the characteristic polynomial.

## Main results

* `TauCeti.bijective_slCompanionSlice_comp_slCharpolyCoeffHom`: the coefficients of the
  characteristic polynomial parametrize the slice.
* `TauCeti.sliceTangentSpan_slCompanionSlice_eq_top`: the companion matrices with trace
  zero are transversal to the adjoint orbits.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963), 327–404,
  for transversal slices to the regular orbits.
-/

public section

noncomputable section

open Finset LieAlgebra.SpecialLinear Matrix
open scoped Polynomial

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The companion matrix with last column `(X₀, …, X_(m-1), 0)`, the general companion matrix with
trace zero. -/
def slCompanion (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin m) R) :=
  companion (Fin.snoc MvPolynomial.X 0)

variable (R : Type*) [CommRing R] (m : ℕ)

/-- `TauCeti.slCompanion R m` as a companion matrix `Matrix.companion`. -/
theorem slCompanion_eq_companion : slCompanion R m = companion (Fin.snoc MvPolynomial.X 0) :=
  (rfl)

/-- The companion matrix with last column `(X₀, …, X_(m-1), 0)` has trace zero. -/
@[simp]
theorem trace_slCompanion : (slCompanion R m).trace = 0 := by
  simp [slCompanion_eq_companion, trace, Fin.sum_univ_castSucc, Fin.ext_iff]

/-- The characteristic polynomial of the general trace-zero companion matrix. -/
theorem charpoly_slCompanion : (slCompanion R m).charpoly =
    Polynomial.X ^ (m + 1) - ∑ i : Fin m, .C (.X i) * Polynomial.X ^ (i : ℕ) := by
  simp [slCompanion_eq_companion, Matrix.charpoly_companion_eq_sub_sum, Fin.sum_univ_castSucc]

/-- **The slice of companion matrices**: the restriction of the functions on the dual of `sl_(m+1)`,
identified with `sl_(m+1)` by the trace form, to the companion matrices with trace zero. It sends a
generator `z` to `tr (C z)`, for `C` the matrix `TauCeti.slCompanion R m`. -/
def slCompanionSlice :
    SymmetricAlgebra R (sl (Fin (m + 1)) R) →ₐ[R] MvPolynomial (Fin m) R :=
  SymmetricAlgebra.lift (tracePairing R (slCompanion R m))

/-- The value of the slice at a generator `z` is `tr (C z)`. -/
@[simp]
theorem slCompanionSlice_ι (z : sl (Fin (m + 1)) R) :
    slCompanionSlice R m (SymmetricAlgebra.ι R _ z) =
      (slCompanion R m * (z : Matrix _ _ R).map (algebraMap R _)).trace := by
  simp [slCompanionSlice, tracePairing_apply]

variable [Invertible (Fintype.card (Fin (m + 1)) : R)]

/-- On the slice, the generic trace-zero matrix restricts to the companion matrix. -/
@[simp]
theorem map_genericSlMatrix_slCompanionSlice :
    (genericSlMatrix R (Fin (m + 1))).map (slCompanionSlice R m) = slCompanion R m := by
  ext i j : 1
  rw [map_apply, genericSlMatrix_apply, slCompanionSlice, SymmetricAlgebra.lift_ι_apply,
    tracePairing_slProjection (trace_slCompanion R m)]
  simp [trace_mul_single]

/-- The algebra map from the polynomial ring in `m` variables to `S(sl_(m+1))` sending `Xᵢ` to the
`i`-th coefficient of the characteristic polynomial of the generic trace-zero matrix. The
coefficient for `i = m`, which is the negative of the trace, is zero and omitted. -/
def slCharpolyCoeffHom :
    MvPolynomial (Fin m) R →ₐ[R] SymmetricAlgebra R (sl (Fin (m + 1)) R) :=
  MvPolynomial.aeval fun i ↦ (genericSlMatrix R (Fin (m + 1))).charpoly.coeff i

@[simp]
theorem slCharpolyCoeffHom_X (i : Fin m) :
    slCharpolyCoeffHom R m (.X i) = (genericSlMatrix R (Fin (m + 1))).charpoly.coeff i := by
  simp [slCharpolyCoeffHom]

/-- Polynomials in the coefficients of the characteristic polynomial are invariant. -/
theorem slCharpolyCoeffHom_mem_lieInvariants (P : MvPolynomial (Fin m) R) :
    slCharpolyCoeffHom R m P ∈
      SymmetricAlgebra.lieInvariants R (sl (Fin (m + 1)) R) (sl (Fin (m + 1)) R) := by
  have h : (slCharpolyCoeffHom R m).range ≤
      SymmetricAlgebra.lieInvariants R (sl (Fin (m + 1)) R) (sl (Fin (m + 1)) R) := by
    rw [slCharpolyCoeffHom, ← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact SymmetricAlgebra.mem_lieInvariants.2
      (lieModuleDerivation_charpoly_coeff_genericSlMatrix · i)
  exact h (AlgHom.mem_range_self _ P)

/-- On the slice, the `i`-th coefficient of the characteristic polynomial restricts to `-Xᵢ`. -/
@[simp]
theorem slCompanionSlice_charpoly_coeff_genericSlMatrix (i : Fin m) :
    slCompanionSlice R m ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff i) = -.X i := by
  have h := congrArg (·.coeff (i : ℕ))
    (Matrix.charpoly_map (genericSlMatrix R (Fin (m + 1))) (slCompanionSlice R m).toRingHom)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_genericSlMatrix_slCompanionSlice,
    charpoly_slCompanion, Polynomial.coeff_map] at h
  rw [← h]
  simp [Polynomial.coeff_X_pow, (i.isLt.trans (Nat.lt_succ_self m)).ne, Fin.val_inj]

/-- The slice is parametrized by the coefficients of the characteristic polynomial. -/
theorem bijective_slCompanionSlice_comp_slCharpolyCoeffHom :
    Function.Bijective ((slCompanionSlice R m).comp (slCharpolyCoeffHom R m)) := by
  -- The composite is the involution `Xᵢ ↦ -Xᵢ`.
  refine Function.Involutive.bijective fun P ↦ ?_
  have h : ((slCompanionSlice R m).comp (slCharpolyCoeffHom R m)).comp
      ((slCompanionSlice R m).comp (slCharpolyCoeffHom R m)) = AlgHom.id R _ := by
    ext i : 1
    simp
  exact DFunLike.congr_fun h P

local notation "adDer" =>
  SymmetricAlgebra.lieModuleDerivation R (sl (Fin (m + 1)) R) (sl (Fin (m + 1)) R)

omit [Invertible (Fintype.card (Fin (m + 1)) : R)] in
/-- The pairings with the matrices supported in the last column, above its last entry, are tangent
to the slice: they are the partial derivatives of the companion matrix. -/
private theorem tracePairing_single_last_mem_tangentSpan (i : Fin m) :
    tracePairing R (single i.castSucc (Fin.last m) (1 : MvPolynomial (Fin m) R)) ∈
      SymmetricAlgebra.sliceTangentSpan adDer (slCompanionSlice R m) := by
  convert SymmetricAlgebra.derivation_comp_mem_sliceTangentSpan adDer (slCompanionSlice R m)
    (MvPolynomial.pderiv i)
  ext z : 1
  have h : (slCompanion R m).map (MvPolynomial.pderiv i) = single i.castSucc (Fin.last m) 1 := by
    ext p q : 1
    induction q using Fin.lastCases with
    | last =>
      induction p using Fin.lastCases <;>
        simp [slCompanion_eq_companion, single_apply, Pi.single_apply, eq_comm (a := i)]
    | cast q => simp [slCompanion_eq_companion, apply_ite, (Fin.castSucc_lt_last q).ne']
  rw [tracePairing_apply, ← h]
  simp [slCompanionSlice_ι, trace, Matrix.mul_apply, Derivation.leibniz, mul_comm]

/-- The pairings with the commutators with the companion matrix are tangent to the orbits. -/
private theorem tracePairing_commutator_mem_tangentSpan
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin m) R)) :
    tracePairing R (slCompanion R m * x - x * slCompanion R m) ∈
      SymmetricAlgebra.sliceTangentSpan adDer (slCompanionSlice R m) := by
  induction x using Matrix.induction_on with
  | h_add p q hp hq =>
    rw [mul_add, add_mul, add_sub_add_comm, map_add]
    exact add_mem hp hq
  | h_std_basis i j c =>
    have h : single i j c = c • single i j 1 := by simp
    rw [h, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, map_smul]
    refine Submodule.smul_mem _ _ ?_
    convert SymmetricAlgebra.comp_action_mem_sliceTangentSpan adDer (slCompanionSlice R m)
      (slProjection R _ (single i j 1))
    ext z : 1
    have h1 : single i j (1 : MvPolynomial (Fin m) R) =
        (single i j (1 : R)).map (algebraMap R _) := by simp
    rw [h1, tracePairing_commutator, ← tracePairing_slProjection (trace_slCompanion R m),
      LieHom.map_lie, slProjection_coe]
    simp [slCompanionSlice]

/-- **The companion matrices with trace zero are transversal to the adjoint orbits**: every
vector field along the slice is a combination, with coefficients in the functions on the slice, of
vector fields tangent to the slice and to the orbits. -/
theorem sliceTangentSpan_slCompanionSlice_eq_top :
    SymmetricAlgebra.sliceTangentSpan adDer (slCompanionSlice R m) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun ψ ↦ ?_
  obtain ⟨Y, hYtr, hY⟩ := exists_trace_eq_zero_and_tracePairing_eq ψ
  obtain ⟨x, hx⟩ := exists_forall_castSucc_eq_commutator_companion (Fin.snoc MvPolynomial.X 0) Y
  -- The difference `N` of `Y` and a commutator with the companion matrix lives in the last column.
  set N := Y - (slCompanion R m * x - x * slCompanion R m) with hN
  have hN₀ (i : Fin (m + 1)) (j : Fin m) : N i j.castSucc = 0 := by
    rw [hN, Matrix.sub_apply, hx i j, slCompanion_eq_companion, sub_self]
  have hNtr : N (Fin.last m) (Fin.last m) = 0 := by
    have : N.trace = 0 := by rw [hN, trace_sub, hYtr, trace_sub, trace_mul_comm, sub_self, sub_zero]
    simpa [trace, Fin.sum_univ_castSucc, hN₀] using this
  have hNsum : N = ∑ i : Fin m, N i.castSucc (Fin.last m) • single i.castSucc (Fin.last m) 1 := by
    ext p q : 1
    induction q using Fin.lastCases <;> induction p using Fin.lastCases <;>
      simp [hN₀, hNtr, Matrix.sum_apply, single_apply,
        fun i : Fin m ↦ (Fin.castSucc_lt_last i).ne']
  rw [← hY, ← sub_add_cancel Y (slCompanion R m * x - x * slCompanion R m), map_add, ← hN,
    hNsum, map_sum]
  refine add_mem (sum_mem fun i _ ↦ ?_) (tracePairing_commutator_mem_tangentSpan R m x)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (tracePairing_single_last_mem_tangentSpan R m i)

end TauCeti
