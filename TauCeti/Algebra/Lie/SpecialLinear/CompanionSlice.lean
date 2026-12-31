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
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.RingTheory.MvPolynomial.Triangular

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

## Main results

* `TauCeti.bijective_slCompanionSlice_comp_aeval_charpoly_coeff`: the coefficients of the
  characteristic polynomial parametrize the slice.
* `TauCeti.bijective_slCompanionSlice_comp_aeval_trace_pow`: if `(m + 1)!` is invertible, then so do
  the traces of the powers with exponents `2, …, m + 1`.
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
  rw [slCompanionSlice, map_genericSlMatrix_lift_tracePairing (trace_slCompanion R m)]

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

/-- The slice is parametrized by the coefficients of the characteristic polynomial. The coefficient
for `i = m`, which is the negative of the trace, is zero and omitted. -/
theorem bijective_slCompanionSlice_comp_aeval_charpoly_coeff :
    Function.Bijective ((slCompanionSlice R m).comp
      (MvPolynomial.aeval fun i : Fin m ↦ (genericSlMatrix R (Fin (m + 1))).charpoly.coeff i)) := by
  -- The composite is the involution `Xᵢ ↦ -Xᵢ`.
  set f := (slCompanionSlice R m).comp
    (MvPolynomial.aeval fun i : Fin m ↦ (genericSlMatrix R (Fin (m + 1))).charpoly.coeff i) with hf
  have h : f.comp f = AlgHom.id R _ := by
    ext i : 1
    simp [hf]
  exact Function.Involutive.bijective (DFunLike.congr_fun h)

omit [Invertible (Fintype.card (Fin (m + 1)) : R)] in
/-- The coefficients of `det (1 - X C)` for the general trace-zero companion matrix `C`. -/
private theorem coeff_charpolyRev_slCompanion (i : Fin m) :
    (slCompanion R m).charpolyRev.coeff (m + 1 - i) = -.X i := by
  have h := (slCompanion R m).coeff_charpolyRev_card_sub (k := i) (by simp; omega)
  rw [Fintype.card_fin] at h
  rw [h, charpoly_slCompanion]
  simp [Polynomial.coeff_X_pow, (i.isLt.trans (Nat.lt_succ_self m)).ne, Fin.val_inj]

omit [Invertible (Fintype.card (Fin (m + 1)) : R)] in
/-- By Newton's identities, `tr (C ^ (m + 1 - i))` is `(m + 1 - i) Xᵢ` plus a polynomial in the
variables `Xⱼ` with `j > i`, for the general trace-zero companion matrix `C`. -/
private theorem isTriangular_trace_pow_slCompanion (hR : IsUnit ((m + 1).factorial : R)) :
    MvPolynomial.IsTriangular (· > ·) fun i : Fin m ↦
      (slCompanion R m ^ (m + 1 - i : ℕ)).trace := by
  refine MvPolynomial.isTriangular_iff_supported.2 fun i ↦ ?_
  have hu : IsUnit ((m + 1 - i : ℕ) : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (Nat.sub_le _ _))) hR
  refine ⟨hu.unit, _, (slCompanion R m).trace_pow_add_mul_coeff_charpolyRev_mem
    (MvPolynomial.supported R {j | j > i}) (r := m + 1 - i) fun j hj hji ↦ ?_, ?_⟩
  · obtain rfl | hj1 := eq_or_ne j 1
    · simp [coeff_charpolyRev_eq_neg_trace]
    · have h := coeff_charpolyRev_slCompanion R m ⟨m + 1 - j, by omega⟩
      rw [show m + 1 - (m + 1 - j) = j by omega] at h
      rw [h]
      refine neg_mem (Algebra.subset_adjoin ⟨_, ?_, rfl⟩)
      simp only [Set.mem_ofPred_eq, gt_iff_lt, Fin.lt_def]
      omega
  · simp [coeff_charpolyRev_slCompanion]

/-- **The slice is parametrized by the traces of the powers.** If `(m + 1)!` is invertible in `R`,
then the traces of the powers with exponents `2, …, m + 1` of the generic trace-zero matrix restrict
to polynomial coordinates on the slice. -/
theorem bijective_slCompanionSlice_comp_aeval_trace_pow (hR : IsUnit ((m + 1).factorial : R)) :
    Function.Bijective ((slCompanionSlice R m).comp (MvPolynomial.aeval fun i : Fin m ↦
      (genericSlMatrix R (Fin (m + 1)) ^ (i + 2 : ℕ)).trace)) := by
  have h (k : ℕ) : slCompanionSlice R m (genericSlMatrix R (Fin (m + 1)) ^ k).trace =
      (slCompanion R m ^ k).trace := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_trace_pow, AlgHom.coe_toRingHom,
      map_genericSlMatrix_slCompanionSlice]
  -- The exponent `i + 2` belongs to the variable with index `m - 1 - i`.
  have hcomp : (slCompanionSlice R m).comp (MvPolynomial.aeval fun i : Fin m ↦
      (genericSlMatrix R (Fin (m + 1)) ^ (i + 2 : ℕ)).trace) =
        (MvPolynomial.aeval fun i : Fin m ↦ (slCompanion R m ^ (m + 1 - i : ℕ)).trace).comp
          (MvPolynomial.renameEquiv R Fin.revPerm).toAlgHom := by
    ext i : 1
    simp [h, show m + 1 - (m - (i + 1 : ℕ)) = i + 2 by omega]
  rw [hcomp, AlgHom.coe_comp]
  exact ((isTriangular_trace_pow_slCompanion R m hR).aeval_bijective wellFounded_gt).comp
    (MvPolynomial.renameEquiv R Fin.revPerm).bijective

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
