/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Data.Matrix.Basis

/-!
# Trace duality for square matrices

Over a commutative semiring `R`, every linear functional `f` on `n × n` matrices is of the form
`x ↦ Tr (ρ x)` for a unique matrix `ρ`, `LinearMap.existsUnique_trace_mul_eq`: the entries of `ρ`
are the values of `f` on the matrix units. More generally, a matrix `ρ` with entries in an
`R`-algebra `B` defines the linear map `x ↦ Tr (ρ x)` with values in `B`, `Matrix.tracePairing`, and
every linear map from `n × n` matrices over `R` to `B` is of this form for a unique `ρ`,
`LinearMap.existsUnique_tracePairing_eq`.

A square matrix `M` is scalar exactly when the functional `x ↦ Tr (M x)` is tracial, that is
`Tr (M a b) = Tr (M b a)` for all `a, b`, `Matrix.mem_range_scalar_iff_trace_mul_mul_comm`:
by nondegeneracy of the trace form such an `M` commutes with every matrix.
-/

public section

namespace Matrix

variable (R : Type*) {n B : Type*} [Fintype n] [CommSemiring R] [Semiring B] [Algebra R B]

/-- The **trace pairing** `(Y, x) ↦ Tr (Y x)` of matrices `Y` over an `R`-algebra `B` with matrices
`x` over `R`. -/
protected def tracePairing : Matrix n n B →ₗ[B] Matrix n n R →ₗ[R] B where
  toFun Y :=
    { toFun x := (Y * x.map (algebraMap R B)).trace
      map_add' x y := by simp [Matrix.map_add, mul_add]
      map_smul' r x := by
        have h : (r • x).map (algebraMap R B) = r • x.map (algebraMap R B) := by
          ext i j
          simp [Algebra.smul_def]
        rw [h, Matrix.mul_smul, trace_smul, RingHom.id_apply] }
  map_add' Y Z := by ext x; simp [add_mul]
  map_smul' b Y := by ext x; simp

@[simp]
protected theorem tracePairing_apply (Y : Matrix n n B) (x : Matrix n n R) :
    Matrix.tracePairing R Y x = (Y * x.map (algebraMap R B)).trace := (rfl)

/-- The pairing with a commutator `C * A - A * C` is the pairing with `C` precomposed with the
commutator with `A`: `Tr ((C * A - A * C) * x) = Tr (C * (A * x - x * A))`. -/
protected theorem tracePairing_commutator {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (C : Matrix n n B) (A x : Matrix n n R) :
    Matrix.tracePairing R (C * A.map (algebraMap R B) - A.map (algebraMap R B) * C) x =
      Matrix.tracePairing R C (A * x - x * A) := by
  simp [Matrix.map_sub, Matrix.map_mul, mul_sub, Matrix.mul_assoc,
    trace_mul_comm (A.map (algebraMap R B))]

end Matrix

namespace LinearMap

variable {n R : Type*} [Fintype n] [CommSemiring R]

/-- **Trace duality with values in an algebra.** Every linear map from square matrices over `R` to
an `R`-algebra `B` is the trace pairing with a unique matrix over `B`. -/
theorem existsUnique_tracePairing_eq {B : Type*} [Semiring B] [Algebra R B]
    (f : Matrix n n R →ₗ[R] B) : ∃! ρ : Matrix n n B, Matrix.tracePairing R ρ = f := by
  classical
  refine ⟨Matrix.of fun i j ↦ f (Matrix.single j i 1), LinearMap.ext fun x ↦ ?_, fun ρ hρ ↦ ?_⟩
  · rw [LinearMap.apply_eq_sum_sum_smul_single f x]
    simp only [Matrix.tracePairing_apply, Algebra.smul_def, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
    rw [Finset.sum_comm]
    simp only [Algebra.commutes]
  · ext i j
    simp [← hρ, Matrix.trace_mul_single]

/-- **Trace duality.** Every linear functional on square matrices is `x ↦ Tr (ρ x)` for a unique
matrix `ρ`. -/
theorem existsUnique_trace_mul_eq (f : Matrix n n R →ₗ[R] R) :
    ∃! ρ : Matrix n n R, ∀ x, f x = (ρ * x).trace := by
  simpa [LinearMap.ext_iff, eq_comm] using f.existsUnique_tracePairing_eq

end LinearMap

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

/-- A square matrix `M` is scalar exactly when `Tr (M a b) = Tr (M b a)` for all `a, b`. -/
theorem mem_range_scalar_iff_trace_mul_mul_comm {M : Matrix n n R} :
    M ∈ Set.range (scalar n) ↔ ∀ a b : Matrix n n R, (M * a * b).trace = (M * b * a).trace := by
  refine ⟨?_, fun h => mem_range_scalar_of_commute_single fun i j _ => ?_⟩
  · rintro ⟨c, rfl⟩ a b
    simp only [scalar_apply, ← smul_one_eq_diagonal, smul_mul, Matrix.one_mul, trace_smul,
      trace_mul_comm a b]
  refine ext_iff_trace_mul_right.mpr fun b => ?_
  rw [h, Matrix.mul_assoc, trace_mul_comm]

end Matrix
