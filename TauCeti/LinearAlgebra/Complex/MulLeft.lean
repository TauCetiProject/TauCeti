/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Complex
import Mathlib.Tactic.Ring
-- Non-public: a `2 × 2` matrix is scalar when its off-diagonal entries vanish, in the proofs only.
import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# The real matrix of multiplication by a complex number

Multiplication by a complex number `α` is a real-linear endomorphism of `ℂ`. If `α` is not real,
it acts on no nonzero vector by a real scalar, so its matrix in any `ℝ`-basis of `ℂ` has nonzero
off-diagonal entries (`Complex.toMatrix_mulLeft_apply_ne_zero`). Multiplication by a nonzero
complex number has positive real determinant (`LinearMap.det_mul_complex_pos`).

In any `ℝ`-basis of `ℂ`, the matrix `J` of multiplication by `I` squares to `-1`
(`Complex.toMatrix_mulLeft_I_mul_self`), and the real matrices commuting with `J` are exactly the
matrices of the `ℂ`-linear endomorphisms of `ℂ`, the multiplications by complex numbers
(`Complex.eq_toMatrix_mulLeft_of_commute`). So if multiplication by a non-real complex number never
has a rational matrix in the basis, every rational matrix commuting with `J` is scalar
(`Complex.mem_range_scalar_of_commute`).
-/

public section

namespace LinearMap

/-- Multiplication by a nonzero complex number has positive real determinant. -/
theorem det_mul_complex_pos {c : ℂ} (hc : c ≠ 0) : 0 < (mul ℝ ℂ c).det := by
  rw [← Algebra.coe_lmul_eq_mul, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 hc

end LinearMap

namespace Complex

/-- If `α` is not real, the off-diagonal entries of the matrix of multiplication by `α` in an
`ℝ`-basis `b` of `ℂ` are nonzero: otherwise `α` would act on a basis vector by a real scalar. -/
theorem toMatrix_mulLeft_apply_ne_zero (b : Module.Basis (Fin 2) ℝ ℂ) {α : ℂ} (hα : α.im ≠ 0)
    {i j : Fin 2} (hij : i ≠ j) : LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α) i j ≠ 0 := by
  intro h0
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply] at h0
  have hsum := b.sum_repr (α * b j)
  rw [Finset.sum_eq_single j (fun l _ hl ↦ ?_) (by simp), Complex.real_smul] at hsum
  · have hα' : α = (b.repr (α * b j) j : ℂ) := mul_right_cancel₀ (b.ne_zero j) hsum.symm
    exact hα (by rw [hα', Complex.ofReal_im])
  · obtain rfl : l = i := by
      revert hij hl
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp
    rw [h0, zero_smul]

/-- In any `ℝ`-basis of `ℂ`, the matrix of multiplication by `I` squares to `-1`. -/
theorem toMatrix_mulLeft_I_mul_self (b : Module.Basis (Fin 2) ℝ ℂ) :
    LinearMap.toMatrix b b (LinearMap.mulLeft ℝ I) *
        LinearMap.toMatrix b b (LinearMap.mulLeft ℝ I) = -1 := by
  rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, I_mul_I]
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply]

/-- A real matrix commuting with the matrix of multiplication by `I` in an `ℝ`-basis `b` of `ℂ` is
the matrix of multiplication by a complex number: the matrix of a `ℂ`-linear endomorphism of
`ℂ`. -/
theorem eq_toMatrix_mulLeft_of_commute (b : Module.Basis (Fin 2) ℝ ℂ)
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Commute A (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ I))) :
    A = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (Matrix.toLin b b A 1)) := by
  set T := Matrix.toLin b b A
  have hT : T ∘ₗ LinearMap.mulLeft ℝ I = LinearMap.mulLeft ℝ I ∘ₗ T := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin]
    exact hA.eq
  have hTI : T I = I * T 1 := by
    simpa using LinearMap.congr_fun hT 1
  -- `T` is determined by `T 1` and `T I`, so it is multiplication by `T 1`
  have hTz : T = LinearMap.mulLeft ℝ (T 1) := by
    refine LinearMap.ext fun z ↦ ?_
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      simp [real_smul, re_add_im]
    rw [hz]
    simp only [map_add, map_smul, hTI]
    simp only [LinearMap.mulLeft_apply, real_smul]
    ring
  rw [← hTz, LinearMap.toMatrix_toLin]

/-- **The rational commutant of `i` without complex multiplication.** Let `b` be an `ℝ`-basis of
`ℂ` in which multiplication by a non-real complex number never has a rational matrix. Then a
rational matrix commuting with the matrix of multiplication by `I` is scalar: it is the matrix of
multiplication by a complex number, which is real by hypothesis. -/
theorem mem_range_scalar_of_commute (b : Module.Basis (Fin 2) ℝ ℂ)
    (h : ∀ (α : ℂ) (A : Matrix (Fin 2) (Fin 2) ℚ),
      A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α) → α.im = 0)
    {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : Commute (A.map (algebraMap ℚ ℝ)) (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ I))) :
    A ∈ Set.range (Matrix.scalar (Fin 2)) := by
  have hα := eq_toMatrix_mulLeft_of_commute b hA
  set α := Matrix.toLin b b (A.map (algebraMap ℚ ℝ)) 1
  have hαim := h α A hα
  have hre : LinearMap.mulLeft ℝ α = α.re • LinearMap.id := by
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.id_apply, real_smul]
    congr 1
    exact Complex.ext (by simp) (by simp [hαim])
  rw [hre, map_smul, LinearMap.toMatrix_id] at hα
  have hent (i j : Fin 2) : (A i j : ℝ) = α.re * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    simpa using congrFun (congrFun hα i) j
  have h01 := hent 0 1
  have h10 := hent 1 0
  have h00 := hent 0 0
  have h11 := hent 1 1
  simp only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.one_apply_eq, mul_zero, mul_one,
    Rat.cast_eq_zero] at h01 h10 h00 h11
  exact TauCeti.mem_range_scalar_fin_two_iff.mpr ⟨h01, h10, by exact_mod_cast h00.trans h11.symm⟩

end Complex
