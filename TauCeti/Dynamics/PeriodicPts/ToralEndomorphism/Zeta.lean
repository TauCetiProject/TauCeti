/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.Dynamics.PeriodicPts.ArtinMazurZeta
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Hyperbolic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo.UnitCircle
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo.DetOneSubPow

/-!
# The zeta function of a hyperbolic automorphism of the two-torus

Let `A` be a `2 × 2` integer matrix with determinant `δ = ± 1` and trace `τ`, and let `σ` be the
sign of `τ`. The `n`-th iterate of the toral endomorphism `f_A` of `𝕋² = ℝ² / ℤ²` has
`|det (1 - A ^ n)|` fixed points (`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism`). When
`τ ≠ 0` and `1 + δ ≤ |τ|`, in particular when `A` is hyperbolic, the sign of `det (1 - A ^ n)` is
`-σⁿ` (or it vanishes), so the counts are

`Nₙ = #Fix(f_Aⁿ) = σⁿ (tr (A ^ n) - 1 - δⁿ)`

(`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism_fin_two`). The numbers `σⁿ tr (A ^ n)`
are the traces of the powers of `σ A`, a matrix of trace `|τ|` and determinant `δ`, so
`∑ₙ σⁿ tr (A ^ n) tⁿ / n = -log (1 - |τ| t + δ t²)`, while `∑ₙ (σⁿ + (σ δ)ⁿ) tⁿ / n` is
`-log ((1 - σ t) (1 - σ δ t))`. Exponentiating, the Artin–Mazur zeta function of `f_A` is the
rational function

`ζ_{f_A}(t) = (1 - σ t) (1 - σ δ t) / (1 - |τ| t + δ t²)`

(`TauCeti.artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace`, stated without inverses). A
`2 × 2` matrix of determinant `± 1` is hyperbolic, that is, none of its complex eigenvalues has
modulus one, exactly when `1 + δ < |τ|` (`Matrix.isSpectrallyHyperbolic_iff_fin_two`), which
gives the formula for every hyperbolic automorphism of the two-torus
(`TauCeti.artinMazurZeta_toralEndomorphism_mul`). For Arnold's cat map `!![2, 1; 1, 1]` it reads
`ζ(t) = (1 - t)² / (1 - 3 t + t²)`; for the golden map `!![0, 1; 1, 1]` it reads
`ζ(t) = (1 - t²) / (1 - t - t²)`.

The formula also covers the non-hyperbolic case `δ = 1`, `|τ| = 2`, where `±1` is a double
eigenvalue: for the identity every `Nₙ` is `0` (the fixed points are infinite) and `ζ = 1`. It
needs `δ = ± 1`: for `A = !![2, 0; 0, 3]` the zeta function is
`(1 - 2 t) (1 - 3 t) / ((1 - t) (1 - 6 t))`.

## Main results

* `TauCeti.natCard_fixedPoints_iterate_toralEndomorphism_fin_two`:
  `#Fix(f_Aⁿ) = σⁿ (tr (A ^ n) - 1 - δⁿ)`.
* `TauCeti.artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace`: for `δ = ± 1`, `τ ≠ 0` and
  `1 + δ ≤ |τ|`, `ζ_{f_A}(t) (1 - |τ| t + δ t²) = (1 - σ t) (1 - σ δ t)`.
* `TauCeti.artinMazurZeta_toralEndomorphism_mul`: the same identity for every hyperbolic
  `A ∈ GL(2, ℤ)`.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446, arXiv:0808.3489, Proposition 1.
-/

public section

open Function PowerSeries

namespace TauCeti

/-- **The fixed-point counts of an automorphism of the two-torus.** Let `A` be a `2 × 2` integer
matrix with `det A = ± 1`, `trace A ≠ 0` and `1 + det A ≤ |trace A|`, and let `σ` be the sign of
`trace A`. The `n`-th iterate of the toral endomorphism of `A` has
`σⁿ (tr (A ^ n) - 1 - (det A)ⁿ)` fixed points, in the `Nat.card` sense. -/
theorem natCard_fixedPoints_iterate_toralEndomorphism_fin_two {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : IsUnit A.det) (htr : A.trace ≠ 0) (h : 1 + A.det ≤ |A.trace|) (n : ℕ) :
    (Nat.card (fixedPoints (⇑(toralEndomorphism A))^[n]) : ℤ) =
      A.trace.sign ^ n * ((A ^ n).trace - 1 - A.det ^ n) := by
  rw [natCard_fixedPoints_iterate_toralEndomorphism, Int.natCast_natAbs,
    Matrix.abs_det_one_sub_pow_fin_two (Int.isUnit_iff_abs_eq.1 hdet) htr h, Int.sign_eq_sign]

/-- **The zeta function of an automorphism of the two-torus.** Let `A` be a `2 × 2` integer matrix
with determinant `δ = ± 1` and trace `τ ≠ 0` such that `1 + δ ≤ |τ|`, and let `σ` be the sign of
`τ`. The Artin–Mazur zeta function of the toral endomorphism of `A` is
`(1 - σ t) (1 - σ δ t) / (1 - |τ| t + δ t²)`, stated without inverses. The condition on `τ` holds
for every hyperbolic `A` (`TauCeti.artinMazurZeta_toralEndomorphism_mul`), and also for
`|τ| = 2` when `δ = 1`. -/
theorem artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : IsUnit A.det) (htr : A.trace ≠ 0) (h : 1 + A.det ≤ |A.trace|) :
    artinMazurZeta (toralEndomorphism A) *
        (1 - C ((|A.trace| : ℤ) : ℚ) * X + C ((A.det : ℤ) : ℚ) * X ^ 2) =
      (1 - C ((A.trace.sign : ℤ) : ℚ) * X) * (1 - C ((A.trace.sign * A.det : ℤ) : ℚ) * X) := by
  -- The traces `σⁿ tr (A ^ n)` of the powers of `σ A`, a matrix of trace `|τ|` and determinant
  -- `δ`, give the logarithm of `1 - |τ| t + δ t² = det (1 - t σ A)`.
  have hB (n : ℕ) : (((SignType.sign A.trace : ℤ) • A) ^ n).trace =
      A.trace.sign ^ n * (A ^ n).trace := by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, Int.sign_eq_sign]
  have hlog := logOf_one_sub_C_mul_X_add_C_mul_X_sq ((|A.trace| : ℤ) : ℚ) ((A.det : ℤ) : ℚ)
    (t := fun n ↦ ((A.trace.sign ^ n * (A ^ n).trace : ℤ) : ℚ)) (by simp [Matrix.trace_one])
    (by simp) fun n ↦ by
      have h := Matrix.trace_pow_add_two_fin_two ((SignType.sign A.trace : ℤ) • A) n
      rw [hB, hB, hB, Matrix.trace_sign_trace_smul, Matrix.det_sign_smul_fin_two htr] at h
      exact_mod_cast h
  rw [← logOf_inj (by simp) (by simp), logOf_mul (by simp) (by simp),
    logOf_mul (by simp) (by simp), logOf_artinMazurZeta, hlog, logOf_one_sub_C_mul_X,
    logOf_one_sub_C_mul_X]
  ext n
  simp only [map_add, coeff_mk, ← smul_add]
  congr 1
  rw [← Int.cast_natCast, natCard_fixedPoints_iterate_toralEndomorphism_fin_two hdet htr h]
  push_cast
  ring

/-- **The zeta function of a hyperbolic automorphism of the two-torus.** Let `A` be a `2 × 2`
integer matrix with determinant `δ = ± 1` and trace `τ`, none of whose complex eigenvalues has
modulus one, and let `σ` be the sign of `τ`. The Artin–Mazur zeta function
`exp (∑ₙ #Fix(f_Aⁿ) tⁿ / n)` of the toral endomorphism `f_A` of `A` is
`(1 - σ t) (1 - σ δ t) / (1 - |τ| t + δ t²)`, stated without inverses. -/
theorem artinMazurZeta_toralEndomorphism_mul {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : IsUnit A.det) (hA : A.IsSpectrallyHyperbolic) :
    artinMazurZeta (toralEndomorphism A) *
        (1 - C ((|A.trace| : ℤ) : ℚ) * X + C ((A.det : ℤ) : ℚ) * X ^ 2) =
      (1 - C ((A.trace.sign : ℤ) : ℚ) * X) * (1 - C ((A.trace.sign * A.det : ℤ) : ℚ) * X) := by
  -- Pass to the real matrix of `A`, whose eigenvalues are those of `A`.
  have hd : (A.map (Int.castRingHom ℝ)).det = A.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
  have ht : (A.map (Int.castRingHom ℝ)).trace = A.trace := by
    rw [← AddMonoidHom.map_trace, eq_intCast]
  have hlt := (Matrix.isSpectrallyHyperbolic_iff_fin_two (A := A.map (Int.castRingHom ℝ))
    (by rw [hd]; exact_mod_cast Int.isUnit_iff_abs_eq.1 hdet)).1 (by
      rwa [Int.coe_castRingHom, Matrix.isSpectrallyHyperbolic_map_intCast])
  rw [hd, ht] at hlt
  have hlt' : 1 + A.det < |A.trace| := by exact_mod_cast hlt
  -- `det A ≥ -1`, so `|trace A| > 0`.
  have htr : A.trace ≠ 0 := by
    rw [← abs_pos]
    linarith [neg_abs_le A.det, Int.isUnit_iff_abs_eq.1 hdet]
  exact artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace hdet htr hlt'.le

end TauCeti
