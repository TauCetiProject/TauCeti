/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.Analysis.ODE.RungeKutta.NonlinearStability
import Mathlib.Tactic.Module

/-!
# Linear and quadratic invariants of Runge–Kutta steps

A function `I` of the state is an invariant of the field `f` when it is constant along every
solution of `y' = f (t, y)`. For a linear function `ℓ` this means `ℓ (f t u) = 0`, and for the
quadratic function `u ↦ B u u` of a bilinear map `B` it means `B (f t u) u + B u (f t u) = 0`.
This file proves that every Runge–Kutta step preserves the linear invariants of the field, and
that the steps of a tableau whose algebraic-stability matrix
`ButcherTableau.algStabMatrix` (with entries `b i * A i j + b j * A j i - b i * b j`) vanishes
preserve its quadratic invariants (Cooper's theorem). No uniqueness of the stage vector and no
Lipschitz, continuity or symmetry condition is assumed: the statements hold for every stage
vector of every field on a real vector space, and the bilinear map need not be symmetric.

Both rest on an algebraic identity. For a bilinear map `B`, initial values `d`, `d'` and slopes
`v`, `v'`, write `Y i = d + h • ∑ j, A i j • v j` and `Y' i = d' + h • ∑ j, A i j • v' j` for the
stage values; then `B (d + h • ∑ i, b i • v i) (d' + h • ∑ i, b i • v' i)` equals

  `B d d' + h • ∑ i, b i • (B (v i) (Y' i) + B (Y i) (v' i)) - h² • ∑ i j, M i j • B (v i) (v' j)`

with `M = algStabMatrix`. For a stage vector `k`, so that `k i = f (t + c i * h) (Y i)`, and an
invariant `B` of `f`, the middle sum vanishes; when `M = 0` the last one does too. With two
different pairs `(d, v)` and `(d', v')` the identity also applies to the two variations of a step
that enter its symplecticity.

## Main results

* `TauCeti.ButcherTableau.bilin_add_smul_sum_eq`: the identity above. For the inner product and
  `(d', v') = (d, v)` it reduces to `TauCeti.ButcherTableau.norm_add_weighted_sum_sq`.
* `TauCeti.ButcherTableau.map_add_smul_sum_eq_of_isStage`: every Runge–Kutta step preserves
  every linear invariant of the field.
* `TauCeti.ButcherTableau.bilin_add_smul_sum_eq_of_isStage`: **Cooper's theorem**. If
  `algStabMatrix = 0`, every step preserves every quadratic invariant `u ↦ B u u` of the field.
* `TauCeti.ButcherTableau.norm_add_smul_sum_eq_of_isStage`: in particular, if
  `algStabMatrix = 0` and `⟪f t u, u⟫ = 0` for all `t`, `u`, every step preserves the norm.
* `TauCeti.ButcherTableau.algStabMatrix_eq_zero_iff`: Cooper's condition entrywise,
  `b i * A i j + b j * A j i = b i * b j`.

## References

* G. J. Cooper, *Stability of Runge–Kutta methods for trajectory problems*, IMA J. Numer. Anal.
  **7** (1987), 1–13.
* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Sections IV.1 and IV.2.
* J. M. Sanz-Serna, *Symplectic Runge–Kutta schemes for adjoint equations, automatic
  differentiation, optimal control and more*, arXiv:1503.04021, 2015, Theorem 2.1 and (2.8).
-/

public section

open scoped InnerProductSpace

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- **Cooper's condition** `b i * A i j + b j * A j i = b i * b j`, for all `i` and `j`, says
that the algebraic-stability matrix vanishes. -/
theorem algStabMatrix_eq_zero_iff :
    T.algStabMatrix = 0 ↔ ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j := by
  simp only [← Matrix.ext_iff, algStabMatrix_apply, Matrix.zero_apply, sub_eq_zero]

variable {M N P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P]

/-- The value of a bilinear map `B` on two Runge–Kutta updates `d + h • ∑ i, b i • v i` and
`d' + h • ∑ i, b i • v' i`: it is `B d d'`, plus `h` times the `b`-weighted sum of
`B (v i) (Y' i) + B (Y i) (v' i)` over the stage values `Y i = d + h • ∑ j, A i j • v j` and
`Y' i = d' + h • ∑ j, A i j • v' j`, minus `h ^ 2` times the sum of `B (v i) (v' j)` weighted by
the algebraic-stability matrix. -/
theorem bilin_add_smul_sum_eq (B : M →ₗ[ℝ] N →ₗ[ℝ] P) (h : ℝ) (d : M) (v : Fin s → M)
    (d' : N) (v' : Fin s → N) :
    B (d + h • ∑ i, T.b i • v i) (d' + h • ∑ i, T.b i • v' i) =
      B d d' + h • ∑ i, T.b i • (B (v i) (d' + h • ∑ j, T.A i j • v' j) +
        B (d + h • ∑ j, T.A i j • v j) (v' i)) -
      h ^ 2 • ∑ i, ∑ j, T.algStabMatrix i j • B (v i) (v' j) := by
  -- Expand every term into the four double sums of `B (v i) (v' j)` with coefficients
  -- `b i * b j`, `b i * A i j`, `b j * A j i` and `algStabMatrix i j`.
  have hbb : B (∑ i, T.b i • v i) (∑ i, T.b i • v' i) =
      ∑ i, ∑ j, (T.b i * T.b j) • B (v i) (v' j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hbA : ∑ i, T.b i • B (v i) (∑ j, T.A i j • v' j) =
      ∑ i, ∑ j, (T.b i * T.A i j) • B (v i) (v' j) := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hAb : ∑ i, T.b i • B (∑ j, T.A i j • v j) (v' i) =
      ∑ i, ∑ j, (T.b j * T.A j i) • B (v i) (v' j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    exact Finset.sum_comm
  have hM : ∑ i, ∑ j, T.algStabMatrix i j • B (v i) (v' j) =
      ∑ i, ∑ j, (T.b i * T.A i j) • B (v i) (v' j) +
        ∑ i, ∑ j, (T.b j * T.A j i) • B (v i) (v' j) -
        ∑ i, ∑ j, (T.b i * T.b j) • B (v i) (v' j) := by
    simp only [algStabMatrix_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hd : ∑ i, T.b i • B d (v' i) = B d (∑ i, T.b i • v' i) := by
    simp only [map_sum, map_smul]
  have hd' : ∑ i, T.b i • B (v i) d' = B (∑ i, T.b i • v i) d' := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
    Finset.sum_add_distrib]
  simp_rw [smul_comm (T.b _) h]
  rw [← Finset.smul_sum, ← Finset.smul_sum, hbb, hbA, hAb, hd, hd', hM]
  module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {T} {f : ℝ → E → E} {t h : ℝ} {y : E}
  {k : Fin s → E}

/-- **Linear invariants.** Every Runge–Kutta step preserves every linear invariant of the
field: if `ℓ (f t u) = 0` for all `t` and `u`, then `ℓ` takes the same value at the step
`y + h • ∑ i, b i • k i` as at `y`, for every stage vector `k`. -/
theorem map_add_smul_sum_eq_of_isStage {F : Type*} [FunLike F E P] [LinearMapClass F ℝ E P]
    (ℓ : F) (hℓ : ∀ t u, ℓ (f t u) = 0) (hk : T.IsStage f t y h k) :
    ℓ (y + h • ∑ i, T.b i • k i) = ℓ y := by
  have hki (i : Fin s) : ℓ (k i) = 0 := by
    rw [isStage_iff.mp hk i]
    exact hℓ _ _
  simp only [map_add, map_smul, map_sum, hki, smul_zero, Finset.sum_const_zero, add_zero]

/-- **Cooper's theorem.** If the algebraic-stability matrix of the tableau vanishes, that is
`b i * A i j + b j * A j i = b i * b j` for all `i` and `j`, every Runge–Kutta step preserves
every quadratic invariant of the field: if `B (f t u) u + B u (f t u) = 0` for all `t` and `u`,
then `B z z = B y y` for the step `z = y + h • ∑ i, b i • k i` and every stage vector `k`. -/
theorem bilin_add_smul_sum_eq_of_isStage (hT : T.algStabMatrix = 0) (B : E →ₗ[ℝ] E →ₗ[ℝ] P)
    (hB : ∀ t u, B (f t u) u + B u (f t u) = 0) (hk : T.IsStage f t y h k) :
    B (y + h • ∑ i, T.b i • k i) (y + h • ∑ i, T.b i • k i) = B y y := by
  have hstage (i : Fin s) :
      B (k i) (y + h • ∑ j, T.A i j • k j) + B (y + h • ∑ j, T.A i j • k j) (k i) = 0 := by
    have hi := hB (t + T.c i * h) (y + h • ∑ j, T.A i j • k j)
    rwa [← isStage_iff.mp hk i] at hi
  rw [T.bilin_add_smul_sum_eq, hT]
  simp only [hstage, Matrix.zero_apply, zero_smul, smul_zero, Finset.sum_const_zero, add_zero,
    sub_zero]

/-- If the algebraic-stability matrix of the tableau vanishes and the field is orthogonal to the
state, `⟪f t u, u⟫ = 0` for all `t` and `u`, every Runge–Kutta step preserves the norm:
`‖y + h • ∑ i, b i • k i‖ = ‖y‖` for every stage vector `k`. -/
theorem norm_add_smul_sum_eq_of_isStage {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : ℝ → F → F} {y : F} {k : Fin s → F} (hT : T.algStabMatrix = 0)
    (hf : ∀ t u, ⟪f t u, u⟫_ℝ = 0) (hk : T.IsStage f t y h k) :
    ‖y + h • ∑ i, T.b i • k i‖ = ‖y‖ := by
  have hB (t : ℝ) (u : F) : innerₗ F (f t u) u + innerₗ F u (f t u) = 0 := by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_comm (f t u) u, hf, add_zero]
  have hnorm := bilin_add_smul_sum_eq_of_isStage hT (innerₗ F) hB hk
  rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hnorm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm

end TauCeti.ButcherTableau
