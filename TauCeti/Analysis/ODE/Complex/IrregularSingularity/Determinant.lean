/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.BlockSplitting
public import TauCeti.RingTheory.PowerSeries.Radius
import TauCeti.RingTheory.Derivation.Determinant

/-!
# The determinant of a formal gauge transformation

Let `T` be a formal gauge transformation of Poincaré rank `r` from the system with matrix `B` to the
one with matrix `A`, that is, `X^(r+1) T′ = A T - T B` (`TauCeti.IsFormalGauge`). Its determinant
satisfies **Liouville's formula**

```text
X^(r+1) (det T)′ = (tr A - tr B) det T,
```

the scalar equation of rank `r` with coefficient `tr A - tr B`. This is Jacobi's formula for the
derivation `X^(r+1) d⁄dX` (`Derivation.leibniz_det_of_map_eq_mul_sub_mul`), over any commutative
ring.

Over a normed `ℚ`-algebra, for instance `ℂ`, it follows that `det T` converges whenever `T` is
invertible and `tr A - tr B` converges, in particular whenever the diagonal entries of `A` and `B`
converge. No convergence of `T` itself is assumed: the formal gauge transformations at an irregular
singular point typically diverge, and the theorem says that their determinants do not. Convergence
of a power series `f` is expressed as `0 < f.radius`, which by
`PowerSeries.radius_pos_iff_exists_norm_coeff_le_mul_pow` says that its coefficients grow at most
geometrically.

## Main results

* `TauCeti.IsFormalGauge.X_pow_mul_derivative_det`: Liouville's formula.
* `TauCeti.IsFormalGauge.radius_det_pos`: if `T` is invertible and `tr A - tr B` has positive
  radius, then `det T` has positive radius.
* `TauCeti.IsFormalGauge.radius_det_pos_of_radius_diag_pos`: the same conclusion when every
  diagonal entry of `A` and of `B` has positive radius.

## References

* E. A. Coddington, N. Levinson, *Theory of Ordinary Differential Equations*, McGraw-Hill, 1955,
  Chapter 1: the Abel–Liouville formula for the determinant of a fundamental matrix.
* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Chapter 3: formal gauge
  transformations of linear systems at an irregular singular point.
-/

public section

open Matrix PowerSeries

namespace TauCeti

variable {R ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

section CommRing

variable [CommRing R] {A B T : Matrix ι ι R⟦X⟧}

/-- **Liouville's formula.** If `T` is a formal gauge transformation of Poincaré rank `r` from `B`
to `A`, then `X^(r+1) (det T)′ = (tr A - tr B) det T`. -/
theorem IsFormalGauge.X_pow_mul_derivative_det (hT : IsFormalGauge r A B T) :
    X ^ (r + 1) * d⁄dX T.det = (A.trace - B.trace) * T.det := by
  -- Jacobi's formula for the derivation `D = X^(r+1) d⁄dX`, for which `D T = T (-B) - (-A) T`.
  let D : Derivation R R⟦X⟧ R⟦X⟧ := (X ^ (r + 1) : R⟦X⟧) • d⁄dX
  have hD : T.map D = T * -B - -A * T := by
    have hmap : T.map D = (X ^ (r + 1) : R⟦X⟧) • T.map d⁄dX := by
      ext i j
      rw [map_apply, smul_apply, Matrix.smul_apply, map_apply]
    rw [hmap, isFormalGauge_iff.1 hT, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
      neg_add_eq_sub]
  have h := D.leibniz_det_of_map_eq_mul_sub_mul hD
  rwa [trace_neg, trace_neg, neg_sub_neg, mul_comm] at h

end CommRing

section Normed

variable [NormedCommRing R] [NormedAlgebra ℚ R] {A B T : Matrix ι ι R⟦X⟧}

/-- **Convergence of the determinant of a formal gauge transformation.** Over a normed
`ℚ`-algebra, let `T` be an invertible formal gauge transformation of Poincaré rank `r` from `B` to
`A`. If `tr A - tr B` has positive radius, then so has `det T`, whether or not `T` converges. -/
theorem IsFormalGauge.radius_det_pos (hT : IsFormalGauge r A B T) (hdet : IsUnit T.det)
    (hAB : 0 < (A.trace - B.trace).radius) : 0 < T.det.radius :=
  radius_pos_of_X_pow_mul_derivative_eq_mul hdet hAB hT.X_pow_mul_derivative_det

/-- **Convergence of the determinant of a formal gauge transformation**, entrywise form. Over a
normed `ℚ`-algebra, let `T` be an invertible formal gauge transformation of Poincaré rank `r` from
`B` to `A`. If every diagonal entry of `A` and of `B` has positive radius (for instance, if all
entries of `A` and `B` converge), then `det T` has positive radius. -/
theorem IsFormalGauge.radius_det_pos_of_radius_diag_pos (hT : IsFormalGauge r A B T)
    (hdet : IsUnit T.det) (hA : ∀ i, 0 < (A i i).radius) (hB : ∀ i, 0 < (B i i).radius) :
    0 < T.det.radius := by
  have hadd (f g : R⟦X⟧) (hf : 0 < f.radius) (hg : 0 < g.radius) : 0 < (f + g).radius :=
    (lt_min hf hg).trans_le (min_radius_le_radius_add f g)
  have htrace (M : Matrix ι ι R⟦X⟧) (hM : ∀ i, 0 < (M i i).radius) : 0 < M.trace.radius :=
    Finset.sum_induction _ (fun f : R⟦X⟧ ↦ 0 < f.radius) hadd (by simp) fun i _ ↦ hM i
  refine hT.radius_det_pos hdet ?_
  rw [sub_eq_add_neg, ← trace_neg]
  exact hadd _ _ (htrace A hA) (htrace (-B) fun i ↦ by simpa using hB i)

end Normed

end TauCeti
