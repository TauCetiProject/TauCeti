/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ChebyshevLegendre
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary

/-!
# Special values of the regularized Gauss function on the cut plane

The identity theorem extends the shifted Legendre polynomial formula and the binomial
formula (DLMF 15.4.6) from the unit disc to the principal branch.
-/

public section

open Set

namespace Complex

/-- `𝐅(n + 1, -n; 1; w)` is the shifted Legendre polynomial on the cut plane. -/
theorem regularizedGaussHypergeometric_natCast_add_one_neg_natCast (n : ℕ) {w : ℂ}
    (hw : 1 - w ∈ slitPlane) : regularizedGaussHypergeometric (n + 1) (-n) 1 w =
      ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℂ)).eval w := by
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (analyticOnNhd_regularizedGaussHypergeometric _ _ _)
    (AnalyticOnNhd.eval_polynomial _ |>.mono (subset_univ _)) (fun v hv => ?_) hw
  refine Eq.trans ?_ (TauCeti.shiftedLegendre_eval_eq_ordinaryHypergeometric n v).symm
  rw [regularizedGaussHypergeometric_comm, ← gaussHypergeometric_eq_ordinaryHypergeometric _ _
      (fun k h => (Nat.cast_add_one_ne_zero k) (by rw [h]; simp)) (mem_ball_zero_iff.1 hv),
    gaussHypergeometric_def, Gamma_one, one_mul]

/-- **DLMF 15.4.6** on the cut plane: `𝐅(a, b; b; w) = (1 - w)^{-a} / Γ(b)` for all complex `a` and
`b`. -/
theorem regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma (a b : ℂ) {w : ℂ}
    (hw : 1 - w ∈ slitPlane) :
    regularizedGaussHypergeometric a b b w = (1 - w) ^ (-a) / Gamma b := by
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (g := fun v => (1 - v) ^ (-a) / Gamma b) (analyticOnNhd_regularizedGaussHypergeometric _ _ _)
    (fun v hv => (AnalyticAt.cpow (by fun_prop) analyticAt_const hv).div_const) (fun v hv => ?_) hw
  have hv' := mem_ball_zero_iff.1 hv
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hv',
    regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma _ _ hv']

end Complex
