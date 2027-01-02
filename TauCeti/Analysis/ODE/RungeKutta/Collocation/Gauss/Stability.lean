/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Collocation.Gauss.Basic
public import TauCeti.Analysis.ODE.RungeKutta.LinearStability
public import TauCeti.Analysis.ODE.RungeKutta.Stability.Polynomial
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
import TauCeti.Analysis.ODE.RungeKutta.Order.Simplifying
import TauCeti.Analysis.ODE.RungeKutta.Stability.Pade

/-!
# The stability function of the Gauss methods

The stability function of the `s`-stage Gauss method is the diagonal Padé approximant
`p_ss(z) / q_ss(z)` of the exponential, and the method is A-stable.

The results are proved for the tableaux that satisfy the simplifying assumptions `B(2s)` and `C(s)`.
These imply `D(s)`, hence the tree conditions through order `2s`. Numerator and denominator of the
stability function have degree at most `s`, so they form the `[s/s]` Padé pair.

For A-stability, `B(2s)` and `C(s)` make the algebraic-stability matrix vanish and the weights
positive, which bounds the stability function on the closed left half-plane away from its poles.
There are no poles there: if `v = z A v` with `Re z ≤ 0`, the energy estimate behind algebraic
stability gives `∑ i, b i * v i = 0`, then `D(s)` gives `∑ i, b i * c i ^ q * v i = 0` for all
`q < s` by induction, and `v = 0` as the nodes are distinct.

On the imaginary axis the stability function has absolute value `1`, so the Gauss methods are not
L-stable.

## Main results

* `TauCeti.ButcherTableau.treeConditions_of_simplifyingB_of_simplifyingC`,
  `TauCeti.gauss_treeConditions`: the tree conditions through order `2s`.
* `TauCeti.ButcherTableau.stabNum_eq_padeNum_and_stabDen_eq_padeDen_of_simplifyingB_of_simplifyingC`
  gives the Padé pair.
* `TauCeti.ButcherTableau.isAStable_of_simplifyingB_of_simplifyingC`: A-stability.
* `TauCeti.ButcherTableau.norm_stabilityFunction_mul_I_of_stabDen_eq_stabNum_comp_neg_X`,
  `TauCeti.ButcherTableau.not_isLStable_of_simplifyingB_of_simplifyingC`: the absolute value on the
  imaginary axis, and the failure of L-stability.
* `TauCeti.gauss_stability`: the Padé pair and A-stability for the Gauss methods.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Theorem IV.5.2, p. 72.
-/

public section

open Function

namespace TauCeti

variable {s : ℕ}

namespace ButcherTableau

variable {T : ButcherTableau s}

/-- **Under `B(2s)` and `C(s)` the stability function is the `[s/s]` Padé approximant** of the
exponential. -/
theorem stabNum_eq_padeNum_and_stabDen_eq_padeDen_of_simplifyingB_of_simplifyingC
    (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : T.stabNum = padeNum s s ∧ T.stabDen = padeDen s s :=
  stabNum_eq_padeNum_and_stabDen_eq_padeDen T.natDegree_stabNum_le T.natDegree_stabDen_le
    fun _ hj ↦ (treeConditions_of_simplifyingB_of_simplifyingC (r := s)
      (hB.mono (by omega)) hC).dotProduct_pow_mulVec_one hj

/-- **`B(2s)` and `C(s)` give A-stability.** -/
theorem isAStable_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : T.IsAStable := by
  have h := hB.mono (Nat.sub_le _ 1)
  have hD := simplifyingD_of_simplifyingB_of_simplifyingC (r := s)
    (hB.mono (by omega)) hC
  exact isAStable_of_isAlgebraicallyStable_of_simplifyingD
    (isAlgebraicallyStable_of_simplifyingB_of_simplifyingC hB hC) h.injective_c
    (fun i ↦ (h.b_pos i).ne') (hD.mono (Nat.sub_le _ 1))

/-- **`B(2s)` and `C(s)` exclude L-stability.** In particular the Gauss methods are not L-stable. -/
theorem not_isLStable_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : ¬T.IsLStable := by
  obtain ⟨hP, hQ⟩ :=
    stabNum_eq_padeNum_and_stabDen_eq_padeDen_of_simplifyingB_of_simplifyingC hB hC
  apply not_isLStable_of_stabDen_eq_stabNum_comp_neg_X
  rw [hP, hQ, padeDen_eq_padeNum_comp_neg_X]

end ButcherTableau

variable {c : Fin s → ℝ}

/-- The Gauss methods satisfy the tree conditions through order `2s`. -/
theorem gauss_treeConditions (hc : Injective c) (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) :
    (collocationTableau c).TreeConditions (2 * s) := by
  rw [two_mul]
  exact ButcherTableau.treeConditions_of_simplifyingB_of_simplifyingC (r := s)
    ((gauss_simplifyingB hc hroot).mono (by omega))
    (simplifyingC_collocationTableau hc)

/-- **Stability of the Gauss methods.** The stability function of the `s`-stage Gauss method is the
`[s/s]` Padé approximant of the exponential, and the method is A-stable. -/
theorem gauss_stability (hc : Injective c) (hroot : ∀ i, (gaussNodePoly s).IsRoot (c i)) :
    (collocationTableau c).stabNum = padeNum s s ∧
      (collocationTableau c).stabDen = padeDen s s ∧ (collocationTableau c).IsAStable :=
  have hB := gauss_simplifyingB hc hroot
  have hC := simplifyingC_collocationTableau hc
  have h :=
    ButcherTableau.stabNum_eq_padeNum_and_stabDen_eq_padeDen_of_simplifyingB_of_simplifyingC hB hC
  ⟨h.1, h.2, ButcherTableau.isAStable_of_simplifyingB_of_simplifyingC hB hC⟩

end TauCeti
