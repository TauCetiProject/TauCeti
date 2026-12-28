/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The incomplete beta function on the principal Gauss branch

Pfaff's transformation (DLMF 15.8.1) sends the argument of the Gauss series in
`TauCeti.incompleteBeta_eq_hypergeometric` to `x / (x - 1)`. For `1/2 ≤ x < 1` this lies
outside the open unit disk, but still on the negative real axis, where the principal
branch is holomorphic. This gives DLMF 8.17.9 throughout `[0, 1)`.
-/

public section

open Complex

namespace TauCeti

/-- DLMF 8.17.9 (Temme, *Special Functions*, Exercise 5.3) with the principal Gauss
function. The second parameter is unrestricted since the interval stops short of one.
At `a = 0` both sides vanish by totalization. -/
theorem incompleteBeta_eq_gaussHypergeometric {a x : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    (incompleteBeta a b x : ℂ) =
      (x : ℂ) ^ (a : ℂ) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) / a *
        gaussHypergeometric 1 (1 - (b : ℂ)) ((a : ℂ) + 1) ((x : ℂ) / ((x : ℂ) - 1)) := by
  have hx : |x| < 1 := (abs_of_nonneg hx₀).trans_lt hx₁
  have hcut : 1 - (x : ℂ) ∈ slitPlane := by
    simpa using ofReal_mem_slitPlane.mpr (sub_pos.mpr hx₁)
  have hc : ∀ k : ℕ, (a : ℂ) + 1 ≠ -k :=
    ne_neg_natCast_of_re_pos (by simp only [add_re, ofReal_re, one_re]; positivity)
  have hpfaff : gaussHypergeometric a (1 - b) (a + 1) x =
      (1 - (x : ℂ)) ^ ((b : ℂ) - 1) *
        gaussHypergeometric 1 (1 - b) (a + 1) ((x : ℂ) / (x - 1)) := by
    rw [gaussHypergeometric_def, gaussHypergeometric_def,
      regularizedGaussHypergeometric_comm, regularizedGaussHypergeometric_pfaff _ _ _ hcut]
    simp only [neg_sub, add_sub_cancel_left, regularizedGaussHypergeometric_comm (1 - b) 1]
    ring
  rw [incompleteBeta_eq_hypergeometric ha b hx, ofReal_mul, ofReal_div, ofReal_cpow hx₀,
    ofReal_ordinaryHypergeometric]
  push_cast
  rw [← gaussHypergeometric_eq_ordinaryHypergeometric _ _ hc (by simpa using hx), hpfaff]
  ring

end TauCeti
