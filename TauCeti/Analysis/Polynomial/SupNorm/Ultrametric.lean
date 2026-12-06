/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Polynomial.Norm
import Mathlib.RingTheory.Polynomial.GaussNorm
import TauCeti.Analysis.Polynomial.SupNorm.Basic

/-!
# Ultrametric multiplicativity and monic-factor monotonicity for `Polynomial.supNorm`

Over an ultrametric normed ring `K` with multiplicative norm (`[NormedRing K] [NormMulClass K]
[IsUltrametricDist K]`), Mathlib's `Polynomial.gaussNorm_mul` makes `Polynomial.supNorm`
multiplicative (`Polynomial.supNorm_mul`). Consequently, multiplying by a polynomial of sup norm
at least `1` (`Polynomial.supNorm_le_supNorm_mul_of_one_le_supNorm`) — in particular, any monic
polynomial (`Polynomial.supNorm_le_supNorm_mul_of_monic`) — never decreases `Polynomial.supNorm`.

## Main results

* `Polynomial.supNorm_mul`: Gauss's lemma for `Polynomial.supNorm` over ultrametric normed rings
  with multiplicative norm.
* `Polynomial.supNorm_le_supNorm_mul_of_one_le_supNorm`,
  `Polynomial.supNorm_le_supNorm_mul_of_monic`: multiplying by a polynomial of sup norm at least `1`
  or a monic polynomial does not decrease `Polynomial.supNorm`.

## Attribution

Adapted from `New.norm_coeff_le_of_mul_monic` in
`src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean)
(commit `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Polynomial

variable {K : Type*} [NormedRing K] [NormMulClass K] [IsUltrametricDist K]

/-- Gauss's lemma: `Polynomial.supNorm` is multiplicative over an ultrametric normed ring with
multiplicative norm. -/
@[simp]
theorem supNorm_mul (p q : K[X]) : (p * q).supNorm = p.supNorm * q.supNorm := by
  let v : AbsoluteValue K ℝ := NormMulClass.isAbsoluteValue_norm.toAbsoluteValue
  simp only [supNorm_eq_gaussNorm v fun _ ↦ by simp [v]]
  exact Polynomial.gaussNorm_mul (v := v) IsUltrametricDist.isNonarchimedean_norm one_pos p q

/-- Multiplying by a polynomial of sup norm at least `1` does not decrease `Polynomial.supNorm`
over an ultrametric normed ring with multiplicative norm. -/
theorem supNorm_le_supNorm_mul_of_one_le_supNorm {p q : K[X]} (hq : 1 ≤ q.supNorm) :
    p.supNorm ≤ (p * q).supNorm := by
  rw [supNorm_mul]
  exact le_mul_of_one_le_right p.supNorm_nonneg hq

/-- Multiplying by a monic polynomial does not decrease `Polynomial.supNorm` over an ultrametric
normed ring with multiplicative norm. -/
theorem supNorm_le_supNorm_mul_of_monic {p q : K[X]} (hq : q.Monic) :
    p.supNorm ≤ (p * q).supNorm := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact le_of_eq (congrArg Polynomial.supNorm (Subsingleton.elim p (p * q)))
  · have := NormMulClass.toNormOneClass (α := K)
    exact supNorm_le_supNorm_mul_of_one_le_supNorm (one_le_supNorm_of_monic hq)

end Polynomial
