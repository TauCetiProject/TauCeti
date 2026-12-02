/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Checks: the `p + 1` left cosets of `GL₂(ℤ_p) diag(p, 1) GL₂(ℤ_p)`

For `G = GL₂(ℚ_p)` and `U = GL₂(ℤ_p)`, the double coset `U diag(p, 1) U` is the union of `p + 1`
left cosets `gU` (SmoothRepresentationsOfLocalGroups SR.1.2, *permutation-hecke-algebra*,
Checks). Here `GL₂(ℤ_p)` is the group of integral points `HeckeRing.GLn.integralGL ℤ_[p] ℚ_[p]`
(`HeckeRing.GLn.glPadicInt_eq_integralGL`), `diag(p, 1)` is the matrix
`HeckeRing.GLn.minusculeDiag p 2 1`, and the count is the case `n = 2`, `j = 1`, `q = p` of the
Gaussian binomial count `HeckeRing.GLn.degree_minusculeCoset`: the residue field of `ℤ_p` has `p`
elements, so `[2, 1]_p = p + 1`; in particular the double coset is not a single left coset. The
double coset `U diag(p, p) U` of the central element `diag(p, p)` is a single left coset.
-/

public section

open HeckeRing.GLn TauCeti

namespace TauCeti.Examples.PadicCosets

variable (p : ℕ) [Fact p.Prime]

/-- **`GL₂(ℤ_p) diag(p, 1) GL₂(ℤ_p)` is the union of `p + 1` left cosets.** -/
example : (minusculeCoset ℤ_[p] (padicPrimeUnit p) 2 1).degree = p + 1 := by
  rw [degree_minusculeCoset PadicInt.irreducible_p (by simp) (by norm_num),
    PadicInt.card_residueField]
  simp [gaussianBinomial_succ_succ, add_comm]

/-- The double coset of the central element `diag(p, p)` is a single left coset. -/
example : (minusculeCoset ℤ_[p] (padicPrimeUnit p) 2 2).degree = 1 := by
  rw [degree_minusculeCoset PadicInt.irreducible_p (by simp) le_rfl, gaussianBinomial_self]

/-- `diag(p, 1)` is `diag(p^{(1)}, 1^{(1)})`. -/
example :
    ((minusculeDiag (padicPrimeUnit p) 2 1 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      Matrix.diagonal ![(p : ℚ_[p]), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minusculeDiag_def, diagGL_apply]

end TauCeti.Examples.PadicCosets
