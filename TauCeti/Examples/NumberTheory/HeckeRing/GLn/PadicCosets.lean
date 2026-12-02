/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic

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

open HeckeRing.GLn TauCeti IsLocalRing

namespace TauCeti.Examples.PadicCosets

variable (p : ℕ) [hp : Fact p.Prime]

/-- `p` as a unit of `ℚ_p`. -/
noncomputable abbrev unitP : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)

/-- The residue field of `ℤ_p` is finite. -/
theorem finite_residueField : Finite (ResidueField ℤ_[p]) :=
  Finite.of_equiv _ PadicInt.residueField.symm.toEquiv

/-- The residue field of `ℤ_p` has `p` elements. -/
theorem natCard_residueField : Nat.card (ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-- The image of `p ∈ ℤ_p` in `ℚ_p` is the unit `p`. -/
theorem algebraMap_p : algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) = (unitP p : ℚ_[p]) := by
  simp [unitP]

/-- **`GL₂(ℤ_p) diag(p, 1) GL₂(ℤ_p)` is the union of `p + 1` left cosets.** -/
example : (minusculeCoset ℤ_[p] (unitP p) 2 1).degree = p + 1 := by
  have := finite_residueField p
  rw [degree_minusculeCoset PadicInt.irreducible_p (algebraMap_p p) (by norm_num),
    natCard_residueField]
  simp [gaussianBinomial_succ_succ, add_comm]

/-- The double coset of the central element `diag(p, p)` is a single left coset. -/
example : (minusculeCoset ℤ_[p] (unitP p) 2 2).degree = 1 := by
  have := finite_residueField p
  rw [degree_minusculeCoset PadicInt.irreducible_p (algebraMap_p p) le_rfl, gaussianBinomial_self]

/-- `diag(p, 1)` is `diag(p^{(1)}, 1^{(1)})`. -/
example : ((minusculeDiag (unitP p) 2 1 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
    Matrix.diagonal ![(p : ℚ_[p]), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minusculeDiag_def, diagGL_apply]

end TauCeti.Examples.PadicCosets
