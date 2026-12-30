/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar

/-!
# The modulus of the determinant

For a locally compact commutative ring `R`, for instance a local field,
`Matrix.GeneralLinearGroup.absDet` is the homomorphism `g ↦ |det g|` from `GLₙ(R)` to the
nonnegative reals, where `|·|` is the Haar character of `R`. It is trivial on upper-unitriangular
matrices, the product of the `|tᵢ|` on diagonal matrices, and compatible with the embeddings
`g ↦ diag(g, I)`.
-/

public section
noncomputable section

open MeasureTheory Measure TauCeti

open scoped NNReal

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The modulus of the determinant, `g ↦ |det g|`, where `|·|` is the Haar character of `R`: the
factor by which multiplication by a unit scales additive Haar measure. This is the normalized
absolute value of a nonarchimedean local field, the usual one of `ℝ`, and `z ↦ ‖z‖ ^ 2` on `ℂ`. -/
def absDet : GL ι R →* ℝ≥0 := (distribHaarChar R).comp det

theorem absDet_apply (g : GL ι R) : absDet g = distribHaarChar R (det g) :=
  (rfl)

theorem absDet_pos (g : GL ι R) : 0 < absDet g := by
  rw [absDet_apply]
  exact distribHaarChar_pos

theorem coe_absDet_ne_zero (g : GL ι R) : ((absDet g : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 (absDet_pos g).ne')

@[simp]
theorem absDet_stabilizeGL {m n : ℕ} (h : m ≤ n) (g : GL (Fin m) R) :
    absDet (stabilizeGL R h g) = absDet g := by
  rw [absDet_apply, absDet_apply, det_stabilizeGL]

@[simp]
theorem absDet_coe_upperUnitriangularGroup {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : upperUnitriangularGroup ι R) : absDet (u : GL ι R) = 1 := by
  rw [absDet_apply, UpperUnitriangularGroup.det_coe, map_one]

@[simp]
theorem absDet_diagonal (t : ι → Rˣ) :
    absDet (GeneralLinearGroup.diagonal t) = ∏ i, distribHaarChar R (t i) := by
  rw [absDet_apply, det_diagGL, map_prod]

theorem absDet_mul_cpow (g k : GL ι R) (s : ℂ) :
    ((absDet (g * k) : ℝ) : ℂ) ^ s = ((absDet g : ℝ) : ℂ) ^ s * ((absDet k : ℝ) : ℂ) ^ s := by
  rw [map_mul, NNReal.coe_mul, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (NNReal.coe_nonneg _)]

end Matrix.GeneralLinearGroup
