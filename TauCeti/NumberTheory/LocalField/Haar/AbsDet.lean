/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.LocalField.Units.Decomposition

/-!
# The modulus of the determinant over a nonarchimedean local field

Let `F` be a nonarchimedean local field. The homomorphism `Matrix.GeneralLinearGroup.absDet`,
`g ↦ |det g|`, is trivial on the maximal compact subgroup `GL_ι(𝒪[F])` of `GL_ι(F)`, and its complex
powers are continuous.

## Main results

* `TauCeti.natCard_residueField_cpow_ne_zero`: the complex powers of the order of the residue field
  are not zero.
* `Matrix.GeneralLinearGroup.absDet_eq_one_of_mem_integralGL`: `|det k| = 1` for `k ∈ GL_ι(𝒪[F])`.
* `Matrix.GeneralLinearGroup.continuous_absDet_cpow`: `g ↦ |det g| ^ s` is continuous.
* `Matrix.GeneralLinearGroup.absDet_diagonal_zpow_mul_cpow`: the values of `|det g| ^ s` on
  `diag(π ^ e) GL_ι(𝒪[F])`.
* `Matrix.GeneralLinearGroup.absDet_minusculeDiag_cpow`: the value of `|det g| ^ s` at
  `diag(π, …, π, 1, …, 1)`.
-/

public section

open HeckeRing.GLn MeasureTheory TauCeti ValuativeRel
open scoped NNReal

/-- A complex power `q ^ s` of the order `q` of the residue field is not zero. -/
theorem TauCeti.natCard_residueField_cpow_ne_zero (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (s : ℂ) : (Nat.card 𝓀[F] : ℂ) ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (.inl (Nat.cast_ne_zero.2 Nat.card_pos.ne'))

namespace Matrix.GeneralLinearGroup

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The determinant of a matrix in `GL_ι(𝒪[F])` has absolute value `1`. -/
theorem absDet_eq_one_of_mem_integralGL {k : GL ι F} (hk : k ∈ integralGL 𝒪[F] F ι) :
    absDet k = 1 := by
  obtain ⟨k, rfl⟩ := hk
  rw [absDet_apply, GeneralLinearGroup.map_det, Algebra.algebraMap_ofSubring]
  exact Units.distribHaarChar_map_subtype_eq_one _

/-- The function `g ↦ |det g| ^ s` is continuous on `GL_ι(F)`, for every complex `s`. -/
theorem continuous_absDet_cpow (s : ℂ) :
    Continuous fun g : GL ι F ↦ ((absDet g : ℝ) : ℂ) ^ s := by
  simp only [absDet_apply, distribHaarChar_eq_zpow]
  exact (continuous_of_discreteTopology (f := fun k : Multiplicative ℤ ↦
    (((Nat.card 𝓀[F] : ℝ≥0) ^ (-k.toAdd) : ℝ≥0) : ℂ) ^ s)).comp
      ((continuous_normalizedValuation F).comp GeneralLinearGroup.continuous_det)

/-- The function `g ↦ |det g| ^ s` takes the value `(q ^ (-s)) ^ (∑ᵢ eᵢ)` on
`diag(π ^ e) GL_ι(𝒪[F])`, for a uniformizer `π` and `q` the order of the residue field. -/
theorem absDet_diagonal_zpow_mul_cpow {π : Fˣ} (hπ : IsUniformizer F π) (e : ι → ℤ)
    {κ : GL ι F} (hκ : κ ∈ integralGL 𝒪[F] F ι) (s : ℂ) :
    ((absDet (GeneralLinearGroup.diagonal (fun i ↦ π ^ e i) * κ) : ℝ) : ℂ) ^ s =
      ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ∑ i, e i := by
  have hq : (0 : ℝ) < Nat.card 𝓀[F] := Nat.cast_pos.2 Nat.card_pos
  rw [map_mul, absDet_eq_one_of_mem_integralGL hκ, mul_one, absDet_diagGL]
  have hpow (r : ℝ) (hr : 0 < r) (n : ℤ) : ((r ^ n : ℝ) : ℂ) ^ s = ((r : ℂ) ^ s) ^ n := by
    have harg : n * (r : ℂ).arg = 0 := by rw [Complex.arg_ofReal_of_nonneg hr.le, mul_zero]
    rw [Complex.ofReal_zpow, ← Complex.cpow_int_mul' (by rw [harg]; exact neg_lt_zero.2 Real.pi_pos)
      (harg.trans_le Real.pi_pos.le), Complex.cpow_int_mul]
  have hqs : (((Nat.card 𝓀[F] : ℝ)⁻¹ : ℝ) : ℂ) ^ s = (Nat.card 𝓀[F] : ℂ) ^ (-s) := by
    have := hpow _ hq (-1)
    rwa [_root_.zpow_neg_one, _root_.zpow_neg_one, Complex.ofReal_natCast,
      ← Complex.cpow_neg] at this
  rw [← hqs, ← hpow _ (inv_pos.2 hq)]
  congr 2
  simp only [map_zpow, distribHaarChar_of_isUniformizer hπ]
  push_cast
  exact Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (inv_ne_zero hq.ne').isUnit e

/-- The function `g ↦ |det g| ^ s` takes the value `(q ^ (-s)) ^ j` at `diag(π^{(j)}, 1^{(n - j)})`,
for a uniformizer `π` and `q` the order of the residue field. -/
theorem absDet_minusculeDiag_cpow {π : Fˣ} (hπ : IsUniformizer F π) {n j : ℕ} (hj : j ≤ n)
    (s : ℂ) :
    ((absDet (minusculeDiag π n j) : ℝ) : ℂ) ^ s = ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ j := by
  have hd : minusculeDiag π n j =
      GeneralLinearGroup.diagonal fun i : Fin n ↦ π ^ (if (i : ℕ) < j then (1 : ℤ) else 0) := by
    rw [minusculeDiag_def]
    congr 1
    ext i
    split_ifs <;> simp
  rw [hd, ← mul_one (GeneralLinearGroup.diagonal _), absDet_diagonal_zpow_mul_cpow hπ _ (one_mem _),
    Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hj, zpow_natCast]

end Matrix.GeneralLinearGroup
