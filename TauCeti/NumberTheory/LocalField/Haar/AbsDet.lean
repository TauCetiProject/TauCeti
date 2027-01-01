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
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.LocalField.QuasiCharacter
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# The modulus of the determinant over a nonarchimedean local field

Let `F` be a nonarchimedean local field. The homomorphism `Matrix.GeneralLinearGroup.absDet`,
`g ↦ |det g|`, is trivial on the maximal compact subgroup `GL_ι(𝒪[F])` of `GL_ι(F)`, and its complex
powers are continuous. At diagonal matrices of powers of a uniformizer they are powers of
`q ^ (-s)`, for `q` the order of the residue field.

## Main results

* `Matrix.GeneralLinearGroup.absDet_eq_one_of_mem_integralGL`: `|det k| = 1` for `k ∈ GL_ι(𝒪[F])`.
* `Matrix.GeneralLinearGroup.continuous_absDet_cpow`: `g ↦ |det g| ^ s` is continuous.
* `Matrix.GeneralLinearGroup.absDet_diagonal_zpow_cpow`: the powers of `|det diag(π ^ aᵢ)|`.
* `Matrix.GeneralLinearGroup.absDet_diagonal_zpow_mul_cpow`: the values of `|det g| ^ s` on
  `diag(π ^ e) GL_ι(𝒪[F])`.
* `Matrix.GeneralLinearGroup.absDet_minusculeDiag_cpow`: the value of `|det g| ^ s` at
  `diag(π, …, π, 1, …, 1)`.
-/

public section

open HeckeRing.GLn MeasureTheory TauCeti ValuativeRel
open scoped NNReal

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

/-- For a uniformizer `π` and `q` the order of the residue field,
`|det diag(π ^ aᵢ)| ^ s = (q ^ (-s)) ^ (∑ᵢ aᵢ)`. -/
theorem absDet_diagonal_zpow_cpow {π : Fˣ} (hπ : IsUniformizer F π) (a : ι → ℤ) (s : ℂ) :
    ((absDet (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) : ℝ) : ℂ) ^ s =
      ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ∑ i, a i := by
  have hq : (Nat.card 𝓀[F] : ℝ≥0) ≠ 0 := natCard_residueField_ne_zero F
  have h : absDet (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) =
      (Nat.card 𝓀[F] : ℝ≥0) ^ (-∑ i, a i) := by
    simp only [absDet_diagGL, map_zpow, distribHaarChar_of_isUniformizer hπ]
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (inv_ne_zero hq).isUnit, _root_.inv_zpow']
  rw [h, ← Complex.cpow_int_mul]
  push_cast
  rw [← Complex.cpow_int_mul' (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  congr 1
  push_cast
  ring

/-- The function `g ↦ |det g| ^ s` takes the value `(q ^ (-s)) ^ (∑ᵢ eᵢ)` on
`diag(π ^ e) GL_ι(𝒪[F])`, for a uniformizer `π` and `q` the order of the residue field. -/
theorem absDet_diagonal_zpow_mul_cpow {π : Fˣ} (hπ : IsUniformizer F π) (e : ι → ℤ)
    {κ : GL ι F} (hκ : κ ∈ integralGL 𝒪[F] F ι) (s : ℂ) :
    ((absDet (GeneralLinearGroup.diagonal (fun i ↦ π ^ e i) * κ) : ℝ) : ℂ) ^ s =
      ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ∑ i, e i := by
  have hord : (normalizedValuation F
      (det (GeneralLinearGroup.diagonal (fun i ↦ π ^ e i) * κ))).toAdd = ∑ i, e i := by
    simp only [map_mul, det_diagGL, map_prod, normalizedValuation_det_eq_one_of_mem_integralGL hκ,
      mul_one, toAdd_prod, normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ),
      toAdd_ofAdd]
  rw [← hord, ← coe_normalizedAbsCpowCharacter_apply_eq_zpow, coe_normalizedAbsCpowCharacter_apply,
    absDet_apply, distribHaarChar_eq_normalizedAbsoluteValue]
  norm_cast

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
