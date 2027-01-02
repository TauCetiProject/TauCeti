/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.LocalField.Haar.Character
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
* `Matrix.GeneralLinearGroup.absDet_eq_one_of_mem_upperUnitriangularGroup_mul_integralGL`:
  `|det g| = 1` for `g ∈ N GL_ι(𝒪[F])`, where `N` is the group of upper unitriangular matrices.
* `Matrix.GeneralLinearGroup.continuous_absDet_cpow`: `g ↦ |det g| ^ s` is continuous.
* `Matrix.GeneralLinearGroup.absDet_diagonal_zpow_cpow`: the powers of `|det diag(π ^ aᵢ)|`.
-/

public section

open HeckeRing.GLn MeasureTheory TauCeti ValuativeRel
open scoped NNReal Pointwise

namespace Matrix.GeneralLinearGroup

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The determinant of a matrix in `GL_ι(𝒪[F])` has absolute value `1`. -/
theorem absDet_eq_one_of_mem_integralGL {k : GL ι F} (hk : k ∈ integralGL 𝒪[F] F ι) :
    absDet k = 1 := by
  obtain ⟨k, rfl⟩ := hk
  rw [absDet_apply, GeneralLinearGroup.map_det, Algebra.algebraMap_ofSubring]
  exact Units.distribHaarChar_map_subtype_eq_one _

/-- The determinant of a product of an upper unitriangular matrix and a matrix in `GL_ι(𝒪[F])` has
absolute value `1`. -/
theorem absDet_eq_one_of_mem_upperUnitriangularGroup_mul_integralGL {ι : Type*}
    [Fintype ι] [LinearOrder ι] {g : GL ι F}
    (hg : g ∈ (upperUnitriangularGroup ι F : Set (GL ι F)) * integralGL 𝒪[F] F ι) :
    absDet g = 1 := by
  obtain ⟨u, hu, k, hk, rfl⟩ := hg
  rw [map_mul, absDet_eq_one_of_mem_integralGL hk, mul_one]
  exact absDet_coe_upperUnitriangularGroup ⟨u, hu⟩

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

end Matrix.GeneralLinearGroup
