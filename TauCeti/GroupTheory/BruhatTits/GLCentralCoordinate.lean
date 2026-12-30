/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.Uniformizer

/-!
# The central determinant coordinate of `GL_n`

Over a nonarchimedean local field, the determinant pairs with a constant diagonal vector by
summing its entries. In positive rank this determines the common entry from minus the normalized
valuation of the determinant.

## Main results

* `Matrix.GeneralLinearGroup.centralDetCoordinate` is the quotient for a finite index type.
  It represents the common entry in positive rank.
  Its formula in terms of normalized valuation is `centralDetCoordinate_apply`.
* Under the same hypotheses, `centralDetCoordinate_mul`, `centralDetCoordinate_one` and
  `centralDetCoordinate_inv` give the group laws. In positive rank `centralDetCoordinate_det`
  gives the pairing.
* Under the same hypotheses, `centralDetCoordinate_diagonal`, `centralDetCoordinate_scalar` and
  `centralDetCoordinate_mulSingle` evaluate the quotient on diagonal matrices of units.
  The scalar formula requires positive rank.
  `centralDetCoordinate_transvectionUnit` gives zero for distinct indices.
* For an empty index type, `neg_normalizedValuation_det_of_isEmpty` gives the pairing directly.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local II*, 1984, §4.2.14–4.2.16,
  pp. 93–95.
* `Matrix.GeneralLinearGroup.kottwitzHom` gives the integral order of the determinant.
* OpenAI Codex assisted with the formalization.
-/

public section

open TauCeti ValuativeRel IsNonarchimedeanLocalField

namespace Matrix.GeneralLinearGroup

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The negative of the Kottwitz homomorphism divided by the rank. In positive rank this is
the common diagonal entry. At rank zero the quotient is zero by convention. -/
noncomputable def centralDetCoordinate (g : GL ι K) : ℝ :=
  -((kottwitzHom (valuation K).discreteNormalization g).toAdd : ℝ) / Fintype.card ι

/-- The quotient is minus the normalized valuation of the determinant divided by the rank. -/
theorem centralDetCoordinate_apply (g : GL ι K) :
    centralDetCoordinate g =
      -((normalizedValuation K (det g)).toAdd : ℝ) / Fintype.card ι := by
  rw [centralDetCoordinate, toAdd_kottwitzHom_apply, toAdd_normalizedValuation_eq_ord,
    val_det_apply]

/-- The quotient adds under multiplication. -/
theorem centralDetCoordinate_mul (g h : GL ι K) :
    centralDetCoordinate (g * h) = centralDetCoordinate g + centralDetCoordinate h := by
  simp [centralDetCoordinate_apply, add_div, add_comm]

/-- The quotient is zero at the identity. -/
@[simp]
theorem centralDetCoordinate_one : centralDetCoordinate (1 : GL ι K) = 0 := by
  simp [centralDetCoordinate_apply]

/-- Inverting a matrix negates the quotient. -/
@[simp]
theorem centralDetCoordinate_inv (g : GL ι K) :
    centralDetCoordinate g⁻¹ = -centralDetCoordinate g := by
  simp [centralDetCoordinate_apply, neg_div]

variable [Nonempty ι] in
/-- In positive rank the determinant pairing multiplies the common entry by the rank. -/
theorem centralDetCoordinate_det (g : GL ι K) :
    (Fintype.card ι : ℝ) * centralDetCoordinate g =
      -((normalizedValuation K (det g)).toAdd : ℝ) := by
  rw [centralDetCoordinate_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- For a diagonal matrix, divide minus the sum of the entry valuations by the rank. -/
theorem centralDetCoordinate_diagonal (u : ι → Kˣ) :
    centralDetCoordinate (GeneralLinearGroup.diagonal u) =
      -(∑ i, ((normalizedValuation K (u i)).toAdd : ℝ)) / Fintype.card ι := by
  rw [centralDetCoordinate_apply, det_diagGL, map_prod, toAdd_prod, Int.cast_sum]

variable [Nonempty ι] in
/-- In positive rank a scalar matrix has common entry minus the valuation of its scalar. -/
theorem centralDetCoordinate_scalar (u : Kˣ) :
    centralDetCoordinate (scalar ι u) = -((normalizedValuation K u).toAdd : ℝ) := by
  simp only [centralDetCoordinate_apply, det_scalar, map_pow, toAdd_pow, nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast]
  rw [← mul_neg, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- For one diagonal entry `u` and all others one, the quotient is minus the valuation of `u`
divided by the rank. -/
theorem centralDetCoordinate_mulSingle (i : ι) (u : Kˣ) :
    centralDetCoordinate (GeneralLinearGroup.diagonal (Pi.mulSingle i u)) =
      -((normalizedValuation K u).toAdd : ℝ) / Fintype.card ι := by
  rw [centralDetCoordinate_apply, det_diagGL_mulSingle]

/-- The quotient vanishes on a transvection at distinct indices. -/
@[simp]
theorem centralDetCoordinate_transvectionUnit {i j : ι} (hij : i ≠ j) (x : K) :
    centralDetCoordinate (transvectionUnit hij x) = 0 := by
  simp [centralDetCoordinate_apply, det_transvectionUnit]

/-- In rank zero the determinant pairing vanishes. -/
theorem neg_normalizedValuation_det_of_isEmpty [IsEmpty ι] (g : GL ι K) :
    -((normalizedValuation K (det g)).toAdd : ℝ) = 0 := by
  have hd : det g = 1 := Units.ext (by rw [val_det_apply, Matrix.det_isEmpty, Units.val_one])
  simp [hd]

example [Nonempty ι] (π : Kˣ) (hπ : IsUniformizer K π) :
    centralDetCoordinate (scalar ι π) = -1 := by
  rw [centralDetCoordinate_scalar, (isUniformizer_def π).mp hπ, toAdd_ofAdd, Int.cast_one]

example (π : Kˣ) (hπ : IsUniformizer K π) :
    centralDetCoordinate (GeneralLinearGroup.diagonal (Pi.mulSingle (0 : Fin 2) π)) =
      -(1 : ℝ) / 2 := by
  simp [centralDetCoordinate_mulSingle, (isUniformizer_def π).mp hπ]

example (u : 𝒪[K]ˣ) :
    centralDetCoordinate (scalar (Fin 1) (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u)) =
      0 := by
  simp [centralDetCoordinate_scalar, normalizedValuation_integerUnits]

example (x : K) :
    centralDetCoordinate (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) x) = 0 :=
  centralDetCoordinate_transvectionUnit _ x

end Matrix.GeneralLinearGroup
