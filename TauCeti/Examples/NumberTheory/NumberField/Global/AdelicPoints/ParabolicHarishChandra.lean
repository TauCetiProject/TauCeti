/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.MaximalCompact
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Examples of the Harish-Chandra map along a parabolic subgroup

The map `H₀ : GL₂(𝔸_ℚ) → a₀` along the upper triangular subgroup, for the standard maximal compact
subgroup `O(2) × ∏_p GL₂(ℤ_p)`. An element of `a₀` is recorded by its pairings with the two diagonal
characters; its simple-root coordinate is their difference.

* `H₀(diag(a, d)) = (log ‖a‖, log ‖d‖)`, and `H₀` is continuous.
* If `y > 0` at the real place and `1` at the finite places, `H₀(diag(y, 1)) = (log y, 0)`, with
  simple-root coordinate `log y`.
* The permutation matrix `w` of the transposition has `H₀(w) = 0`.
* `H₀(w diag(2, 1))`, with `2` at the real place, has simple-root coordinate `-log 2`. If `H₀` were
  additive on `GL₂(𝔸_ℚ)`, this coordinate would be `log 2`. So `H₀` is not a homomorphism.

## Main declarations

* `TauCeti.ParabolicHarishChandra.borelHeight`: the map `H₀`.
* `TauCeti.ParabolicHarishChandra.borelHeight_diag_zero`,
  `TauCeti.ParabolicHarishChandra.borelHeight_diag_one`: its value at `diag(a, d)`.
* `TauCeti.ParabolicHarishChandra.borelHeight_weyl`: `H₀(w) = 0`.
* `TauCeti.ParabolicHarishChandra.simpleRoot_borelHeight_weyl_mul_diag_realIdele`: the value
  `-log y` at `w diag(y, 1)`, with `simpleRoot_borelHeight_weyl_mul_diag_realIdele_two` for `y = 2`.
* `TauCeti.ParabolicHarishChandra.not_forall_borelHeight_mul`: `H₀` is not additive.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 24.
-/

public section

noncomputable section

open NumberField
open scoped NNReal

namespace TauCeti.ParabolicHarishChandra

open AdelicPoints GlobalNumberFields GeneralLinear

/-- The adelic points of `GL₂` over `ℚ`. -/
abbrev AdelicGL2 : Type := AdelicPoints (𝓞 ℚ) ℚ (GeneralLinear.coordinateHopfAlgebra ℚ 2)

/-- The map `H₀` of `GL₂` over `ℚ`, for the upper triangular subgroup and the standard maximal
compact subgroup. -/
abbrev borelHeight : AdelicGL2 → RealCharacterSpace ℚ (UpperTriangular.coordinateHopfAlgebra ℚ 2) :=
  parabolicHarishChandra (UpperTriangular.coordinateMap ℚ 2).hom
    (generalLinearMaxCompact (𝓞 ℚ) ℚ 2)

/-- The adelic matrix `diag(a, d)`. -/
abbrev diag (a d : IdeleGroup (𝓞 ℚ) ℚ) : AdelicGL2 :=
  (GeneralLinear.pointsMulEquiv 2).symm (Matrix.GeneralLinearGroup.diagonal ![a, d])

/-- The adelic permutation matrix of the transposition. -/
abbrev weyl : AdelicGL2 := (GeneralLinear.pointsMulEquiv 2).symm (permutationGL (Equiv.swap 0 1))

/-- The simple root `diag(a, d) ↦ a / d`, as a character of the upper triangular subgroup. -/
abbrev simpleRoot : GroupLike ℚ (UpperTriangular.coordinateHopfAlgebra ℚ 2) :=
  UpperTriangular.diagonalGroupLike ℚ 2 0 * (UpperTriangular.diagonalGroupLike ℚ 2 1)⁻¹

/-- `H₀` is continuous. -/
theorem continuous_borelHeight : Continuous borelHeight := by
  rw [borelHeight]
  exact continuous_parabolicHarishChandra
    (range_mapDomain_upperTriangular_mul_generalLinearMaxCompact_eq_univ (𝓞 ℚ) ℚ 2)
    (weightParabolicCoordinateMap_surjective ℚ _)
    (isCompact_generalLinearMaxCompact (𝓞 ℚ) ℚ 2)

private theorem borelHeight_diag_mul_of_mem (a d : IdeleGroup (𝓞 ℚ) ℚ) {c : AdelicGL2}
    (hc : c ∈ generalLinearMaxCompact (𝓞 ℚ) ℚ 2) (i : Fin 2) :
    borelHeight (diag a d * c) (UpperTriangular.diagonalGroupLike ℚ 2 i) =
      Real.log (ideleNorm (![a, d] i) : ℝ≥0) := by
  have h := parabolicHarishChandra_upperTriangular_diagonalGroupLike
    (isCompact_generalLinearMaxCompact (𝓞 ℚ) ℚ 2)
    (UpperTriangularGroup.diagonalHom ![a, d]) hc i
  rw [borelHeight, diag]
  rwa [UpperTriangularGroup.diag_diagonalHom, UpperTriangularGroup.coe_diagonalHom] at h

/-- The first coordinate of `H₀(diag(a, d))` is `log ‖a‖`. -/
theorem borelHeight_diag_zero (a d : IdeleGroup (𝓞 ℚ) ℚ) :
    borelHeight (diag a d) (UpperTriangular.diagonalGroupLike ℚ 2 0) =
      Real.log (ideleNorm a : ℝ≥0) := by
  simpa using borelHeight_diag_mul_of_mem a d (one_mem _) 0

/-- The second coordinate of `H₀(diag(a, d))` is `log ‖d‖`. -/
theorem borelHeight_diag_one (a d : IdeleGroup (𝓞 ℚ) ℚ) :
    borelHeight (diag a d) (UpperTriangular.diagonalGroupLike ℚ 2 1) =
      Real.log (ideleNorm d : ℝ≥0) := by
  simpa using borelHeight_diag_mul_of_mem a d (one_mem _) 1

/-- The simple-root coordinate of `H₀(diag(a, d))` is `log ‖a‖ - log ‖d‖`. -/
theorem simpleRoot_borelHeight_diag (a d : IdeleGroup (𝓞 ℚ) ℚ) :
    borelHeight (diag a d) simpleRoot =
      Real.log (ideleNorm a : ℝ≥0) - Real.log (ideleNorm d : ℝ≥0) := by
  rw [simpleRoot, RealCharacterSpace.apply_mul, RealCharacterSpace.apply_inv,
    borelHeight_diag_zero, borelHeight_diag_one, sub_eq_add_neg]

/-- The idele with the real number `y > 0` at the real place and `1` at the finite places. -/
abbrev realIdele (y : ℝ≥0ˣ) : IdeleGroup (𝓞 ℚ) ℚ := ideleNormSection ℚ Rat.infinitePlace y

/-- The simple-root coordinate of `H₀(diag(y, 1))` is `log y`. -/
theorem simpleRoot_borelHeight_diag_realIdele (y : ℝ≥0ˣ) :
    borelHeight (diag (realIdele y) 1) simpleRoot = Real.log (y : ℝ≥0) := by
  rw [simpleRoot_borelHeight_diag, ideleNorm_ideleNormSection, map_one, Units.val_one,
    NNReal.coe_one, Real.log_one, sub_zero]

/-- The two coordinates of `H₀(diag(y, 1))` are `log y` and `0`. -/
theorem borelHeight_diag_realIdele (y : ℝ≥0ˣ) :
    borelHeight (diag (realIdele y) 1) (UpperTriangular.diagonalGroupLike ℚ 2 0) =
        Real.log (y : ℝ≥0) ∧
      borelHeight (diag (realIdele y) 1) (UpperTriangular.diagonalGroupLike ℚ 2 1) = 0 := by
  rw [borelHeight_diag_zero, borelHeight_diag_one, ideleNorm_ideleNormSection, map_one,
    Units.val_one, NNReal.coe_one, Real.log_one]
  exact ⟨rfl, rfl⟩

/-- The permutation matrix `w` has height `0`. -/
theorem borelHeight_weyl : borelHeight weyl = 0 := by
  rw [borelHeight]
  exact parabolicHarishChandra_eq_zero_of_mem (weightParabolicCoordinateMap_surjective ℚ _)
    (isCompact_generalLinearMaxCompact (𝓞 ℚ) ℚ 2)
    (pointsMulEquiv_symm_permutationGL_mem_generalLinearMaxCompact _)

private theorem weyl_mul_diag (a d : IdeleGroup (𝓞 ℚ) ℚ) : weyl * diag a d = diag d a * weyl := by
  rw [weyl, diag, diag, ← map_mul, ← map_mul, permutationGL_mul_diagGL]
  congr 3
  funext i
  fin_cases i <;> simp

/-- The simple-root coordinate of `H₀(w diag(y, 1))` is `-log y`. -/
theorem simpleRoot_borelHeight_weyl_mul_diag_realIdele (y : ℝ≥0ˣ) :
    borelHeight (weyl * diag (realIdele y) 1) simpleRoot = -Real.log (y : ℝ≥0) := by
  have h : borelHeight (diag 1 (realIdele y) * weyl) = borelHeight (diag 1 (realIdele y)) := by
    rw [borelHeight, parabolicHarishChandra_mul_of_mem _
      (pointsMulEquiv_symm_permutationGL_mem_generalLinearMaxCompact _)]
  rw [weyl_mul_diag, h, simpleRoot_borelHeight_diag]
  simp

/-- The simple-root coordinate of `H₀(w diag(2, 1))`, with `2` at the real place, is `-log 2`. -/
theorem simpleRoot_borelHeight_weyl_mul_diag_realIdele_two :
    borelHeight (weyl * diag (realIdele (Units.mk0 2 two_ne_zero)) 1) simpleRoot =
      -Real.log 2 := by
  simpa using simpleRoot_borelHeight_weyl_mul_diag_realIdele (Units.mk0 2 two_ne_zero)

/-- `H₀` is not additive on `GL₂(𝔸_ℚ)`. -/
theorem not_forall_borelHeight_mul :
    ¬ ∀ x y : AdelicGL2, borelHeight (x * y) = borelHeight x + borelHeight y := by
  intro h
  have h2 := simpleRoot_borelHeight_weyl_mul_diag_realIdele_two
  rw [h, borelHeight_weyl, zero_add, simpleRoot_borelHeight_diag_realIdele, Units.val_mk0,
    NNReal.coe_ofNat] at h2
  linarith [Real.log_pos one_lt_two]

end TauCeti.ParabolicHarishChandra
