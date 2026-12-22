/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Topology.Algebra.Star.SkewAdjoint

/-!
# The floor modulus

Consider the split form with `ϱ` hyperbolic pairs and a middle block indexed by `κ ⊕ Unit`, over a
locally compact ring `A`. The **floor modulus** of a unit `g` of `A` on floor `l` is
`|g|^{r + 1/2}`, where `|g|` is the factor by which multiplication by `g` scales Haar measure on `A`
and `r = #κ + 1 + 2 (ϱ - (l + 1))` is the number of basis vectors of floor above `l`.

The Heisenberg group of floor `l` has as parameters a vector `v` of floor above `l`, with `r`
entries in `A`, and a skew element `β` of `A`. For a self-adjoint unit `g` the map
`(v, β) ↦ (g v, g β)` scales the measure of these parameters by the floor modulus: each entry of `v`
contributes `|g|`, and the skew element contributes `|g|^{1/2}`.

## Main definitions

* `TauCeti.floorModulus`: the floor modulus, a homomorphism from the units to `ℝ≥0`.

## Main results

* `TauCeti.HermitianPlace.map_smul_volume_prod_ν`: the floor modulus as a scaling factor.

## Attribution

The floor modulus is adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0, descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/Levels.lean`, declaration `New.Floors.PlaceData.floorModulus`. There it
belongs to a place datum, whose level is the default for the unit, and takes values in `ℝ≥0∞`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace TauCeti

section Units

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A]

/-- The **floor modulus** `|g|^{r + 1/2}` of a unit `g` on floor `l`, for `ϱ` hyperbolic pairs and a
middle block indexed by `κ ⊕ Unit`. Here `|g|` is the modulus `distribHaarChar A g`, and
`r = #κ + 1 + 2 (ϱ - (l + 1))` is, for `l < ϱ`, the number of basis vectors of floor above `l`. -/
noncomputable def floorModulus (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) : Aˣ →* ℝ≥0 where
  toFun g := distribHaarChar A g ^ (((Fintype.card κ + 1 + 2 * (ϱ - (l + 1)) : ℕ) : ℝ) + 1 / 2)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, NNReal.mul_rpow]

theorem floorModulus_apply (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) (g : Aˣ) :
    floorModulus ϱ κ l g =
      distribHaarChar A g ^ (((Fintype.card κ + 1 + 2 * (ϱ - (l + 1)) : ℕ) : ℝ) + 1 / 2) := (rfl)

@[simp]
theorem floorModulus_pos (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) (g : Aˣ) :
    0 < floorModulus ϱ κ l g :=
  NNReal.rpow_pos distribHaarChar_pos

end Units

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ]

/-- **The floor modulus as a scaling factor.** For a floor `a < ϱ` and a self-adjoint unit `u`, the
map `(v, β) ↦ (u v, u β)` on the parameters of the Heisenberg group of floor `a`, the vectors `v` of
floor above `a` and the skew elements `β`, carries their measure to `(floorModulus ϱ κ a u)⁻¹` times
itself. -/
theorem HermitianPlace.map_smul_volume_prod_ν [ContinuousStar A] [T2Space A]
    [SecondCountableTopology A] [BorelSpace A] (P : HermitianPlace A) (a : Fin ϱ) {u : Aˣ}
    (hu : IsSelfAdjoint (u : A)) :
    ((volume : Measure ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A)).prod P.ν).map
        (Prod.map (u • ·) hu.mulSkewAdjoint) =
      (floorModulus ϱ κ a u)⁻¹ • (volume : Measure _).prod P.ν := by
  classical
  have := P.isAddHaarMeasure_volume
  have := P.sigmaFinite_volume
  have h_card : Fintype.card {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} =
      Fintype.card κ + 1 + 2 * (ϱ - (a + 1)) := by
    rw [card_subtype_le_splitFloor a.is_lt]
    simp
  -- on the vectors, multiplication by `u` is the matrix `u • 1`, of determinant `u ^ r`
  have h_vec : (volume : Measure ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A)).map
      (u • ·) = (distribHaarChar A u ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))))⁻¹ • volume := by
    have h := P.map_mulVec_volume
      ((u : A) • (1 : Matrix {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} _ A))
      (u ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))) (by
        rw [det_smul, det_one, mul_one, h_card, Units.val_pow_eq_pow_val])
    rw [map_pow] at h
    rw [← h]
    congr 1
    ext v : 1
    simp [smul_mulVec, Units.smul_def]
  have h_mod : ((distribHaarChar A u ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))))⁻¹ *
      distribHaarChar A u ^ (-(1 / 2 : ℝ)) : ℝ≥0) = (floorModulus ϱ κ a u)⁻¹ := by
    rw [floorModulus_apply, NNReal.rpow_add distribHaarChar_pos.ne', NNReal.rpow_natCast,
      NNReal.rpow_neg, mul_inv]
  have h_skew : P.ν.map hu.mulSkewAdjoint = distribHaarChar A u ^ (-(1 / 2 : ℝ)) • P.ν := by
    rw [P.map_mul_ν u hu, ENNReal.smul_def,
      ENNReal.coe_rpow_of_ne_zero distribHaarChar_pos.ne']
  rw [← Measure.map_prod_map _ _ (measurable_const_smul u) hu.measurable_mulSkewAdjoint, h_vec,
    h_skew, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, h_mod]

end TauCeti
