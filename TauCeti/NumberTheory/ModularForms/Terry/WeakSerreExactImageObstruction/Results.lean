/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeakSerreExactImageObstruction.Core
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.RingTheory.HahnSeries.Inverse

/-!
# Exact full-space consequences for the level-one Serre derivative

This file packages the coordinate calculations into kernel, image, cokernel, and inverse results.
-/

public section

open Polynomial UpperHalfPlane
open Complex Real
open Derivative
open scoped Manifold ModularForm

namespace TauCeti.ModularForm.WeakSerre

noncomputable section

/-- Polynomial coordinates at weight `k + 12c`, obtained from coordinates at weight `k`. -/
@[expose] noncomputable def shiftedCoordinateLinearEquiv (k c : ℤ)
    (e : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ k) : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 12 * c) :=
  e.trans (mulDiscriminantZPowLinearEquiv k c)

/-- Target coordinates with their weight normalized to `(k + 12c) + 2`. -/
@[expose] noncomputable def shiftedTargetLinearEquiv (k c : ℤ)
    (e : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2)) :
    ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ ((k + 12 * c) + 2) :=
  (shiftedCoordinateLinearEquiv (k + 2) c e).trans
    (LinearEquiv.ofEq _ _ (congrArg (weakFormCarrier ⊤) (by ring)))

theorem serreDerivative_shiftedCoordinate (k c : ℤ)
    (source : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ k)
    (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2)) (op : ℂ[X] → ℂ[X])
    (h : ∀ P, serreDerivativeLinearMap k (source P) = target (op P)) (P : ℂ[X]) :
    serreDerivativeLinearMap (k + 12 * c) (shiftedCoordinateLinearEquiv k c source P) =
      shiftedTargetLinearEquiv k c target (op P) := by
  apply Subtype.ext
  rw [serreDerivativeLinearMap_apply]
  change serreDerivative ((k + 12 * c : ℤ) : ℂ)
      (mulDiscriminantZPowLinearEquiv k c (source P)) = _
  rw [serreDerivative_mulDiscriminantZPow]
  rw [h]
  rw [shiftedTargetLinearEquiv, LinearEquiv.trans_apply,
    shiftedCoordinateLinearEquiv, LinearEquiv.trans_apply]
  change _ = (LinearEquiv.ofEq _ _ _
    (mulDiscriminantZPowLinearEquiv (k + 2) c (target (op P)))).val
  rw [LinearEquiv.coe_ofEq_apply, mulDiscriminantZPowLinearEquiv_apply]

theorem laurentQExpansion_coeff_serreDerivative_shiftedCoordinate (k c : ℤ)
    (source : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ k)
    (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2)) (op : ℂ[X] → ℂ[X])
    (h : ∀ P, serreDerivativeLinearMap k (source P) = target (op P))
    (P : ℂ[X]) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1
      (serreDerivativeLinearMap (k + 12 * c)
        (shiftedCoordinateLinearEquiv k c source P)).val).coeff n =
    (UpperHalfPlane.laurentQExpansion 1
      (shiftedTargetLinearEquiv k c target (op P)).val).coeff n := by
  exact congrArg (fun f : weakFormCarrier ⊤ ((k + 12 * c) + 2) ↦
    (UpperHalfPlane.laurentQExpansion 1 f.val).coeff n)
      (serreDerivative_shiftedCoordinate k c source target op h P)

/-- Coordinates on weight twelve obtained by multiplying a polynomial in `j` by `Δ`. -/
@[expose] noncomputable def residueTwelveLinearEquiv : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ 12 :=
  polynomialInJLinearEquiv.trans (mulDiscriminantZPowLinearEquiv 0 1)

@[simp]
theorem residueTwelveLinearEquiv_apply (P : ℂ[X]) :
    residueTwelveLinearEquiv P = fun τ ↦
      P.eval (TauCeti.ModularForm.j τ) * ModularForm.discriminant τ := by
  rw [residueTwelveLinearEquiv, LinearEquiv.trans_apply,
    mulDiscriminantZPowLinearEquiv_apply, polynomialInJLinearEquiv_apply]
  norm_num only [zpow_one]
  rfl

theorem serreDerivative_shiftedZero (c : ℤ) (P : ℂ[X]) :
    serreDerivativeLinearMap (0 + 12 * c)
        (shiftedCoordinateLinearEquiv 0 c polynomialInJLinearEquiv P) =
      shiftedTargetLinearEquiv 0 c residueTwoLinearEquiv (operatorZero P) :=
  serreDerivative_shiftedCoordinate 0 c polynomialInJLinearEquiv residueTwoLinearEquiv
    operatorZero serreDerivative_residueZero P

theorem serreDerivative_shiftedTwo (c : ℤ) (P : ℂ[X]) :
    serreDerivativeLinearMap (2 + 12 * c)
        (shiftedCoordinateLinearEquiv 2 c residueTwoLinearEquiv P) =
      shiftedTargetLinearEquiv 2 c residueFourLinearEquiv (operatorTwo P) :=
  serreDerivative_shiftedCoordinate 2 c residueTwoLinearEquiv residueFourLinearEquiv
    operatorTwo serreDerivative_residueTwo P

theorem serreDerivative_shiftedFour (c : ℤ) (P : ℂ[X]) :
    serreDerivativeLinearMap (4 + 12 * c)
        (shiftedCoordinateLinearEquiv 4 c residueFourLinearEquiv P) =
      shiftedTargetLinearEquiv 4 c residueSixLinearEquiv (operatorFour P) :=
  serreDerivative_shiftedCoordinate 4 c residueFourLinearEquiv residueSixLinearEquiv
    operatorFour serreDerivative_residueFour P

theorem serreDerivative_shiftedSix (c : ℤ) (P : ℂ[X]) :
    serreDerivativeLinearMap (6 + 12 * c)
        (shiftedCoordinateLinearEquiv 6 c residueSixLinearEquiv P) =
      shiftedTargetLinearEquiv 6 c residueEightLinearEquiv (operatorSix P) :=
  serreDerivative_shiftedCoordinate 6 c residueSixLinearEquiv residueEightLinearEquiv
    operatorSix serreDerivative_residueSix P

theorem serreDerivative_shiftedEight (c : ℤ) (P : ℂ[X]) :
    serreDerivativeLinearMap (8 + 12 * c)
        (shiftedCoordinateLinearEquiv 8 c residueEightLinearEquiv P) =
      shiftedTargetLinearEquiv 8 c residueTenLinearEquiv (operatorEight P) :=
  serreDerivative_shiftedCoordinate 8 c residueEightLinearEquiv residueTenLinearEquiv
    operatorEight serreDerivative_residueEight P

theorem serreDerivative_shiftedTen (c : ℤ) (P : ℂ[X]) :
    serreDerivativeLinearMap (10 + 12 * c)
        (shiftedCoordinateLinearEquiv 10 c residueTenLinearEquiv P) =
      shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv (operatorTen P) := by
  apply serreDerivative_shiftedCoordinate 10 c residueTenLinearEquiv
    residueTwelveLinearEquiv operatorTen _ P
  intro Q
  rw [serreDerivative_residueTen]
  rfl

/-- Transport a polynomial obstruction functional to the actual shifted target space. -/
def shiftedObstruction (k c : ℤ) (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2))
    (ell : ℂ[X] →ₗ[ℂ] ℂ) : weakFormCarrier ⊤ ((k + 12 * c) + 2) →ₗ[ℂ] ℂ :=
  ell.comp (shiftedTargetLinearEquiv k c target).symm.toLinearMap

@[simp]
theorem shiftedObstruction_apply_coordinate (k c : ℤ)
    (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2)) (ell : ℂ[X] →ₗ[ℂ] ℂ) (P : ℂ[X]) :
    shiftedObstruction k c target ell (shiftedTargetLinearEquiv k c target P) = ell P := by
  change ell ((shiftedTargetLinearEquiv k c target).symm
    (shiftedTargetLinearEquiv k c target P)) = ell P
  rw [(shiftedTargetLinearEquiv k c target).symm_apply_apply]

theorem mem_range_shifted_iff (k c : ℤ)
    (source : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ k)
    (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2)) (op : ℂ[X] → ℂ[X])
    (ell : ℂ[X] →ₗ[ℂ] ℂ)
    (hcoord : ∀ P, serreDerivativeLinearMap k (source P) = target (op P))
    (hex : ∀ Q, (∃ P, op P = Q) ↔ ell Q = 0)
    (f : weakFormCarrier ⊤ ((k + 12 * c) + 2)) :
    f ∈ LinearMap.range (serreDerivativeLinearMap (k + 12 * c)) ↔
      shiftedObstruction k c target ell f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨P, rfl⟩ := (shiftedCoordinateLinearEquiv k c source).surjective g
    rw [serreDerivative_shiftedCoordinate k c source target op hcoord]
    change ell ((shiftedTargetLinearEquiv k c target).symm
      (shiftedTargetLinearEquiv k c target (op P))) = 0
    rw [(shiftedTargetLinearEquiv k c target).symm_apply_apply]
    exact (hex (op P)).1 ⟨P, rfl⟩
  · intro hf
    let Q := (shiftedTargetLinearEquiv k c target).symm f
    have hQ : ell Q = 0 := by
      simpa [shiftedObstruction, Q] using hf
    obtain ⟨P, hP⟩ := (hex Q).2 hQ
    refine ⟨shiftedCoordinateLinearEquiv k c source P, ?_⟩
    rw [serreDerivative_shiftedCoordinate k c source target op hcoord, hP]
    exact (shiftedTargetLinearEquiv k c target).apply_symm_apply f

theorem serreDerivative_shifted_injective (k c : ℤ)
    (source : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ k)
    (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2)) (op : ℂ[X] → ℂ[X])
    (hcoord : ∀ P, serreDerivativeLinearMap k (source P) = target (op P))
    (hop : Function.Injective op) :
    Function.Injective (serreDerivativeLinearMap (k + 12 * c)) := by
  intro f g hfg
  obtain ⟨P, rfl⟩ := (shiftedCoordinateLinearEquiv k c source).surjective f
  obtain ⟨Q, rfl⟩ := (shiftedCoordinateLinearEquiv k c source).surjective g
  apply congrArg (shiftedCoordinateLinearEquiv k c source)
  apply hop
  apply (shiftedTargetLinearEquiv k c target).injective
  simpa only [serreDerivative_shiftedCoordinate k c source target op hcoord] using hfg

theorem serreDerivative_shifted_surjective (k c : ℤ)
    (source : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ k)
    (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2)) (op : ℂ[X] → ℂ[X])
    (hcoord : ∀ P, serreDerivativeLinearMap k (source P) = target (op P))
    (hop : Function.Surjective op) :
    Function.Surjective (serreDerivativeLinearMap (k + 12 * c)) := by
  intro f
  let Q := (shiftedTargetLinearEquiv k c target).symm f
  obtain ⟨P, hP⟩ := hop Q
  refine ⟨shiftedCoordinateLinearEquiv k c source P, ?_⟩
  rw [serreDerivative_shiftedCoordinate k c source target op hcoord, hP]
  exact (shiftedTargetLinearEquiv k c target).apply_symm_apply f

/-- Transport an explicit polynomial preimage through the shifted weak-form coordinates. -/
noncomputable def serreDerivativeShiftedPreimage (k c : ℤ)
    (source : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ k)
    (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2))
    (preimage : ℂ[X] → ℂ[X]) (f : weakFormCarrier ⊤ ((k + 12 * c) + 2)) :
    weakFormCarrier ⊤ (k + 12 * c) :=
  shiftedCoordinateLinearEquiv k c source
    (preimage ((shiftedTargetLinearEquiv k c target).symm f))

theorem serreDerivativeShifted_preimage (k c : ℤ)
    (source : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ k)
    (target : ℂ[X] ≃ₗ[ℂ] weakFormCarrier ⊤ (k + 2)) (op : ℂ[X] → ℂ[X])
    (hcoord : ∀ P, serreDerivativeLinearMap k (source P) = target (op P))
    (preimage : ℂ[X] → ℂ[X]) (hpreimage : ∀ Q, op (preimage Q) = Q)
    (f : weakFormCarrier ⊤ ((k + 12 * c) + 2)) :
    serreDerivativeLinearMap (k + 12 * c)
      (serreDerivativeShiftedPreimage k c source target preimage f) = f := by
  rw [serreDerivativeShiftedPreimage,
    serreDerivative_shiftedCoordinate k c source target op hcoord, hpreimage]
  exact (shiftedTargetLinearEquiv k c target).apply_symm_apply f

/-- The explicit finite triangular preimage in weights congruent to four modulo twelve. -/
noncomputable def serreDerivativeShiftedFourPreimage (c : ℤ) :=
  serreDerivativeShiftedPreimage 4 c residueFourLinearEquiv residueSixLinearEquiv
    operatorFourPreimage

@[simp] theorem serreDerivativeShiftedFour_preimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((4 + 12 * c) + 2)) :
    serreDerivativeLinearMap (4 + 12 * c) (serreDerivativeShiftedFourPreimage c f) = f :=
  serreDerivativeShifted_preimage 4 c residueFourLinearEquiv residueSixLinearEquiv
    operatorFour serreDerivative_residueFour operatorFourPreimage operatorFour_preimage f

/-- The explicit finite triangular preimage in weights congruent to six modulo twelve. -/
noncomputable def serreDerivativeShiftedSixPreimage (c : ℤ) :=
  serreDerivativeShiftedPreimage 6 c residueSixLinearEquiv residueEightLinearEquiv
    operatorSixPreimage

@[simp] theorem serreDerivativeShiftedSix_preimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((6 + 12 * c) + 2)) :
    serreDerivativeLinearMap (6 + 12 * c) (serreDerivativeShiftedSixPreimage c f) = f :=
  serreDerivativeShifted_preimage 6 c residueSixLinearEquiv residueEightLinearEquiv
    operatorSix serreDerivative_residueSix operatorSixPreimage operatorSix_preimage f

/-- The explicit finite triangular preimage in weights congruent to eight modulo twelve. -/
noncomputable def serreDerivativeShiftedEightPreimage (c : ℤ) :=
  serreDerivativeShiftedPreimage 8 c residueEightLinearEquiv residueTenLinearEquiv
    operatorEightPreimage

@[simp] theorem serreDerivativeShiftedEight_preimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((8 + 12 * c) + 2)) :
    serreDerivativeLinearMap (8 + 12 * c) (serreDerivativeShiftedEightPreimage c f) = f :=
  serreDerivativeShifted_preimage 8 c residueEightLinearEquiv residueTenLinearEquiv
    operatorEight serreDerivative_residueEight operatorEightPreimage operatorEight_preimage f

theorem serreDerivative_shiftedFour_bijective (c : ℤ) :
    Function.Bijective (serreDerivativeLinearMap (4 + 12 * c)) :=
  ⟨serreDerivative_shifted_injective 4 c residueFourLinearEquiv
      residueSixLinearEquiv operatorFour serreDerivative_residueFour
      operatorFour_injective,
    serreDerivative_shifted_surjective 4 c residueFourLinearEquiv
      residueSixLinearEquiv operatorFour serreDerivative_residueFour
      operatorFour_surjective⟩

theorem serreDerivative_shiftedSix_bijective (c : ℤ) :
    Function.Bijective (serreDerivativeLinearMap (6 + 12 * c)) :=
  ⟨serreDerivative_shifted_injective 6 c residueSixLinearEquiv
      residueEightLinearEquiv operatorSix serreDerivative_residueSix
      operatorSix_injective,
    serreDerivative_shifted_surjective 6 c residueSixLinearEquiv
      residueEightLinearEquiv operatorSix serreDerivative_residueSix
      operatorSix_surjective⟩

theorem serreDerivative_shiftedEight_bijective (c : ℤ) :
    Function.Bijective (serreDerivativeLinearMap (8 + 12 * c)) :=
  ⟨serreDerivative_shifted_injective 8 c residueEightLinearEquiv
      residueTenLinearEquiv operatorEight serreDerivative_residueEight
      operatorEight_injective,
    serreDerivative_shifted_surjective 8 c residueEightLinearEquiv
      residueTenLinearEquiv operatorEight serreDerivative_residueEight
      operatorEight_surjective⟩

/-- The Serre derivative equivalence in every weight congruent to four modulo twelve. -/
@[expose] noncomputable def serreDerivativeShiftedFourEquiv (c : ℤ) :
    weakFormCarrier ⊤ (4 + 12 * c) ≃ₗ[ℂ] weakFormCarrier ⊤ ((4 + 12 * c) + 2) :=
  LinearEquiv.ofBijective (serreDerivativeLinearMap (4 + 12 * c))
    (serreDerivative_shiftedFour_bijective c)

/-- The Serre derivative equivalence in every weight congruent to six modulo twelve. -/
@[expose] noncomputable def serreDerivativeShiftedSixEquiv (c : ℤ) :
    weakFormCarrier ⊤ (6 + 12 * c) ≃ₗ[ℂ] weakFormCarrier ⊤ ((6 + 12 * c) + 2) :=
  LinearEquiv.ofBijective (serreDerivativeLinearMap (6 + 12 * c))
    (serreDerivative_shiftedSix_bijective c)

/-- The Serre derivative equivalence in every weight congruent to eight modulo twelve. -/
@[expose] noncomputable def serreDerivativeShiftedEightEquiv (c : ℤ) :
    weakFormCarrier ⊤ (8 + 12 * c) ≃ₗ[ℂ] weakFormCarrier ⊤ ((8 + 12 * c) + 2) :=
  LinearEquiv.ofBijective (serreDerivativeLinearMap (8 + 12 * c))
    (serreDerivative_shiftedEight_bijective c)

@[simp] theorem serreDerivativeShiftedFourEquiv_apply (c : ℤ)
    (f : weakFormCarrier ⊤ (4 + 12 * c)) :
    serreDerivativeShiftedFourEquiv c f = serreDerivativeLinearMap (4 + 12 * c) f := rfl
@[simp] theorem serreDerivativeShiftedSixEquiv_apply (c : ℤ)
    (f : weakFormCarrier ⊤ (6 + 12 * c)) :
    serreDerivativeShiftedSixEquiv c f = serreDerivativeLinearMap (6 + 12 * c) f := rfl
@[simp] theorem serreDerivativeShiftedEightEquiv_apply (c : ℤ)
    (f : weakFormCarrier ⊤ (8 + 12 * c)) :
    serreDerivativeShiftedEightEquiv c f = serreDerivativeLinearMap (8 + 12 * c) f := rfl

theorem serreDerivative_shiftedTwo_injective (c : ℤ) :
    Function.Injective (serreDerivativeLinearMap (2 + 12 * c)) :=
  serreDerivative_shifted_injective 2 c residueTwoLinearEquiv residueFourLinearEquiv
    operatorTwo serreDerivative_residueTwo operatorTwo_injective

theorem serreDerivative_shiftedTen_injective (c : ℤ) :
    Function.Injective (serreDerivativeLinearMap (10 + 12 * c)) := by
  apply serreDerivative_shifted_injective 10 c residueTenLinearEquiv
    residueTwelveLinearEquiv operatorTen _ operatorTen_injective
  intro P
  rw [serreDerivative_residueTen]
  rfl

theorem serreDerivative_shiftedZero_surjective (c : ℤ) :
    Function.Surjective (serreDerivativeLinearMap (0 + 12 * c)) :=
  serreDerivative_shifted_surjective 0 c polynomialInJLinearEquiv residueTwoLinearEquiv
    operatorZero serreDerivative_residueZero
    (fun Q ↦ ⟨operatorZeroPreimage Q, operatorZero_preimage Q⟩)

theorem serreDerivative_shiftedZero_eq_zero_iff (c : ℤ)
    (f : weakFormCarrier ⊤ (0 + 12 * c)) :
    serreDerivativeLinearMap (0 + 12 * c) f = 0 ↔
      ∃ a : ℂ, f = shiftedCoordinateLinearEquiv 0 c polynomialInJLinearEquiv (C a) := by
  obtain ⟨P, rfl⟩ := (shiftedCoordinateLinearEquiv 0 c polynomialInJLinearEquiv).surjective f
  rw [serreDerivative_shiftedZero]
  constructor
  · intro hP
    rw [← (shiftedTargetLinearEquiv 0 c residueTwoLinearEquiv).map_zero] at hP
    have hzero := (shiftedTargetLinearEquiv 0 c residueTwoLinearEquiv).injective hP
    rw [operatorZero_eq_zero_iff] at hzero
    exact ⟨P.coeff 0, congrArg
      (shiftedCoordinateLinearEquiv 0 c polynomialInJLinearEquiv) hzero⟩
  · rintro ⟨a, ha⟩
    have hP := (shiftedCoordinateLinearEquiv 0 c polynomialInJLinearEquiv).injective ha
    have hz : operatorZero (C a) = 0 :=
      (operatorZero_eq_zero_iff (C a)).2 (by simp)
    rw [hP, hz, (shiftedTargetLinearEquiv 0 c residueTwoLinearEquiv).map_zero]

theorem mem_range_serreDerivative_shiftedTwo_iff (c : ℤ)
    (f : weakFormCarrier ⊤ ((2 + 12 * c) + 2)) :
    f ∈ LinearMap.range (serreDerivativeLinearMap (2 + 12 * c)) ↔
      shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo f = 0 := by
  apply mem_range_shifted_iff 2 c residueTwoLinearEquiv residueFourLinearEquiv
    operatorTwo obstructionTwo serreDerivative_residueTwo
  intro Q
  constructor
  · rintro ⟨P, rfl⟩
    exact obstructionTwo_operatorTwo P
  · exact fun hQ => (existsUnique_operatorTwo_iff Q).2 hQ |>.exists

theorem mem_range_serreDerivative_shiftedTen_iff (c : ℤ)
    (f : weakFormCarrier ⊤ ((10 + 12 * c) + 2)) :
    f ∈ LinearMap.range (serreDerivativeLinearMap (10 + 12 * c)) ↔
      shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen f = 0 := by
  apply mem_range_shifted_iff 10 c residueTenLinearEquiv residueTwelveLinearEquiv
    operatorTen obstructionTen
  · intro P
    rw [serreDerivative_residueTen]
    rfl
  · intro Q
    constructor
    · rintro ⟨P, rfl⟩
      exact obstructionTen_operatorTen P
    · exact fun hQ => (existsUnique_operatorTen_iff Q).2 hQ |>.exists

/-- The coefficientwise-antiderivative preimage in every weight divisible by twelve. -/
noncomputable def serreDerivativeShiftedZeroPreimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((0 + 12 * c) + 2)) : weakFormCarrier ⊤ (0 + 12 * c) :=
  shiftedCoordinateLinearEquiv 0 c polynomialInJLinearEquiv
    (operatorZeroPreimage ((shiftedTargetLinearEquiv 0 c residueTwoLinearEquiv).symm f))

@[simp]
theorem serreDerivativeShiftedZero_preimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((0 + 12 * c) + 2)) :
    serreDerivativeLinearMap (0 + 12 * c) (serreDerivativeShiftedZeroPreimage c f) = f := by
  rw [serreDerivativeShiftedZeroPreimage, serreDerivative_shiftedZero,
    operatorZero_preimage]
  exact (shiftedTargetLinearEquiv 0 c residueTwoLinearEquiv).apply_symm_apply f

/-- The explicit obstruction-kernel preimage in weights congruent to two modulo twelve. -/
noncomputable def serreDerivativeShiftedTwoPreimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((2 + 12 * c) + 2)) : weakFormCarrier ⊤ (2 + 12 * c) :=
  shiftedCoordinateLinearEquiv 2 c residueTwoLinearEquiv
    (operatorTwoPreimage ((shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm f))

theorem serreDerivativeShiftedTwo_preimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((2 + 12 * c) + 2))
    (hf : shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo f = 0) :
    serreDerivativeLinearMap (2 + 12 * c) (serreDerivativeShiftedTwoPreimage c f) = f := by
  have hQ : obstructionTwo
      ((shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm f) = 0 := by
    simpa [shiftedObstruction] using hf
  rw [serreDerivativeShiftedTwoPreimage, serreDerivative_shiftedTwo,
    operatorTwo_preimage _ hQ]
  exact (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).apply_symm_apply f

/-- The explicit obstruction-kernel preimage in weights congruent to ten modulo twelve. -/
noncomputable def serreDerivativeShiftedTenPreimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((10 + 12 * c) + 2)) : weakFormCarrier ⊤ (10 + 12 * c) :=
  shiftedCoordinateLinearEquiv 10 c residueTenLinearEquiv
    (operatorTenPreimage ((shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm f))

theorem serreDerivativeShiftedTen_preimage (c : ℤ)
    (f : weakFormCarrier ⊤ ((10 + 12 * c) + 2))
    (hf : shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen f = 0) :
    serreDerivativeLinearMap (10 + 12 * c) (serreDerivativeShiftedTenPreimage c f) = f := by
  have hQ : obstructionTen
      ((shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm f) = 0 := by
    simpa [shiftedObstruction] using hf
  rw [serreDerivativeShiftedTenPreimage, serreDerivative_shiftedTen,
    operatorTen_preimage _ hQ]
  exact (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).apply_symm_apply f

theorem existsUnique_serreDerivative_shiftedTwo_iff (c : ℤ)
    (f : weakFormCarrier ⊤ ((2 + 12 * c) + 2)) :
    (∃! g, serreDerivativeLinearMap (2 + 12 * c) g = f) ↔
      shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo f = 0 := by
  rw [← mem_range_serreDerivative_shiftedTwo_iff]
  constructor
  · rintro ⟨g, hg, _⟩
    exact ⟨g, hg⟩
  · intro hf
    refine ⟨serreDerivativeShiftedTwoPreimage c f, serreDerivativeShiftedTwo_preimage c f
      (mem_range_serreDerivative_shiftedTwo_iff c f |>.1 hf), ?_⟩
    intro h hh
    exact serreDerivative_shiftedTwo_injective c
      (hh.trans (serreDerivativeShiftedTwo_preimage c f
        (mem_range_serreDerivative_shiftedTwo_iff c f |>.1 hf)).symm)

theorem existsUnique_serreDerivative_shiftedTen_iff (c : ℤ)
    (f : weakFormCarrier ⊤ ((10 + 12 * c) + 2)) :
    (∃! g, serreDerivativeLinearMap (10 + 12 * c) g = f) ↔
      shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen f = 0 := by
  rw [← mem_range_serreDerivative_shiftedTen_iff]
  constructor
  · rintro ⟨g, hg, _⟩
    exact ⟨g, hg⟩
  · intro hf
    refine ⟨serreDerivativeShiftedTenPreimage c f, serreDerivativeShiftedTen_preimage c f
      (mem_range_serreDerivative_shiftedTen_iff c f |>.1 hf), ?_⟩
    intro h hh
    exact serreDerivative_shiftedTen_injective c
      (hh.trans (serreDerivativeShiftedTen_preimage c f
        (mem_range_serreDerivative_shiftedTen_iff c f |>.1 hf)).symm)

theorem range_serreDerivative_shiftedTwo_eq_ker (c : ℤ) :
    LinearMap.range (serreDerivativeLinearMap (2 + 12 * c)) =
      LinearMap.ker (shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo) := by
  ext f
  rw [LinearMap.mem_ker, mem_range_serreDerivative_shiftedTwo_iff]

theorem range_serreDerivative_shiftedTen_eq_ker (c : ℤ) :
    LinearMap.range (serreDerivativeLinearMap (10 + 12 * c)) =
      LinearMap.ker (shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen) := by
  ext f
  rw [LinearMap.mem_ker, mem_range_serreDerivative_shiftedTen_iff]

theorem shiftedObstruction_two_surjective (c : ℤ) :
    Function.Surjective (shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo) := by
  intro z
  refine ⟨shiftedTargetLinearEquiv 2 c residueFourLinearEquiv (C z), ?_⟩
  change obstructionTwo ((shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm
    (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv (C z))) = z
  rw [(shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm_apply_apply]
  have hC : C z = z • (1 : ℂ[X]) := by
    rw [← C_1, smul_C, smul_eq_mul, mul_one]
  rw [hC, map_smul, obstructionTwo_one, smul_eq_mul, mul_one]

theorem shiftedObstruction_ten_surjective (c : ℤ) :
    Function.Surjective (shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen) := by
  intro z
  refine ⟨shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv (C z), ?_⟩
  change obstructionTen ((shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm
    (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv (C z))) = z
  rw [(shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm_apply_apply]
  have hC : C z = z • (1 : ℂ[X]) := by
    rw [← C_1, smul_C, smul_eq_mul, mul_one]
  rw [hC, map_smul, obstructionTen_one, smul_eq_mul, mul_one]

theorem obstructionFunctional_eq_finset_sum (a b : ℂ) (P : ℂ[X]) :
    obstructionFunctional a b P =
      ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * obstructionWeight a b n := by
  calc
    obstructionFunctional a b P = obstructionFunctional a b
        (∑ n ∈ Finset.range (P.natDegree + 1), monomial n (P.coeff n)) := by
      rw [← P.as_sum_range]
    _ = ∑ n ∈ Finset.range (P.natDegree + 1),
        obstructionFunctional a b (monomial n (P.coeff n)) := by
      simp only [map_sum]
    _ = _ := by simp only [obstructionFunctional_monomial]

theorem shiftedObstruction_two_finite_formula (c : ℤ)
    (f : weakFormCarrier ⊤ ((2 + 12 * c) + 2)) :
    let P := (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm f
    shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo f =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * obstructionWeight (7 / 6) 1152 n := by
  dsimp only [shiftedObstruction, obstructionTwo, LinearMap.coe_comp, Function.comp_apply]
  exact obstructionFunctional_eq_finset_sum _ _ _

theorem shiftedObstruction_ten_finite_formula (c : ℤ)
    (f : weakFormCarrier ⊤ ((10 + 12 * c) + 2)) :
    let P := (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm f
    shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen f =
      ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * obstructionWeight (5 / 6) 576 n := by
  dsimp only [shiftedObstruction, obstructionTen, LinearMap.coe_comp, Function.comp_apply]
  exact obstructionFunctional_eq_finset_sum _ _ _

theorem laurentQExpansion_j_pow_coeff_formula (N : ℕ) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ N).coeff n =
      if n + N < 0 then 0
      else ((UpperHalfPlane.qExpansion 1 fun τ : ℍ ↦
        Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ) ^ N).coeff
          (n + N).natAbs := by
  simp [TauCeti.ModularForm.laurentQExpansion_j, mul_pow, HahnSeries.single_pow,
    HahnSeries.coeff_single_mul, ← map_pow, PowerSeries.coeff_coe, sub_eq_add_neg]

theorem laurentQExpansion_j_pow_coeff_of_lt (N : ℕ) {n : ℤ} (hn : n < -N) :
    (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ N).coeff n = 0 := by
  simp [laurentQExpansion_j_pow_coeff_formula, show n + N < 0 by omega]

theorem laurentQExpansion_j_pow_coeff_neg (N : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ N).coeff (-N) = 1 := by
  have h := TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  simp [laurentQExpansion_j_pow_coeff_formula,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h]

theorem laurentQExpansion_aeval_j_coeff_sum (P : ℂ[X]) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P)).coeff n =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i *
        (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ i).coeff n := by
  rw [Polynomial.laurentQExpansion_aeval_j, Polynomial.eval₂_eq_sum_range]
  simp_rw [← LaurentSeries.algebraMap_eq_C_comp]
  simp only [HahnSeries.coeff_sum, LaurentSeries.coeff_algebraMap_mul]

theorem laurentQExpansion_aeval_j_coeff_neg_natDegree (P : ℂ[X]) :
    (UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P)).coeff (-(P.natDegree : ℤ)) =
      P.leadingCoeff := by
  rw [laurentQExpansion_aeval_j_coeff_sum]
  rw [Finset.sum_eq_single P.natDegree]
  · rw [laurentQExpansion_j_pow_coeff_neg, mul_one, coeff_natDegree]
  · intro i hi hine
    have hi' : i < P.natDegree := by
      have hle : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact hle.lt_of_ne hine
    rw [laurentQExpansion_j_pow_coeff_of_lt]
    · simp
    · omega
  · simp

theorem laurentQExpansion_aeval_j_coeff_of_lt (P : ℂ[X]) {n : ℤ}
    (hn : n < -(P.natDegree : ℤ)) :
    (UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P)).coeff n = 0 := by
  rw [laurentQExpansion_aeval_j_coeff_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [laurentQExpansion_j_pow_coeff_of_lt]
  · simp
  · have hle : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    omega

theorem orderTop_laurentQExpansion_aeval_j (P : ℂ[X]) (hP : P ≠ 0) :
    (UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P)).orderTop =
        (-(P.natDegree : ℤ) : WithTop ℤ) := by
  apply HahnSeries.orderTop_eq_of_le
  · rw [HahnSeries.mem_support]
    rw [laurentQExpansion_aeval_j_coeff_neg_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  · intro n hn
    by_contra hle
    have hlt : n < -(P.natDegree : ℤ) := lt_of_not_ge hle
    exact (HahnSeries.mem_support _ _ |>.mp hn)
      (laurentQExpansion_aeval_j_coeff_of_lt P hlt)

private theorem analyticAt_cuspFunction_E₄ :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ModularForm.E₄) 0 := by
  exact ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    (by rw [Subgroup.strictPeriods_SL2Z]; exact ⟨1, by simp⟩)

private theorem orderTop_laurentQExpansion_E₄ :
    (UpperHalfPlane.laurentQExpansion 1 ModularForm.E₄).orderTop = (0 : WithTop ℤ) := by
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt analyticAt_cuspFunction_E₄,
    PowerSeries.orderTop_coe]
  have horder : (UpperHalfPlane.qExpansion 1 ModularForm.E₄).order = (0 : ENat) :=
    PowerSeries.order_eq_nat.mpr ⟨by
      have h := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
      exact h.trans_ne one_ne_zero,
      by intro i hi; omega⟩
  rw [horder]
  simp

private theorem analyticAt_cuspFunction_discriminant :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant) 0 := by
  simpa only [CuspForm.coe_discriminant] using
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      (by rw [Subgroup.strictPeriods_SL2Z]; exact ⟨1, by simp⟩)

theorem orderTop_laurentQExpansion_discriminant_zpow (c : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1
      ((fun τ ↦ ModularForm.discriminant τ) ^ c)).orderTop = (c : WithTop ℤ) := by
  rw [UpperHalfPlane.laurentQExpansion_zpow analyticAt_cuspFunction_discriminant.meromorphicAt]
  let s := UpperHalfPlane.laurentQExpansion 1 ModularForm.discriminant
  have hsTop : s.orderTop = ((1 : ℤ) : WithTop ℤ) := by
    simpa [s] using TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow
      (N := 1) 1
  have hsne : s ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, hsTop]
    exact WithTop.coe_ne_top
  have hsord : s.order = (1 : ℤ) := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hsne, hsTop]
  have hpow : s ^ c ≠ 0 := zpow_ne_zero c hsne
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hpow, HahnSeries.order_zpow, hsord]
  simp

theorem shiftedTargetTwo_apply (c : ℤ) (P : ℂ[X]) :
    (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv P).val =
      fun τ ↦ ModularForm.E₄ τ * aeval (TauCeti.ModularForm.j τ) P *
        ModularForm.discriminant τ ^ c := by
  rw [shiftedTargetLinearEquiv, LinearEquiv.trans_apply,
    shiftedCoordinateLinearEquiv, LinearEquiv.trans_apply]
  apply _root_.funext
  intro τ
  rw [LinearEquiv.coe_ofEq_apply, mulDiscriminantZPowLinearEquiv_apply,
    residueFourLinearEquiv_apply]

theorem shiftedTargetTen_apply (c : ℤ) (P : ℂ[X]) :
    (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv P).val =
      fun τ ↦ aeval (TauCeti.ModularForm.j τ) P * ModularForm.discriminant τ *
        ModularForm.discriminant τ ^ c := by
  rw [shiftedTargetLinearEquiv, LinearEquiv.trans_apply,
    shiftedCoordinateLinearEquiv, LinearEquiv.trans_apply]
  apply _root_.funext
  intro τ
  rw [LinearEquiv.coe_ofEq_apply, mulDiscriminantZPowLinearEquiv_apply,
    residueTwelveLinearEquiv_apply]
  simp [Polynomial.aeval_def]

theorem orderTop_laurentQExpansion_shiftedTargetTwo (c : ℤ) (P : ℂ[X]) (hP : P ≠ 0) :
    (UpperHalfPlane.laurentQExpansion 1
      (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv P).val).orderTop =
        ((c - P.natDegree : ℤ) : WithTop ℤ) := by
  rw [shiftedTargetTwo_apply]
  change (UpperHalfPlane.laurentQExpansion 1
    (((fun τ ↦ ModularForm.E₄ τ) * (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P)) *
      (fun τ ↦ ModularForm.discriminant τ) ^ c)).orderTop = _
  have hPmer := Polynomial.meromorphicAt_cuspFunction_aeval_j P
  have hΔmer := UpperHalfPlane.meromorphicAt_cuspFunction_zpow
    analyticAt_cuspFunction_discriminant.meromorphicAt c
  rw [UpperHalfPlane.laurentQExpansion_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul
        analyticAt_cuspFunction_E₄.meromorphicAt hPmer) hΔmer,
    UpperHalfPlane.laurentQExpansion_mul analyticAt_cuspFunction_E₄.meromorphicAt hPmer,
    HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, orderTop_laurentQExpansion_E₄,
    orderTop_laurentQExpansion_aeval_j P hP,
    orderTop_laurentQExpansion_discriminant_zpow]
  exact_mod_cast (show (0 : ℤ) + -(P.natDegree : ℤ) + c = c - P.natDegree by ring)

theorem orderTop_laurentQExpansion_shiftedTargetTen (c : ℤ) (P : ℂ[X]) (hP : P ≠ 0) :
    (UpperHalfPlane.laurentQExpansion 1
      (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv P).val).orderTop =
        ((c + 1 - P.natDegree : ℤ) : WithTop ℤ) := by
  rw [shiftedTargetTen_apply]
  change (UpperHalfPlane.laurentQExpansion 1
    (((fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) *
      (fun τ ↦ ModularForm.discriminant τ)) *
        (fun τ ↦ ModularForm.discriminant τ) ^ c)).orderTop = _
  have hPmer := Polynomial.meromorphicAt_cuspFunction_aeval_j P
  have hΔmer := UpperHalfPlane.meromorphicAt_cuspFunction_zpow
    analyticAt_cuspFunction_discriminant.meromorphicAt c
  rw [UpperHalfPlane.laurentQExpansion_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul
        hPmer analyticAt_cuspFunction_discriminant.meromorphicAt) hΔmer,
    UpperHalfPlane.laurentQExpansion_mul
      hPmer analyticAt_cuspFunction_discriminant.meromorphicAt,
    HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
    orderTop_laurentQExpansion_aeval_j P hP,
    show (UpperHalfPlane.laurentQExpansion 1 ModularForm.discriminant).orderTop =
      ((1 : ℤ) : WithTop ℤ) by
        simpa using TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow
          (N := 1) 1,
    orderTop_laurentQExpansion_discriminant_zpow]
  exact_mod_cast (show -(P.natDegree : ℤ) + 1 + c = c + 1 - P.natDegree by ring)

/-- For residue `2`, the actual target-form coefficients from `q^(c-N)` through `q^c`
determine every target whose polynomial coordinate has degree at most `N`. -/
theorem eq_of_laurentQExpansion_shiftedTargetTwo_coeff_eq (c : ℤ) (N : ℕ)
    {f g : weakFormCarrier ⊤ ((2 + 12 * c) + 2)}
    (hf : ((shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm f).natDegree ≤ N)
    (hg : ((shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm g).natDegree ≤ N)
    (hcoeff : ∀ n : ℤ, c - N ≤ n → n ≤ c →
      (UpperHalfPlane.laurentQExpansion 1 f.val).coeff n =
        (UpperHalfPlane.laurentQExpansion 1 g.val).coeff n) :
    f = g := by
  let P := (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm f
  let Q := (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm g
  have hfP : shiftedTargetLinearEquiv 2 c residueFourLinearEquiv P = f :=
    (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).apply_symm_apply f
  have hgQ : shiftedTargetLinearEquiv 2 c residueFourLinearEquiv Q = g :=
    (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).apply_symm_apply g
  suffices P = Q by
    rw [← hfP, ← hgQ]
    exact congrArg (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv) this
  by_contra hPQ
  have hR : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  have hdeg : (P - Q).natDegree ≤ N :=
    (natDegree_sub_le P Q).trans (max_le (by simpa [P] using hf) (by simpa [Q] using hg))
  let n₀ : ℤ := c - (P - Q).natDegree
  have hn₀low : c - N ≤ n₀ := by dsimp [n₀]; omega
  have hn₀high : n₀ ≤ c := by dsimp [n₀]; omega
  have hfmer := TauCeti.weakFormCarrier_meromorphic ⊤ ((2 + 12 * c) + 2)
    (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv P)
  have hgmer := TauCeti.weakFormCarrier_meromorphic ⊤ ((2 + 12 * c) + 2)
    (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv Q)
  have hzero : (UpperHalfPlane.laurentQExpansion 1
      (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv (P - Q)).val).coeff n₀ = 0 := by
    have hc := hcoeff n₀ hn₀low hn₀high
    rw [← hfP, ← hgQ] at hc
    rw [map_sub]
    change (UpperHalfPlane.laurentQExpansion 1
      ((shiftedTargetLinearEquiv 2 c residueFourLinearEquiv P).val -
        (shiftedTargetLinearEquiv 2 c residueFourLinearEquiv Q).val)).coeff n₀ = 0
    rw [UpperHalfPlane.laurentQExpansion_sub (by simpa using hfmer) (by simpa using hgmer),
      HahnSeries.coeff_sub, hc, sub_self]
  have hord := orderTop_laurentQExpansion_shiftedTargetTwo c (P - Q) hR
  exact HahnSeries.coeff_orderTop_ne (by simpa [n₀] using hord) hzero

/-- For residue `2`, agreement of the target forms on the finite Laurent window from
`q^(c-N)` through `q^c` determines their cokernel obstruction. -/
theorem shiftedObstruction_two_eq_of_laurentQExpansion_coeff_eq (c : ℤ) (N : ℕ)
    {f g : weakFormCarrier ⊤ ((2 + 12 * c) + 2)}
    (hf : ((shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm f).natDegree ≤ N)
    (hg : ((shiftedTargetLinearEquiv 2 c residueFourLinearEquiv).symm g).natDegree ≤ N)
    (hcoeff : ∀ n : ℤ, c - N ≤ n → n ≤ c →
      (UpperHalfPlane.laurentQExpansion 1 f.val).coeff n =
        (UpperHalfPlane.laurentQExpansion 1 g.val).coeff n) :
    shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo f =
      shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo g := by
  exact congrArg (shiftedObstruction 2 c residueFourLinearEquiv obstructionTwo)
    (eq_of_laurentQExpansion_shiftedTargetTwo_coeff_eq c N hf hg hcoeff)

/-- For residue `10`, the actual target-form coefficients from `q^(c+1-N)` through `q^(c+1)`
determine every target whose polynomial coordinate has degree at most `N`. -/
theorem eq_of_laurentQExpansion_shiftedTargetTen_coeff_eq (c : ℤ) (N : ℕ)
    {f g : weakFormCarrier ⊤ ((10 + 12 * c) + 2)}
    (hf : ((shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm f).natDegree ≤ N)
    (hg : ((shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm g).natDegree ≤ N)
    (hcoeff : ∀ n : ℤ, c + 1 - N ≤ n → n ≤ c + 1 →
      (UpperHalfPlane.laurentQExpansion 1 f.val).coeff n =
        (UpperHalfPlane.laurentQExpansion 1 g.val).coeff n) :
    f = g := by
  let P := (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm f
  let Q := (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm g
  have hfP : shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv P = f :=
    (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).apply_symm_apply f
  have hgQ : shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv Q = g :=
    (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).apply_symm_apply g
  suffices P = Q by
    rw [← hfP, ← hgQ]
    exact congrArg (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv) this
  by_contra hPQ
  have hR : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  have hdeg : (P - Q).natDegree ≤ N :=
    (natDegree_sub_le P Q).trans (max_le (by simpa [P] using hf) (by simpa [Q] using hg))
  let n₀ : ℤ := c + 1 - (P - Q).natDegree
  have hn₀low : c + 1 - N ≤ n₀ := by dsimp [n₀]; omega
  have hn₀high : n₀ ≤ c + 1 := by dsimp [n₀]; omega
  have hfmer := TauCeti.weakFormCarrier_meromorphic ⊤ ((10 + 12 * c) + 2)
    (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv P)
  have hgmer := TauCeti.weakFormCarrier_meromorphic ⊤ ((10 + 12 * c) + 2)
    (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv Q)
  have hzero : (UpperHalfPlane.laurentQExpansion 1
      (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv (P - Q)).val).coeff n₀ = 0 := by
    have hc := hcoeff n₀ hn₀low hn₀high
    rw [← hfP, ← hgQ] at hc
    rw [map_sub]
    change (UpperHalfPlane.laurentQExpansion 1
      ((shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv P).val -
        (shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv Q).val)).coeff n₀ = 0
    rw [UpperHalfPlane.laurentQExpansion_sub (by simpa using hfmer) (by simpa using hgmer),
      HahnSeries.coeff_sub, hc, sub_self]
  have hord := orderTop_laurentQExpansion_shiftedTargetTen c (P - Q) hR
  exact HahnSeries.coeff_orderTop_ne (by simpa [n₀] using hord) hzero

/-- For residue `10`, agreement of the target forms on the finite Laurent window from
`q^(c+1-N)` through `q^(c+1)` determines their cokernel obstruction. -/
theorem shiftedObstruction_ten_eq_of_laurentQExpansion_coeff_eq (c : ℤ) (N : ℕ)
    {f g : weakFormCarrier ⊤ ((10 + 12 * c) + 2)}
    (hf : ((shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm f).natDegree ≤ N)
    (hg : ((shiftedTargetLinearEquiv 10 c residueTwelveLinearEquiv).symm g).natDegree ≤ N)
    (hcoeff : ∀ n : ℤ, c + 1 - N ≤ n → n ≤ c + 1 →
      (UpperHalfPlane.laurentQExpansion 1 f.val).coeff n =
        (UpperHalfPlane.laurentQExpansion 1 g.val).coeff n) :
    shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen f =
      shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen g := by
  exact congrArg (shiftedObstruction 10 c residueTwelveLinearEquiv obstructionTen)
    (eq_of_laurentQExpansion_shiftedTargetTen_coeff_eq c N hf hg hcoeff)

theorem laurentQExpansion_aeval_j_coeff_sub (P Q : ℂ[X]) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (TauCeti.ModularForm.j τ) (P - Q))).coeff n =
      (UpperHalfPlane.laurentQExpansion 1
        (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P)).coeff n -
      (UpperHalfPlane.laurentQExpansion 1
        (fun τ ↦ aeval (TauCeti.ModularForm.j τ) Q)).coeff n := by
  rw [Polynomial.laurentQExpansion_aeval_j, Polynomial.laurentQExpansion_aeval_j,
    Polynomial.laurentQExpansion_aeval_j, eval₂_sub, HahnSeries.coeff_sub]

/-- The Laurent coefficients of the auxiliary weight-zero function `P(j)` from `q⁻ᴺ` through
the constant term determine every polynomial coordinate of degree at most `N`. -/
theorem eq_of_laurentQExpansion_aeval_j_coeff_eq_of_natDegree_le
    (N : ℕ) {P Q : ℂ[X]} (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N)
    (hcoeff : ∀ n : ℤ, -(N : ℤ) ≤ n → n ≤ 0 →
      (UpperHalfPlane.laurentQExpansion 1
        (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P)).coeff n =
      (UpperHalfPlane.laurentQExpansion 1
        (fun τ ↦ aeval (TauCeti.ModularForm.j τ) Q)).coeff n) :
    P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree ≤ N :=
    (natDegree_sub_le P Q).trans (max_le hP hQ)
  have heq := hcoeff (-((P - Q).natDegree : ℤ)) (by omega) (by omega)
  have hzero : (UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (TauCeti.ModularForm.j τ) (P - Q))).coeff
        (-((P - Q).natDegree : ℤ)) = 0 := by
    rw [laurentQExpansion_aeval_j_coeff_sub, heq, sub_self]
  rw [laurentQExpansion_aeval_j_coeff_neg_natDegree] at hzero
  exact (leadingCoeff_ne_zero.mpr hsub) hzero

theorem obstructionFunctional_eq_of_laurentQExpansion_coeff_eq
    (a b : ℂ) (N : ℕ) {P Q : ℂ[X]} (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N)
    (hcoeff : ∀ n : ℤ, -(N : ℤ) ≤ n → n ≤ 0 →
      (UpperHalfPlane.laurentQExpansion 1
        (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P)).coeff n =
      (UpperHalfPlane.laurentQExpansion 1
        (fun τ ↦ aeval (TauCeti.ModularForm.j τ) Q)).coeff n) :
    obstructionFunctional a b P = obstructionFunctional a b Q := by
  rw [eq_of_laurentQExpansion_aeval_j_coeff_eq_of_natDegree_le N hP hQ hcoeff]

end
end TauCeti.ModularForm.WeakSerre
