/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.LevelDilation

/-!
# Change of coordinates for the Bessel simple-root sum

The sum of the adjacent frame entries is scaled by the inverse of the level dilation parameter.
At a principal congruence level its quotient by the level parameter is integral. Together these
facts let the same simple-root sum be read in archimedean and integral coordinates.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The sum of adjacent frame entries of the level-dilated matrix is the original simple-root
sum times the inverse dilation parameter. This coordinate identity does not require the
parameter to be self-adjoint. -/
theorem sum_levelDilation_inv_mul_mul_besselFrame (u : unitaryGroupOf (splitGram ϱ T))
    {S : Type*} [CommRing S] (f : R →+* S) (t : Sˣ) :
    ∑ a : Fin ϱ,
      ((((levelDilation ϱ (κ ⊕ Unit) t)⁻¹ : GL (BesselIndex ϱ κ) S) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) *
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f *
        levelDilation ϱ (κ ⊕ Unit) t) (besselFrame a.castSucc) (besselFrame a.succ) =
      (↑t⁻¹ : S) * f (besselSimpleRootSum u) := by
  rw [besselSimpleRootSum_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inv_levelDilation_mul_mul_apply, splitLevel_besselFrame, splitLevel_besselFrame]
  simp

/-- For an element of the principal congruence subgroup of level `g` over `O`, dividing its
simple-root sum by `g` gives an element of `O`. -/
theorem inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup
    {O : Subring R} {g : Rˣ} {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselCongruenceSubgroup ϱ T O g) : (↑g⁻¹ : R) * besselSimpleRootSum u ∈ O := by
  have h := (mem_subringCongruenceSubgroup.mp (mem_besselCongruenceSubgroup.mp hu)).2.2
  rw [besselSimpleRootSum_def, Finset.mul_sum]
  apply sum_mem
  intro a _
  have hne := besselFrame_injective (ϱ := ϱ) (κ := κ) |>.ne (Fin.castSucc_lt_succ (i := a)).ne
  have hentry := (Set.mem_matrix.mp h) (besselFrame a.castSucc) (besselFrame a.succ)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, one_apply_ne hne, sub_zero] at hentry
  exact hentry

/-- The simple-root sum modulo the level is unchanged if two Bessel elements agree modulo the
principal congruence subgroup after conjugation by a Bessel element. The conjugating element
need not itself be integral. -/
theorem inv_mul_sub_besselSimpleRootSum_mem_of_conj_congruent
    {O : Subring R} {g : Rˣ} {u k h : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselS ϱ T) (hk : k ∈ besselS ϱ T) (hh : h ∈ besselS ϱ T)
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈ besselCongruenceSubgroup ϱ T O g) :
    (↑g⁻¹ : R) * (besselSimpleRootSum u - besselSimpleRootSum k) ∈ O := by
  have hσ : besselSimpleRootSum (k⁻¹ * (h⁻¹ * u * h)) =
      besselSimpleRootSum u - besselSimpleRootSum k := by
    simp only [besselSimpleRootSum_mul (inv_mem hk) (mul_mem (mul_mem (inv_mem hh) hu) hh),
      besselSimpleRootSum_mul (mul_mem (inv_mem hh) hu) hh,
      besselSimpleRootSum_mul (inv_mem hh) hu, besselSimpleRootSum_inv hk,
      besselSimpleRootSum_inv hh]
    abel
  simpa only [hσ] using inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup hcong

end TauCeti
