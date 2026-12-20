/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Vector
public import Mathlib.Data.Finset.NoncommProd

/-!
# One-coordinate noise and the product representation of cube noise

The operator `coordinateNoise ρ i` keeps coordinate `i` with weight `(1 + ρ) / 2`
and flips it with weight `(1 - ρ) / 2`, leaving all other coordinates unchanged.
Its Walsh multiplier is `ρ` on characters containing `i`, and one on the others.
These operators commute, even with different parameters. Their product over all coordinates
with the same parameter is `cubeNoise ρ`.

The finite-product multiplier formula also allows different parameters and a selected subset
of coordinates. It makes the passage from one-coordinate averaging to simultaneous independent
noise explicit. All identities hold for every real parameter, including outside the Markov
range, and for vector-valued functions in any real module. Complex spaces are included by
restriction of scalars. No norm or completeness assumption is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2, pp. 18–22.
-/

public section

open Finset

namespace TauCeti

variable {ι E : Type*} [DecidableEq ι] [AddCommMonoid E] [Module ℝ E]

/-- Noise in one coordinate: keep the input with weight `(1 + ρ) / 2` and flip its
`i`-th bit with weight `(1 - ρ) / 2`. The weights are probabilities when `|ρ| ≤ 1`. -/
noncomputable def coordinateNoise (ρ : ℝ) (i : ι) :
    ((ι → ZMod 2) → E) →ₗ[ℝ] (ι → ZMod 2) → E where
  toFun f := ((1 + ρ) / 2) • f + ((1 - ρ) / 2) • fun x ↦ f (x + Pi.single i 1)
  map_add' f g := by ext x; simp [smul_add, add_add_add_comm]
  map_smul' c f := by ext x; simp [smul_add, smul_comm c]

/-- The keep/flip formula for one-coordinate noise. -/
theorem coordinateNoise_apply (ρ : ℝ) (i : ι) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    coordinateNoise ρ i f x =
      ((1 + ρ) / 2) • f x + ((1 - ρ) / 2) • f (x + Pi.single i 1) := (rfl)

/-- One-coordinate noise fixes constant functions for every real parameter. -/
@[simp] theorem coordinateNoise_const (ρ : ℝ) (i : ι) (v : E) :
    coordinateNoise ρ i (fun _ ↦ v) = fun _ ↦ v := by
  ext x
  rw [coordinateNoise_apply, ← add_smul]
  convert one_smul ℝ v using 2
  ring

/-- At parameter one, one-coordinate noise is the identity. -/
@[simp] theorem coordinateNoise_one_left (i : ι) :
    coordinateNoise (E := E) 1 i = 1 := by
  ext f x
  simp [coordinateNoise_apply]

/-- At parameter minus one, one-coordinate noise flips that bit deterministically. -/
@[simp] theorem coordinateNoise_neg_one_left (i : ι) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    coordinateNoise (-1) i f x = f (x + Pi.single i 1) := by
  simp [coordinateNoise_apply]

variable [Fintype ι]

/-- One-coordinate noise multiplies exactly those Walsh coefficients whose character
contains the coordinate. -/
@[simp] theorem walshCoeff_coordinateNoise (ρ : ℝ) (i : ι) (f : (ι → ZMod 2) → E)
    (S : Finset ι) :
    walshCoeff (coordinateNoise ρ i f) S =
      (if i ∈ S then ρ else 1) • walshCoeff f S := by
  have h : coordinateNoise ρ i f =
      ((1 + ρ) / 2) • f + ((1 - ρ) / 2) • fun x ↦ f (x + Pi.single i 1) := rfl
  rw [h, walshCoeff_add, walshCoeff_smul, walshCoeff_smul, walshCoeff_add_right,
    walsh_single_one, smul_smul, ← add_smul]
  split_ifs <;> congr 1 <;> ring

omit [Fintype ι] in
/-- Noises in any two coordinates commute, also when their parameters differ or their
coordinates coincide. -/
theorem coordinateNoise_commute (ρ σ : ℝ) (i j : ι) :
    Commute (coordinateNoise (E := E) ρ i) (coordinateNoise σ j) := by
  apply LinearMap.ext
  intro f
  funext x
  simp only [mul_apply_eq_comp, coordinateNoise_apply, smul_add, smul_smul]
  rw [add_right_comm x (Pi.single i 1) (Pi.single j 1)]
  simp only [mul_comm ((1 + ρ) / 2), mul_comm ((1 - ρ) / 2)]
  ac_rfl

omit [Fintype ι] in
/-- Successive noises in the same coordinate multiply their parameters. -/
@[simp] theorem coordinateNoise_coordinateNoise (ρ σ : ℝ) (i : ι)
    (f : (ι → ZMod 2) → E) :
    coordinateNoise ρ i (coordinateNoise σ i f) = coordinateNoise (ρ * σ) i f := by
  funext x
  have hx : x + Pi.single i 1 + Pi.single i 1 = x := by
    simp only [add_assoc, ← Pi.single_add, CharTwo.add_self_eq_zero, Pi.single_zero, add_zero]
  simp only [coordinateNoise_apply, smul_add, smul_smul, hx]
  module

/-- A product of one-coordinate noises has multiplier equal to the product of the
parameters at the selected coordinates of the Walsh character. -/
theorem walshCoeff_noncommProd_coordinateNoise (s : Finset ι) (ρ : ι → ℝ)
    (f : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff ((s.noncommProd (fun i ↦ coordinateNoise (ρ i) i)
      (fun i _ j _ _ ↦ coordinateNoise_commute _ _ i j)) f) S =
        (∏ i ∈ s, if i ∈ S then ρ i else 1) • walshCoeff f S := by
  induction s using Finset.cons_induction_on with
  | empty =>
    -- `erw` unfolds the pairwise-commutation predicate in the product's proof argument.
    erw [Finset.noncommProd_empty]
    simp
  | cons i s hi ih =>
    erw [Finset.noncommProd_cons]
    simp only [mul_apply_eq_comp, walshCoeff_coordinateNoise, prod_cons, ih, smul_smul]

/-- **Product representation of cube noise.** Applying one-coordinate noise in every
coordinate, in any order, is simultaneous independent cube noise. -/
theorem noncommProd_coordinateNoise_eq_cubeNoise (ρ : ℝ) :
    univ.noncommProd (fun i : ι ↦ coordinateNoise (E := E) ρ i)
      (fun i _ j _ _ ↦ coordinateNoise_commute _ _ i j) = cubeNoise ρ := by
  apply LinearMap.ext
  intro f
  apply walshCoeff_injective
  ext S
  rw [walshCoeff_noncommProd_coordinateNoise, walshCoeff_cubeNoise]
  simp

end TauCeti
