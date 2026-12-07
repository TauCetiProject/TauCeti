/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import TauCeti.LinearAlgebra.Matrix.FinsuppBilinForm

/-!
# The symmetric form on the root lattice of a symmetrizable datum

The symmetrized Cartan matrix with entries `dᵢ aᵢⱼ` gives the integral form that determines the
braiding between homogeneous degrees in Lusztig's half algebra. Its square norms are even,
and its evaluation on nonnegative degrees is a weighted sum of simple-coroot pairings.
The braided antipode square formula uses the square norm of the degree minus the
corresponding weighted sum of simple-root square norms.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.1.
-/

public section

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

local notation "B" => A.symmetrizedMatrix.finsuppBilinForm

/-- The square norm of every root-lattice element is even. -/
theorem two_dvd_finsuppBilinForm_symmetrizedMatrix_self (ν : I →₀ ℤ) : 2 ∣ B ν ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    obtain ⟨m, hm⟩ := hμ
    obtain ⟨n, hn⟩ := hν
    refine ⟨m + n + B μ ν, ?_⟩
    have hsymm := A.isSymm_symmetrizedMatrix.finsuppBilinForm
    simp only [map_add, LinearMap.add_apply, ← hsymm.eq μ ν, hm, hn]
    omega
  | single i n =>
    refine ⟨n * n * A.symmetrizer i, ?_⟩
    rw [Matrix.finsuppBilinForm_single_single, A.symmetrizedMatrix_apply_self]
    ring

local notation "toRootLattice" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- On nonnegative degrees the root form is the weighted sum of the simple-coroot pairings,
with the symmetrizer weighting the second degree. -/
theorem finsuppBilinForm_symmetrizedMatrix_mapRange_natCast (μ ν : I →₀ ℕ) :
    B (toRootLattice μ) (toRootLattice ν) =
      Finsupp.weight (fun i => (A.symmetrizer i : ℤ) * Finsupp.weight (A.cartan i) μ) ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add ν₁ ν₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single i n =>
    induction μ using Finsupp.induction_linear with
    | zero => simp [Finsupp.weight_single]
    | add μ₁ μ₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, Finsupp.weight_single, mul_add, smul_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | single j m =>
      rw [A.isSymm_symmetrizedMatrix.finsuppBilinForm.eq]
      simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        Nat.coe_castAddMonoidHom]
      rw [Matrix.finsuppBilinForm_single_single]
      simp [Finsupp.weight_single]
      ring

/-- The exponent in the braided antipode square formula for root degree `ν`.
It is the square norm of `ν` minus the sum of the simple-root square norms
weighted by their coefficients in `ν`. -/
noncomputable def braidedAntipodeSquareExponent (ν : I →₀ ℤ) : ℤ :=
  B ν ν - 2 * Finsupp.weight (fun i => (A.symmetrizer i : ℤ)) ν

/-- The square exponent is the difference of the root norm and the weighted diagonal term. -/
theorem braidedAntipodeSquareExponent_def (ν : I →₀ ℤ) :
    A.braidedAntipodeSquareExponent ν =
      B ν ν - 2 * Finsupp.weight (fun i => (A.symmetrizer i : ℤ)) ν := (rfl)

/-- The square exponent vanishes in degree zero. -/
@[simp]
theorem braidedAntipodeSquareExponent_zero : A.braidedAntipodeSquareExponent 0 = 0 := by
  simp [braidedAntipodeSquareExponent_def]

/-- The square exponent is zero on a simple root. -/
@[simp]
theorem braidedAntipodeSquareExponent_single (i : I) :
    A.braidedAntipodeSquareExponent (Finsupp.single i 1) = 0 := by
  rw [braidedAntipodeSquareExponent_def, Matrix.finsuppBilinForm_single_single,
    A.symmetrizedMatrix_apply_self]
  simp [Finsupp.weight_single]

/-- The exponent is even since the norm form is even. -/
theorem two_dvd_braidedAntipodeSquareExponent (ν : I →₀ ℤ) :
    2 ∣ A.braidedAntipodeSquareExponent ν := by
  rw [braidedAntipodeSquareExponent_def]
  exact dvd_sub (A.two_dvd_finsuppBilinForm_symmetrizedMatrix_self ν) (dvd_mul_right _ _)

/-- The square exponent gains twice the root pairing on adding degrees. -/
theorem braidedAntipodeSquareExponent_add (μ ν : I →₀ ℤ) :
    A.braidedAntipodeSquareExponent (μ + ν) =
      A.braidedAntipodeSquareExponent μ + A.braidedAntipodeSquareExponent ν +
        2 * B μ ν := by
  have hsymm := A.isSymm_symmetrizedMatrix.finsuppBilinForm
  simp only [braidedAntipodeSquareExponent_def, map_add, LinearMap.add_apply, ← hsymm.eq μ ν]
  ring

/-- In a nonzero positive degree pairing nonpositively with each simple coroot, the square
exponent is strictly negative. -/
theorem braidedAntipodeSquareExponent_neg {ν : I →₀ ℕ} (hν : ν ≠ 0)
    (hcartan : ∀ i, Finsupp.weight (A.cartan i) ν ≤ 0) :
    A.braidedAntipodeSquareExponent (toRootLattice ν) < 0 := by
  have hnorm : B (toRootLattice ν) (toRootLattice ν) ≤ 0 := by
    rw [A.finsuppBilinForm_symmetrizedMatrix_mapRange_natCast, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_nonpos fun i _ =>
      nsmul_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hcartan i)) _
  have hweight : 0 < Finsupp.weight (fun i => (A.symmetrizer i : ℤ)) (toRootLattice ν) := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hν
    rw [Finsupp.weight_apply, Finsupp.mapRange.addMonoidHom_apply, Finsupp.sum_mapRange_index]
    · refine Finset.sum_pos' (fun j _ => ?_) ⟨i, hi, ?_⟩
      · exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      · exact mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
          (Int.natCast_pos.mpr (A.symmetrizer_pos i))
    · simp
  rw [braidedAntipodeSquareExponent_def]
  omega

end TauCeti.SymmetrizableDatum
