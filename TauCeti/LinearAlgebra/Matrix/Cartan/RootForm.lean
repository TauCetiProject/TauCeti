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

`TauCeti.SymmetrizableDatum.corootPairing` evaluates a simple coroot on `Λ - β`, for a dominant
weight `Λ` and a positive root-lattice element `β`.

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

/-- The value `⟨hᵢ, Λ - β⟩ = Λᵢ - ∑ⱼ aᵢⱼ βⱼ` of the coroot `hᵢ` on the weight `Λ - β`, for a
dominant weight `Λ : I → ℕ` and `β` in the positive root lattice. -/
def corootPairing (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) : ℤ :=
  Λ i - β.sum fun j b ↦ A.cartan i j * b

/-- Unfold `⟨hᵢ, Λ - β⟩`. -/
theorem corootPairing_def (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) :
    A.corootPairing Λ β i = Λ i - β.sum fun j b ↦ A.cartan i j * b :=
  (rfl)

/-- On the highest weight, `⟨hᵢ, Λ⟩ = Λᵢ`. -/
@[simp]
theorem corootPairing_zero (Λ : I → ℕ) (i : I) : A.corootPairing Λ 0 i = Λ i := by
  simp [corootPairing_def]

/-- Removing `β'` from the weight lowers `⟨hᵢ, Λ - β⟩` by `⟨hᵢ, β'⟩`. -/
theorem corootPairing_add (Λ : I → ℕ) (β β' : I →₀ ℕ) (i : I) :
    A.corootPairing Λ (β + β') i =
      A.corootPairing Λ β i - β'.sum fun j b ↦ A.cartan i j * b := by
  rw [corootPairing_def, corootPairing_def,
    Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by push_cast; ring]
  ring

/-- Adding the simple root indexed by `j` lowers `⟨hᵢ, Λ - β⟩` by `aᵢⱼ`. -/
@[simp]
theorem corootPairing_add_single (Λ : I → ℕ) (β : I →₀ ℕ) (i j : I) :
    A.corootPairing Λ (β + Finsupp.single j 1) i = A.corootPairing Λ β i - A.cartan i j := by
  simp [corootPairing_add]

/-- Adding `m` copies of the simple root indexed by `i` lowers `⟨hᵢ, Λ - β⟩` by `2m`. -/
theorem corootPairing_add_single_self (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ) :
    A.corootPairing Λ (β + Finsupp.single i m) i = A.corootPairing Λ β i - 2 * m := by
  simp [corootPairing_add, cartan_apply_self]

end TauCeti.SymmetrizableDatum
