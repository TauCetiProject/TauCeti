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

/-- The square norm of `n αᵢ` is `2 dᵢ n²`. -/
theorem finsuppBilinForm_symmetrizedMatrix_single_self (i : I) (n : ℤ) :
    B (Finsupp.single i n) (Finsupp.single i n) = 2 * A.symmetrizer i * n ^ 2 := by
  rw [Matrix.finsuppBilinForm_single_single, A.symmetrizedMatrix_apply_self]
  ring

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
    rw [A.finsuppBilinForm_symmetrizedMatrix_single_self, mul_assoc]
    exact dvd_mul_right _ _

/-- Half the square norm of `αᵢ + ν`: `(αᵢ + ν, αᵢ + ν) / 2 = dᵢ + (αᵢ, ν) + (ν, ν) / 2`. -/
theorem finsuppBilinForm_symmetrizedMatrix_single_add_self_div_two (i : I) (ν : I →₀ ℤ) :
    B (Finsupp.single i 1 + ν) (Finsupp.single i 1 + ν) / 2 =
      A.symmetrizer i + B (Finsupp.single i 1) ν + B ν ν / 2 := by
  have hii : B (Finsupp.single i 1) (Finsupp.single i 1) = 2 * A.symmetrizer i := by
    rw [A.finsuppBilinForm_symmetrizedMatrix_single_self, one_pow, mul_one]
  have hsymm := A.isSymm_symmetrizedMatrix.finsuppBilinForm.eq (Finsupp.single i 1) ν
  simp only [map_add, LinearMap.add_apply, hii, ← hsymm]
  omega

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

/-- Adding `m` copies of the simple root indexed by `j` lowers `⟨hᵢ, Λ - β⟩` by `aᵢⱼ m`. -/
@[simp]
theorem corootPairing_add_single (Λ : I → ℕ) (β : I →₀ ℕ) (i j : I) (m : ℕ) :
    A.corootPairing Λ (β + Finsupp.single j m) i = A.corootPairing Λ β i - A.cartan i j * m := by
  simp [corootPairing_add]

/-- The shifts `dᵢ(m(1 - ⟨hᵢ, Λ - β⟩) + 2 binom(m, 2))` are additive along `β`: the shift for
`β + mαᵢ` and `1`, plus the shift for `β` and `m`, is the shift for `β` and `m + 1`. -/
theorem symmetrizer_mul_add_symmetrizer_mul (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ) :
    (A.symmetrizer i : ℤ) * (1 - A.corootPairing Λ (β + Finsupp.single i m) i) +
        (A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2) =
      (A.symmetrizer i : ℤ) *
        (((m + 1 : ℕ) : ℤ) * (1 - A.corootPairing Λ β i) + 2 * (m + 1).choose 2) := by
  rw [corootPairing_add_single, cartan_apply_self, Nat.choose_succ_succ', Nat.choose_one_right]
  push_cast
  ring

end TauCeti.SymmetrizableDatum
