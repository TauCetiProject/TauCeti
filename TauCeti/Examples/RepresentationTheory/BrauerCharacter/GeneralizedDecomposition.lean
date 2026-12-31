/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.PRegularClasses.Symmetric
public import TauCeti.RepresentationTheory.BrauerCharacter.GeneralizedDecomposition.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Examples: generalized decomposition numbers of `C₂`, `C₃` and `S₃`

In each case the centralizer of the `p`-element `u ≠ 1` is a `p`-group, so there is one generalized
decomposition number of `χ` at `u`, the value `χ u`
(`TauCeti.generalizedDecompositionNumber_of_isPGroup`).

* `C₃` at `p = 3`: for the linear character `χ` with `χ r = ζ` the number at `r` is `ζ`. Over the
  three characters `1, ζ, ζ²`, for a primitive cube root of unity `ζ`, the sum of the products of
  the numbers with their complex conjugates is `3`, the Cartan invariant of `k[C₃]`. The sum of
  their squares, without the conjugation, is `0`.
* `S₃` at `p = 3`: the numbers of the trivial, sign and standard characters at the `3`-cycle `ρ` are
  `1, 1, -1`. With the decomposition numbers as first two columns the matrix is
  `Q = [[1, 0, 1], [0, 1, 1], [1, 1, -1]]`, with `Qᵀ * Q` block diagonal with blocks
  `[[2, 1], [1, 2]]` and `[[3]]`, and `det Q = -3`.
* `S₃` at `p = 2`: the numbers at the transposition `s` are `1, -1, 0`. Here
  `Q = [[1, 0, 1], [1, 0, -1], [0, 1, 0]]`, with `Qᵀ * Q` diagonal with entries `2, 1, 2`.
* `C₂` at `p = 2`: `Q = [[1, 1], [1, -1]]`, with `Qᵀ * Q = 2` and `det Q = -2`.
-/

public section

open Module Subgroup Representation TauCeti.GroupAlgebraBlockExamples

namespace TauCeti.Examples.GeneralizedDecomposition

universe u v

section Numbers

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  [CharP k p] {L : Type*} [Field L] [CharZero L] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-! ### Cyclic groups -/

/-- For a linear character of a commutative `p`-group, for instance of `C₂` at `p = 2` or `C₃` at
`p = 3`, the generalized decomposition number at `u` is the value at `u`. -/
example {C : Type v} [CommGroup C] [Finite C] (hC : IsPGroup p C) {u : C}
    (hdvd : ∀ c : centralizer {u}, p.Coprime (orderOf c) → orderOf c ∣ m) {ι : Type*}
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (σ : ∀ i, Representation k (centralizer {u}) (V i)) [∀ i, (σ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (π : Representation k (centralizer {u}) W), π.IsIrreducible → ∃ i, Nonempty (π.Equiv (σ i)))
    (χ : C →* Lˣ) (i : ι) :
    generalizedDecompositionNumber p τ hdvd σ h hcomp
      (ClassFunction.ofCharacter (ofLinearCharacter χ)) i = χ u := by
  rw [generalizedDecompositionNumber_of_isPGroup p τ hdvd σ h hcomp (hC.to_subgroup _)]
  simp

/-- The orthogonality relation for `C₃` at `p = 3` and `u = r`: the values `1, ζ, ζ²` of the three
characters at `r`, multiplied by their complex conjugates, sum to the Cartan invariant `3`. -/
example {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ∑ j ∈ Finset.range 3, ζ ^ j * (starRingEnd ℂ) (ζ ^ j) = 3 := by
  have hj (j : ℕ) : ζ ^ j * (starRingEnd ℂ) (ζ ^ j) = 1 := by
    rw [Complex.mul_conj', norm_pow, hζ.norm'_eq_one (by norm_num)]
    simp
  rw [Finset.sum_congr rfl fun j _ ↦ hj j]
  simp

/-- The conjugation in the orthogonality relation is needed: for `C₃` at `p = 3` and `u = r` the
squares of the generalized decomposition numbers sum to `0`. -/
example {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) : ∑ j ∈ Finset.range 3, ζ ^ j * ζ ^ j = 0 := by
  have h1 := hζ.geom_sum_eq_zero (by norm_num)
  have h3 := hζ.pow_eq_one
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 ⊢
  linear_combination h1 + ζ * h3

/-- The matrix for `C₂` at `p = 2`: rows the trivial and the nontrivial character, columns `1` and
the involution. -/
example : let Q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
    Q.transpose * Q = !![2, 0; 0, 2] ∧ Q.det = -2 := by
  decide

/-! ### The symmetric group `S₃` -/

/-- The centralizer of the `3`-cycle `ρ` in `S₃` is a `3`-group. -/
theorem isPGroup_centralizer_ρ : IsPGroup 3 (centralizer {ρ}) := fun g ↦
  ⟨1, Subtype.ext ((by decide +kernel : ∀ g : S₃, g * ρ = ρ * g → g ^ 3 ^ 1 = 1) g
    (mem_centralizer_singleton_iff.1 g.property).eq)⟩

/-- The centralizer of the transposition `s` in `S₃` is a `2`-group. -/
theorem isPGroup_centralizer_s : IsPGroup 2 (centralizer {s}) := fun g ↦
  ⟨1, Subtype.ext ((by decide +kernel : ∀ g : S₃, g * s = s * g → g ^ 2 ^ 1 = 1) g
    (mem_centralizer_singleton_iff.1 g.property).eq)⟩

section Three

variable [CharP k 3] (hdvd : ∀ c : centralizer {ρ}, Nat.Coprime 3 (orderOf c) → orderOf c ∣ m)
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] (σ : ∀ i, Representation k (centralizer {ρ}) (V i))
  [∀ i, (σ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (π : Representation k (centralizer {ρ}) W), π.IsIrreducible → ∃ i, Nonempty (π.Equiv (σ i)))

/-- **`S₃` at `p = 3` and `u = ρ`**: the generalized decomposition numbers of the trivial, sign and
standard characters are `1`, `1` and `-1`. -/
theorem generalizedDecompositionNumber_ρ (i : ι) :
    generalizedDecompositionNumber 3 τ hdvd σ h hcomp
        (ClassFunction.ofCharacter (trivial L S₃ L)) i = 1 ∧
      generalizedDecompositionNumber 3 τ hdvd σ h hcomp
        (ClassFunction.ofCharacter (ofLinearCharacter (signLinearCharacter L (Fin 3)))) i = 1 ∧
      generalizedDecompositionNumber 3 τ hdvd σ h hcomp
        (ClassFunction.ofCharacter (standardRepresentation L (Fin 3))) i = -1 := by
  simp only [generalizedDecompositionNumber_of_isPGroup 3 τ hdvd σ h hcomp isPGroup_centralizer_ρ,
    ClassFunction.ofCharacter_apply, char_standardRepresentation_fin_three, char_ofLinearCharacter]
  have h1 : ρ ≠ 1 := by decide
  have h2 : Equiv.Perm.sign ρ = 1 := by decide
  simp [h1, h2]

end Three

section Two

variable [CharP k 2] (hdvd : ∀ c : centralizer {s}, Nat.Coprime 2 (orderOf c) → orderOf c ∣ m)
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] (σ : ∀ i, Representation k (centralizer {s}) (V i))
  [∀ i, (σ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (π : Representation k (centralizer {s}) W), π.IsIrreducible → ∃ i, Nonempty (π.Equiv (σ i)))

/-- **`S₃` at `p = 2` and `u = s`**: the generalized decomposition numbers of the trivial, sign and
standard characters are `1`, `-1` and `0`. -/
theorem generalizedDecompositionNumber_s (i : ι) :
    generalizedDecompositionNumber 2 τ hdvd σ h hcomp
        (ClassFunction.ofCharacter (trivial L S₃ L)) i = 1 ∧
      generalizedDecompositionNumber 2 τ hdvd σ h hcomp
        (ClassFunction.ofCharacter (ofLinearCharacter (signLinearCharacter L (Fin 3)))) i = -1 ∧
      generalizedDecompositionNumber 2 τ hdvd σ h hcomp
        (ClassFunction.ofCharacter (standardRepresentation L (Fin 3))) i = 0 := by
  simp only [generalizedDecompositionNumber_of_isPGroup 2 τ hdvd σ h hcomp isPGroup_centralizer_s,
    ClassFunction.ofCharacter_apply, char_standardRepresentation_fin_three, char_ofLinearCharacter]
  have h1 : s ≠ 1 := by decide
  have h2 : Equiv.Perm.sign s = -1 := by decide
  simp [h1, h2]

end Two

end Numbers

/-- The matrix for `S₃` at `p = 3`: rows the trivial, sign and standard characters, columns the
trivial and sign Brauer characters at `1` and the trivial one at `ρ`. The blocks of `Qᵀ * Q` are the
Cartan matrices of `k[S₃]` and `k[C₃]`, of determinants `3` and `3`. -/
example : let Q : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 1; 0, 1, 1; 1, 1, -1]
    Q.transpose * Q = !![2, 1, 0; 1, 2, 0; 0, 0, 3] ∧ Q.det = -3 := by
  decide

/-- The matrix for `S₃` at `p = 2`: rows the trivial, sign and standard characters, columns the
trivial and two-dimensional Brauer characters at `1` and the trivial one at `s`. The blocks of
`Qᵀ * Q` are the Cartan matrices of `k[S₃]` and `k[C₂]`. -/
example : let Q : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 1; 1, 0, -1; 0, 1, 0]
    Q.transpose * Q = !![2, 0, 0; 0, 1, 0; 0, 0, 2] := by
  decide

end TauCeti.Examples.GeneralizedDecomposition
