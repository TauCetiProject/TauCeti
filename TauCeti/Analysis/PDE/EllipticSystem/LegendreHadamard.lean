/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.ConditionNumber
public import TauCeti.Analysis.PDE.Ellipticity.SymmetricPart
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive

/-!
# The Legendre and Legendre–Hadamard conditions for elliptic systems

A second-order system in divergence form, `−∂_α(A^{αβ}_{ij} ∂_β u^j) = f_i`, for `N` unknown
functions `u^i` of `d` variables `x_α`, has a coefficient tensor `A^{αβ}_{ij}`. With components
indexed by a finite type `κ` and coordinates by a finite type `ι`, it is a square matrix
`A : Matrix (κ × ι) (κ × ι) R` with `A (i, α) (j, β) = A^{αβ}_{ij}`, acting on gradient matrices
`ξ : κ × ι → R` by `A ξ : ξ = ξ ⬝ᵥ (A *ᵥ ξ)`. Two ellipticity conditions are in use, both written
inline as hypotheses:

* the **Legendre condition** with constant `λ`: `λ (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)` for every `ξ`;
* the **Legendre–Hadamard condition** with constant `λ`: the same inequality on the rank-one
  matrices `ζ ⊗ η = fun q => ζ q.1 * η q.2`, in the form
  `λ (∑ i, ζ i ^ 2) (∑ α, η α ^ 2) ≤ (ζ ⊗ η) ⬝ᵥ (A *ᵥ (ζ ⊗ η))`.

Scalar equations (`N = 1`) do not distinguish them, but systems do: the Legendre–Hadamard condition
is the one that controls the operator, while the Legendre condition is a property of the tensor
chosen to represent it.

This file develops the algebra of the two conditions, through the **symbol**
`A(η)_{ij} = A^{αβ}_{ij} η_α η_β` (`TauCeti.PDE.systemSymbol`).

## Main results

* `TauCeti.PDE.dotProduct_systemSymbol_mulVec`: `ζ' ⬝ᵥ (A(η) *ᵥ ζ)` is the form of `A` on the
  rank-one matrices `ζ' ⊗ η` and `ζ ⊗ η`, so the Legendre–Hadamard condition says
  `λ |ζ|² |η|² ≤ ζ ⬝ᵥ (A(η) *ᵥ ζ)`.
* `TauCeti.PDE.posSemidef_coefficientSymmetricPart_systemSymbol_sub_iff`: equivalently, the
  symmetric part of the symbol is at least `λ |η|²` times the identity.
* `TauCeti.PDE.systemSymbol_coefficientSymmetricPart`: the symbol of the symmetric part of `A`
  is the symmetric part of the symbol. Both conditions see only the symmetric part of `A`, by
  `TauCeti.PDE.dotProduct_coefficientSymmetricPart_mulVec`.
* `TauCeti.PDE.isUnit_systemSymbol` and `TauCeti.PDE.l2_opNorm_inv_systemSymbol_le`: under the
  Legendre–Hadamard condition with `λ > 0`, `A(η)` is invertible for `η ≠ 0`, with
  `‖A(η)⁻¹‖ ≤ (λ |η|²)⁻¹`.
* `TauCeti.PDE.legendreHadamard_of_legendre`: the Legendre condition implies the
  Legendre–Hadamard condition with the same constant, and
  `TauCeti.PDE.legendre_iff_legendreHadamard_of_subsingleton_left` and
  `TauCeti.PDE.legendre_iff_legendreHadamard_of_subsingleton_right`: for scalar equations
  (`N = 1`) and in one variable (`d = 1`) the two coincide, since every `ξ` has rank at most one.
* `TauCeti.PDE.systemSymbol_eq_zero_of_antisymm`: **null Lagrangians**. A tensor `T` with
  `T^{αβ}_{ij} = −T^{βα}_{ij}` has zero symbol, so `A` and `A + T` have the same symbol and the
  same Legendre–Hadamard constants.

## References

* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale (2012), Chapter 3.
-/

public section

open Matrix

namespace TauCeti.PDE

variable {ι κ R : Type*}

section Symbol

variable [Fintype ι] [CommSemiring R]

/-- The **symbol** `A(η)_{ij} = ∑_{α, β} A^{αβ}_{ij} η_α η_β` of a coefficient tensor
`A : Matrix (κ × ι) (κ × ι) R` of a second-order system at a covector `η`. -/
def systemSymbol (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) : Matrix κ κ R :=
  of fun i j => ∑ α, ∑ β, A (i, α) (j, β) * η α * η β

@[simp]
theorem systemSymbol_apply (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) (i j : κ) :
    systemSymbol A η i j = ∑ α, ∑ β, A (i, α) (j, β) * η α * η β :=
  (rfl)

@[simp]
theorem systemSymbol_zero (η : ι → R) : systemSymbol (0 : Matrix (κ × ι) (κ × ι) R) η = 0 := by
  ext; simp

@[simp]
theorem systemSymbol_add (A B : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol (A + B) η = systemSymbol A η + systemSymbol B η := by
  ext; simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem systemSymbol_smul (c : R) (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol (c • A) η = c • systemSymbol A η := by
  ext; simp [Finset.mul_sum, mul_assoc]

/-- The symbol of the transposed tensor `A^{βα}_{ji}` is the transposed symbol. -/
@[simp]
theorem systemSymbol_transpose (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol Aᵀ η = (systemSymbol A η)ᵀ := by
  ext i j
  simp only [systemSymbol_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem systemSymbol_zero_right (A : Matrix (κ × ι) (κ × ι) R) :
    systemSymbol A (0 : ι → R) = 0 := by
  ext; simp

/-- The symbol is homogeneous of degree two in the covector. -/
theorem systemSymbol_smul_right (A : Matrix (κ × ι) (κ × ι) R) (c : R) (η : ι → R) :
    systemSymbol A (c • η) = c ^ 2 • systemSymbol A η := by
  ext
  simp only [Matrix.smul_apply, systemSymbol_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section CommRing

variable {R : Type*} [CommRing R]

@[simp]
theorem systemSymbol_neg (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol (-A) η = -systemSymbol A η := by
  simpa using systemSymbol_smul (-1) A η

@[simp]
theorem systemSymbol_sub (A B : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol (A - B) η = systemSymbol A η - systemSymbol B η := by
  simp [sub_eq_add_neg]

end CommRing

variable [Fintype κ]

/-- The bilinear form of the symbol is the form of `A` on rank-one matrices:
`ζ' ⬝ᵥ (A(η) *ᵥ ζ) = (ζ' ⊗ η) ⬝ᵥ (A *ᵥ (ζ ⊗ η))`. In particular the Legendre–Hadamard condition
for `A` with constant `λ` says `λ |ζ|² |η|² ≤ ζ ⬝ᵥ (A(η) *ᵥ ζ)`. -/
theorem dotProduct_systemSymbol_mulVec (A : Matrix (κ × ι) (κ × ι) R) (ζ' ζ : κ → R)
    (η : ι → R) :
    ζ' ⬝ᵥ (systemSymbol A η *ᵥ ζ) =
      (fun q : κ × ι => ζ' q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  simp only [dotProduct, mulVec, systemSymbol_apply, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun β _ ↦ by ring

end Symbol

section Legendre

variable [CommSemiring R]

/-- The rank-one matrix `ζ ⊗ η` has `|ζ ⊗ η|² = |ζ|² |η|²`. -/
theorem dotProduct_rankOne_self [Fintype ι] [Fintype κ] (ζ : κ → R) (η : ι → R) :
    (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (fun q : κ × ι => ζ q.1 * η q.2) =
      (∑ i, ζ i ^ 2) * ∑ α, η α ^ 2 := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- With at most one component, every matrix `ξ : κ × ι → R` has rank at most one. -/
private theorem exists_eq_rankOne_of_subsingleton_left [Subsingleton κ] (ξ : κ × ι → R) :
    ∃ (ζ : κ → R) (η : ι → R), ξ = fun q => ζ q.1 * η q.2 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨0, 0, funext fun q ↦ isEmptyElim q.1⟩
  · obtain ⟨i₀⟩ := hκ
    refine ⟨1, fun α => ξ (i₀, α), funext fun q ↦ ?_⟩
    rw [Pi.one_apply, one_mul, ← Subsingleton.elim q.1 i₀]

/-- In one variable, every matrix `ξ : κ × ι → R` has rank at most one. -/
private theorem exists_eq_rankOne_of_subsingleton_right [Subsingleton ι] (ξ : κ × ι → R) :
    ∃ (ζ : κ → R) (η : ι → R), ξ = fun q => ζ q.1 * η q.2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, 0, funext fun q ↦ isEmptyElim q.2⟩
  · obtain ⟨α₀⟩ := hι
    refine ⟨fun i => ξ (i, α₀), 1, funext fun q ↦ ?_⟩
    rw [Pi.one_apply, mul_one, ← Subsingleton.elim q.2 α₀]

variable [Fintype ι] [Fintype κ] [LE R]

/-- The **Legendre condition** implies the **Legendre–Hadamard condition** with the same
constant, since `|ζ ⊗ η| = |ζ| |η|`. -/
theorem legendreHadamard_of_legendre {A : Matrix (κ × ι) (κ × ι) R} {lam : R}
    (hA : ∀ ξ : κ × ι → R, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) (ζ : κ → R) (η : ι → R) :
    lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  simpa only [dotProduct_rankOne_self, mul_assoc] using hA fun q => ζ q.1 * η q.2

private theorem legendre_iff_legendreHadamard_of_exists_rankOne {A : Matrix (κ × ι) (κ × ι) R}
    {lam : R} (h : ∀ ξ : κ × ι → R, ∃ (ζ : κ → R) (η : ι → R), ξ = fun q => ζ q.1 * η q.2) :
    (∀ ξ : κ × ι → R, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) ↔
      ∀ (ζ : κ → R) (η : ι → R), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  refine ⟨legendreHadamard_of_legendre, fun hA ξ ↦ ?_⟩
  obtain ⟨ζ, η, rfl⟩ := h ξ
  simpa only [dotProduct_rankOne_self, mul_assoc] using hA ζ η

/-- For a **scalar equation** (`N = 1`, or no unknowns at all) the Legendre and
Legendre–Hadamard conditions coincide. -/
theorem legendre_iff_legendreHadamard_of_subsingleton_left [Subsingleton κ]
    {A : Matrix (κ × ι) (κ × ι) R} {lam : R} :
    (∀ ξ : κ × ι → R, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) ↔
      ∀ (ζ : κ → R) (η : ι → R), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) :=
  legendre_iff_legendreHadamard_of_exists_rankOne exists_eq_rankOne_of_subsingleton_left

/-- In **one variable** (`d = 1`, or none) the Legendre and Legendre–Hadamard conditions
coincide. -/
theorem legendre_iff_legendreHadamard_of_subsingleton_right [Subsingleton ι]
    {A : Matrix (κ × ι) (κ × ι) R} {lam : R} :
    (∀ ξ : κ × ι → R, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) ↔
      ∀ (ζ : κ → R) (η : ι → R), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) :=
  legendre_iff_legendreHadamard_of_exists_rankOne exists_eq_rankOne_of_subsingleton_right

end Legendre

section NullLagrangian

variable [Fintype ι] [CommRing R] [NoZeroDivisors R] [CharZero R]

/-- **Null Lagrangians.** A tensor `T` antisymmetric in the coordinate indices,
`T^{αβ}_{ij} = −T^{βα}_{ij}`, has zero symbol. So `T(ζ ⊗ η) : (ζ ⊗ η) = 0`
(`TauCeti.PDE.dotProduct_systemSymbol_mulVec`), and `A` and `A + T` have the same symbol
(`TauCeti.PDE.systemSymbol_add`), hence the same Legendre–Hadamard constants. -/
theorem systemSymbol_eq_zero_of_antisymm {T : Matrix (κ × ι) (κ × ι) R}
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α)) (η : ι → R) :
    systemSymbol T η = 0 := by
  ext i j
  rw [systemSymbol_apply, Matrix.zero_apply, ← CharZero.eq_neg_self_iff,
    ← Finset.sum_neg_distrib]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hT i j α β]
  ring

end NullLagrangian

section Real

variable [Fintype ι]

/-- The symbol of the symmetric part `(A + Aᵀ) / 2` of the tensor `A` is the symmetric part of
the symbol. -/
@[simp]
theorem systemSymbol_coefficientSymmetricPart (A : Matrix (κ × ι) (κ × ι) ℝ) (η : ι → ℝ) :
    systemSymbol (coefficientSymmetricPart A) η = coefficientSymmetricPart (systemSymbol A η) := by
  simp [coefficientSymmetricPart_def]

variable [Fintype κ]

/-- The **Legendre–Hadamard condition** at `η` bounds the quadratic form of the symbol `A(η)`
below by `λ |η|² ‖ξ‖²` on `EuclideanSpace ℝ κ`. -/
private theorem mul_norm_sq_le_dotProduct_systemSymbol_mulVec {A : Matrix (κ × ι) (κ × ι) ℝ}
    {lam : ℝ} {η : ι → ℝ}
    (hA : ∀ ζ : κ → ℝ, lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (ξ : EuclideanSpace ℝ κ) :
    lam * (∑ α, η α ^ 2) * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (systemSymbol A η *ᵥ ξ) := by
  rw [dotProduct_systemSymbol_mulVec, EuclideanSpace.real_norm_sq_eq]
  linarith [hA ξ]

/-- The **Legendre–Hadamard condition** at the covector `η` says that the symmetric part of the
symbol `A(η)` is at least `λ |η|²` times the identity. -/
theorem posSemidef_coefficientSymmetricPart_systemSymbol_sub_iff [DecidableEq κ]
    (A : Matrix (κ × ι) (κ × ι) ℝ) (lam : ℝ) (η : ι → ℝ) :
    (coefficientSymmetricPart (systemSymbol A η) - (lam * ∑ α, η α ^ 2) • 1).PosSemidef ↔
      ∀ ζ : κ → ℝ, lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  have hsymm : (coefficientSymmetricPart (systemSymbol A η) -
      (lam * ∑ α, η α ^ 2) • 1).IsHermitian :=
    (coefficientSymmetricPart_isSymm _).sub (isSymm_one.smul (lam * ∑ α, η α ^ 2))
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hsymm]
  refine forall_congr' fun ζ ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_coefficientSymmetricPart_mulVec,
    dotProduct_systemSymbol_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    sub_nonneg]
  simp only [dotProduct, ← sq]
  rw [mul_right_comm]

/-- Under the **Legendre–Hadamard condition** with a positive constant, the symbol `A(η)` is
invertible at every nonzero covector `η`. -/
theorem isUnit_systemSymbol [DecidableEq κ] {A : Matrix (κ × ι) (κ × ι) ℝ} {lam : ℝ}
    (hlam : 0 < lam) {η : ι → ℝ}
    (hA : ∀ ζ : κ → ℝ, lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (hη : η ≠ 0) : IsUnit (systemSymbol A η) :=
  isUnit_of_quadratic_lower_bound
    (mul_pos hlam (by simpa using sum_norm_sq_pos hη : 0 < ∑ α, η α ^ 2))
    (mul_norm_sq_le_dotProduct_systemSymbol_mulVec hA)

open scoped Matrix.Norms.L2Operator in
/-- Under the **Legendre–Hadamard condition** with a positive constant `λ`, the inverse of the
symbol has `ℓ²` operator norm `‖A(η)⁻¹‖ ≤ (λ |η|²)⁻¹`. At `η = 0` both sides vanish. -/
theorem l2_opNorm_inv_systemSymbol_le [DecidableEq κ] {A : Matrix (κ × ι) (κ × ι) ℝ} {lam : ℝ}
    (hlam : 0 < lam) {η : ι → ℝ}
    (hA : ∀ ζ : κ → ℝ, lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2)) :
    ‖(systemSymbol A η)⁻¹‖ ≤ (lam * ∑ α, η α ^ 2)⁻¹ := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  exact l2_opNorm_inv_le_inv_of_le_dotProduct_mulVec
    (mul_pos hlam (by simpa using sum_norm_sq_pos hη : 0 < ∑ α, η α ^ 2))
    (mul_norm_sq_le_dotProduct_systemSymbol_mulVec hA)

end Real

end TauCeti.PDE
