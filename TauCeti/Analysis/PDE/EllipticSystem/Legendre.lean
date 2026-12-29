/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.PEquiv
public import TauCeti.Analysis.PDE.Ellipticity.SymmetricPart
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.ConditionNumber
import TauCeti.Analysis.Matrix.EuclideanLin.QuadraticForm
import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
import TauCeti.Data.Matrix.DotProduct

/-!
# The Legendre and Legendre–Hadamard conditions

A coefficient tensor of a second-order system for `N` unknown functions of `d` variables is a
matrix `A : Matrix (κ × ι) (κ × ι) R`, with `A (i, α) (j, β) = A^{αβ}_{ij}`, acting on matrices
`ξ : κ × ι → R`. It satisfies the **Legendre condition** with constant `λ` when
`λ (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)` for every `ξ`, and the **Legendre–Hadamard condition** with
constant `λ` when the same inequality holds for the rank-one matrices `ζ ⊗ η = (ζ_i η_α)`, written
`λ (∑ i, ζ i ^ 2) (∑ α, η α ^ 2) ≤ (ζ ⊗ η) ⬝ᵥ (A *ᵥ (ζ ⊗ η))`. Both conditions are written inline.
The **symbol** of `A` at `η` is the `N × N` matrix
`A(η)_{ij} = ∑_{α, β} A^{αβ}_{ij} η_α η_β` (`Matrix.systemSymbol`).

## Main results

* `Matrix.dotProduct_systemSymbol_mulVec`: `ζ ⬝ᵥ A(η) ζ' = (ζ ⊗ η) ⬝ᵥ A (ζ' ⊗ η)`. The symbol is
  additive and homogeneous in `A` (`Matrix.systemSymbol_add`, `Matrix.systemSymbol_smul`) and
  homogeneous of degree two in `η` (`Matrix.systemSymbol_smul_right`), and it is continuous in `η`
  (`Matrix.continuous_systemSymbol`). The symbol of `Aᵀ` is the
  transpose of the symbol (`Matrix.systemSymbol_transpose`), and for real `A` the symbol of the
  symmetric part of `A` is the symmetric part of the symbol
  (`Matrix.systemSymbol_coefficientSymmetricPart`).
* `Matrix.systemSymbol_eq_zero_of_antisymm`: **null Lagrangians**. A tensor `T` with
  `T^{αβ}_{ij} = −T^{βα}_{ij}` has zero symbol, so `A` and `A + T` have the same symbol and the
  same Legendre–Hadamard constants.
* `TauCeti.PDE.legendreHadamard_of_legendre`: the Legendre condition implies the
  Legendre–Hadamard condition with the same constant; conversely when every matrix has rank at
  most one (`TauCeti.PDE.legendre_of_legendreHadamard_of_forall_exists_eq`), so that the two
  coincide for one unknown (`TauCeti.PDE.legendre_iff_legendreHadamard_of_subsingleton_left`) and
  for one variable (`TauCeti.PDE.legendre_iff_legendreHadamard_of_subsingleton_right`).
* `TauCeti.PDE.legendreHadamard_iff_systemSymbol`: the Legendre–Hadamard condition says that
  `ζ ⬝ᵥ A(η) ζ ≥ λ |ζ|² |η|²`, so the symbol satisfies the Legendre condition on `R^N` with
  constant `λ |η|²` (`TauCeti.PDE.le_dotProduct_systemSymbol_mulVec`); for real `A`, the
  Legendre–Hadamard condition at `η` says that the symmetric part of `A(η)` is at least `λ |η|²`
  times the identity
  (`TauCeti.PDE.posSemidef_coefficientSymmetricPart_systemSymbol_sub_iff`). For real `A` and
  `λ > 0` it is invertible at `η ≠ 0` (`TauCeti.PDE.isUnit_det_systemSymbol`), and
  `‖A(η)⁻¹‖ ≤ (λ |η|²)⁻¹` in the Euclidean operator norm
  (`TauCeti.PDE.l2_opNorm_inv_systemSymbol_le`), for every `η`.
* `TauCeti.PDE.legendreHadamard_complex`: for a real `A`, the Legendre–Hadamard condition with
  constant `λ` gives `Re ((ζ ⊗ η)^* A (ζ ⊗ η)) ≥ λ |ζ|² |η|²` for complex `ζ` and real `η`, by
  applying it to the real and imaginary parts of `ζ`.
* `TauCeti.PDE.legendre_iff_of_coefficientSymmetricPart_eq` and
  `TauCeti.PDE.legendreHadamard_iff_of_coefficientSymmetricPart_eq`: for real `A`, both
  conditions depend only on the symmetric part `(A + Aᵀ) / 2` of `A`.
* `TauCeti.PDE.isotropicTensor`: the isotropic tensor `C ξ = λ (tr ξ) I + μ (ξ + ξᵀ)` with Lamé
  constants `λ`, `μ`, whose quadratic form is `λ (tr ξ)² + μ ∑ ξ_{iα} (ξ_{iα} + ξ_{αi})`
  (`TauCeti.PDE.dotProduct_isotropicTensor_mulVec`), which is `λ (tr ξ)² + 2μ |(ξ + ξᵀ)/2|²` when
  `2` is invertible (`TauCeti.PDE.dotProduct_isotropicTensor_mulVec_eq_symmetricPart`). Its
  entries are given by `TauCeti.PDE.isotropicTensor_apply`, and it is symmetric
  (`TauCeti.PDE.isotropicTensor_transpose`).
  On rank-one matrices it is `(λ + μ)(ζ ⬝ᵥ η)² + μ |ζ|² |η|²`, and its symbol is
  `μ |η|² I + (λ + μ) η ηᵀ` (`TauCeti.PDE.systemSymbol_isotropicTensor`), with eigenvalue
  `(λ + 2μ) |η|²` on `η` (`TauCeti.PDE.systemSymbol_isotropicTensor_mulVec_self`) and `μ |η|²` on
  the vectors orthogonal to `η`
  (`TauCeti.PDE.systemSymbol_isotropicTensor_mulVec_of_dotProduct_eq_zero`).
* `TauCeti.PDE.isotropicTensor_legendreHadamard_iff`: over a linearly ordered commutative ring, in
  dimension `d ≥ 2` the isotropic tensor
  satisfies the Legendre–Hadamard condition with constant `c` exactly when
  `c ≤ min μ (λ + 2μ)`, so with a positive constant exactly when `μ > 0` and `λ + 2μ > 0`
  (`TauCeti.PDE.isotropicTensor_exists_pos_legendreHadamard_iff`), while it satisfies the Legendre
  condition with no positive constant (`TauCeti.PDE.isotropicTensor_legendre_nonpos`), since its
  quadratic form vanishes on antisymmetric matrices. In dimension one both conditions say
  `c ≤ λ + 2μ` (`TauCeti.PDE.isotropicTensor_legendreHadamard_iff_of_unique`,
  `TauCeti.PDE.isotropicTensor_legendre_iff_of_unique`).

## References

* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, 2012, Chapter 3.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {R κ ι : Type*} [Fintype ι]

/-! ### The symbol of a coefficient tensor -/

section Symbol

variable [CommSemiring R]

/-- The symbol `A(η)_{ij} = ∑_{α, β} A^{αβ}_{ij} η_α η_β` of a coefficient tensor
`A : Matrix (κ × ι) (κ × ι) R` at the covector `η`. -/
def systemSymbol (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) : Matrix κ κ R :=
  Matrix.of fun i j => ∑ α, ∑ β, A (i, α) (j, β) * η α * η β

/-- The entries of the symbol. -/
@[simp]
theorem systemSymbol_apply (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) (i j : κ) :
    systemSymbol A η i j = ∑ α, ∑ β, A (i, α) (j, β) * η α * η β :=
  (rfl)

/-- The symbol at `η = 0` vanishes. -/
@[simp]
theorem systemSymbol_zero_right (A : Matrix (κ × ι) (κ × ι) R) : systemSymbol A 0 = 0 := by
  ext i j
  simp

/-- The symbol of the zero tensor vanishes. -/
@[simp]
theorem systemSymbol_zero_left (η : ι → R) :
    systemSymbol (0 : Matrix (κ × ι) (κ × ι) R) η = 0 := by
  ext i j
  simp

/-- The symbol is additive in the tensor. -/
@[simp]
theorem systemSymbol_add (A B : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol (A + B) η = systemSymbol A η + systemSymbol B η := by
  ext i j
  simp [add_mul, Finset.sum_add_distrib]

/-- The symbol is homogeneous in the tensor. -/
@[simp]
theorem systemSymbol_smul (c : R) (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol (c • A) η = c • systemSymbol A η := by
  ext i j
  simp [Finset.mul_sum, mul_assoc]

/-- The symbol is homogeneous of degree two in the covector: `A(c η) = c² A(η)`. -/
@[simp]
theorem systemSymbol_smul_right (A : Matrix (κ × ι) (κ × ι) R) (c : R) (η : ι → R) :
    systemSymbol A (c • η) = c ^ 2 • systemSymbol A η := by
  ext i j
  simp [Finset.mul_sum, sq, mul_assoc, mul_left_comm]

/-- The symbol of the transposed tensor is the transpose of the symbol. -/
theorem systemSymbol_transpose (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol Aᵀ η = (systemSymbol A η)ᵀ := by
  ext i j
  simp only [systemSymbol_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- The symbol is continuous in the covector. -/
@[fun_prop]
theorem continuous_systemSymbol [TopologicalSpace R] [IsTopologicalSemiring R]
    (A : Matrix (κ × ι) (κ × ι) R) : Continuous (systemSymbol A) :=
  continuous_matrix fun i j => by
    simp only [systemSymbol_apply]
    fun_prop

variable [Fintype κ]

/-- The bilinear form of the symbol at `(ζ, ζ')` is the bilinear form of the tensor at the
rank-one matrices `ζ ⊗ η` and `ζ' ⊗ η`: `ζ ⬝ᵥ A(η) ζ' = (ζ ⊗ η) ⬝ᵥ A (ζ' ⊗ η)`. -/
theorem dotProduct_systemSymbol_mulVec (A : Matrix (κ × ι) (κ × ι) R) (ζ ζ' : κ → R)
    (η : ι → R) :
    ζ ⬝ᵥ (systemSymbol A η *ᵥ ζ') =
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ' q.1 * η q.2) := by
  simp only [dotProduct, mulVec, systemSymbol_apply, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun β _ => ?_
  ring

/-- The entries of the symbol are values of the bilinear form of the tensor at rank-one
matrices: `A(η)_{ij} = (e_i ⊗ η) ⬝ᵥ A (e_j ⊗ η)`. -/
theorem systemSymbol_apply_eq_dotProduct [DecidableEq κ] (A : Matrix (κ × ι) (κ × ι) R)
    (η : ι → R) (i j : κ) :
    systemSymbol A η i j = (fun q : κ × ι => (Pi.single i 1 : κ → R) q.1 * η q.2) ⬝ᵥ
      (A *ᵥ fun q : κ × ι => (Pi.single j 1 : κ → R) q.1 * η q.2) := by
  rw [← dotProduct_systemSymbol_mulVec, mulVec_single_one, single_one_dotProduct, col_apply]

end Symbol

section CommRing

variable [CommRing R]

/-- The symbol is additive in the tensor: it commutes with negation. -/
@[simp]
theorem systemSymbol_neg (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol (-A) η = -systemSymbol A η := by
  simpa using systemSymbol_smul (-1) A η

/-- The symbol is additive in the tensor: it commutes with subtraction. -/
@[simp]
theorem systemSymbol_sub (A B : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol (A - B) η = systemSymbol A η - systemSymbol B η := by
  simp [sub_eq_add_neg]

/-- The symbol is even in the covector. -/
@[simp]
theorem systemSymbol_neg_right (A : Matrix (κ × ι) (κ × ι) R) (η : ι → R) :
    systemSymbol A (-η) = systemSymbol A η := by
  simpa using systemSymbol_smul_right A (-1) η

/-- **Null Lagrangians.** A tensor `T` antisymmetric in the coordinate indices,
`T^{αβ}_{ij} = −T^{βα}_{ij}`, has zero symbol. So `T(ζ ⊗ η) : (ζ ⊗ η) = 0`
(`Matrix.dotProduct_systemSymbol_mulVec`), and `A` and `A + T` have the same symbol
(`Matrix.systemSymbol_add`), hence the same Legendre–Hadamard constants. -/
theorem systemSymbol_eq_zero_of_antisymm [NoZeroDivisors R] [CharZero R]
    {T : Matrix (κ × ι) (κ × ι) R} (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α))
    (η : ι → R) : systemSymbol T η = 0 := by
  ext i j
  rw [systemSymbol_apply, Matrix.zero_apply, ← CharZero.eq_neg_self_iff,
    ← Finset.sum_neg_distrib]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hT i j α β]
  ring

end CommRing

/-- The symbol of the symmetric part `(A + Aᵀ) / 2` of a real tensor is the symmetric part of
the symbol. -/
theorem systemSymbol_coefficientSymmetricPart (A : Matrix (κ × ι) (κ × ι) ℝ) (η : ι → ℝ) :
    systemSymbol (TauCeti.PDE.coefficientSymmetricPart A) η =
      TauCeti.PDE.coefficientSymmetricPart (systemSymbol A η) := by
  rw [TauCeti.PDE.coefficientSymmetricPart_def, TauCeti.PDE.coefficientSymmetricPart_def,
    systemSymbol_smul, systemSymbol_add, systemSymbol_transpose]

end Matrix

namespace TauCeti.PDE

variable {R κ ι : Type*} [Fintype ι]

/-! ### The two conditions -/

section Conditions

variable [Fintype κ] [CommSemiring R]

variable [LE R]

/-- The Legendre condition with constant `λ` implies the Legendre–Hadamard condition with the
same constant, since `|ζ ⊗ η|² = |ζ|² |η|²`. -/
theorem legendreHadamard_of_legendre {A : Matrix (κ × ι) (κ × ι) R} {lam : R}
    (hA : ∀ ξ : κ × ι → R, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) (ζ : κ → R) (η : ι → R) :
    lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  have h := hA fun q => ζ q.1 * η q.2
  rwa [mul_dotProduct_mul, dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq, ← mul_assoc]
    at h

/-- If every matrix `ξ : κ × ι → R` has rank at most one, the Legendre–Hadamard condition with
constant `λ` implies the Legendre condition with the same constant. -/
theorem legendre_of_legendreHadamard_of_forall_exists_eq {A : Matrix (κ × ι) (κ × ι) R}
    {lam : R} (hrank : ∀ ξ : κ × ι → R, ∃ (ζ : κ → R) (η : ι → R), ξ = fun q => ζ q.1 * η q.2)
    (hA : ∀ (ζ : κ → R) (η : ι → R), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (ξ : κ × ι → R) : lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ) := by
  obtain ⟨ζ, η, rfl⟩ := hrank ξ
  rw [mul_dotProduct_mul, dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq, ← mul_assoc]
  exact hA ζ η

/-- For a single unknown (`N = 1`, or no unknown at all) the Legendre and Legendre–Hadamard
conditions coincide, since every `1 × d` matrix has rank at most one. -/
theorem legendre_iff_legendreHadamard_of_subsingleton_left [Subsingleton κ]
    {A : Matrix (κ × ι) (κ × ι) R} {lam : R} :
    (∀ ξ : κ × ι → R, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) ↔
      ∀ (ζ : κ → R) (η : ι → R), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  refine ⟨legendreHadamard_of_legendre, legendre_of_legendreHadamard_of_forall_exists_eq ?_⟩
  intro ξ
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ => 1, fun _ => 1, funext fun q => isEmptyElim q.1⟩
  · exact ⟨fun _ => 1, fun α => ξ (i₀, α), funext fun ⟨i, α⟩ => by
      rw [one_mul, Subsingleton.elim i i₀]⟩

/-- For a single variable (`d = 1`, or no variable at all) the Legendre and Legendre–Hadamard
conditions coincide, since every `N × 1` matrix has rank at most one. -/
theorem legendre_iff_legendreHadamard_of_subsingleton_right [Subsingleton ι]
    {A : Matrix (κ × ι) (κ × ι) R} {lam : R} :
    (∀ ξ : κ × ι → R, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) ↔
      ∀ (ζ : κ → R) (η : ι → R), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  refine ⟨legendreHadamard_of_legendre, legendre_of_legendreHadamard_of_forall_exists_eq ?_⟩
  intro ξ
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨α₀⟩⟩
  · exact ⟨fun _ => 1, fun _ => 1, funext fun q => isEmptyElim q.2⟩
  · exact ⟨fun i => ξ (i, α₀), fun _ => 1, funext fun ⟨i, α⟩ => by
      rw [mul_one, Subsingleton.elim α α₀]⟩

/-- The Legendre–Hadamard condition with constant `λ` says that the quadratic form of the
symbol satisfies `ζ ⬝ᵥ A(η) ζ ≥ λ |ζ|² |η|²`. -/
theorem legendreHadamard_iff_systemSymbol {A : Matrix (κ × ι) (κ × ι) R} {lam : R} :
    (∀ (ζ : κ → R) (η : ι → R), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2)) ↔
      ∀ (ζ : κ → R) (η : ι → R),
        lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤ ζ ⬝ᵥ (systemSymbol A η *ᵥ ζ) := by
  simp only [dotProduct_systemSymbol_mulVec]

/-- Under the Legendre–Hadamard condition with constant `λ`, the symbol at `η` satisfies the
Legendre condition on `R^N` with constant `λ |η|²`. -/
theorem le_dotProduct_systemSymbol_mulVec {A : Matrix (κ × ι) (κ × ι) R} {lam : R}
    (hA : ∀ (ζ : κ → R) (η : ι → R), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (η : ι → R) (ζ : κ → R) :
    lam * (∑ α, η α ^ 2) * (ζ ⬝ᵥ ζ) ≤ ζ ⬝ᵥ (systemSymbol A η *ᵥ ζ) := by
  rw [dotProduct_self_eq_sum_sq, mul_right_comm]
  exact legendreHadamard_iff_systemSymbol.1 hA ζ η

end Conditions

/-! ### Invertibility of the symbol -/

section Invertibility

variable [Fintype κ] {A : Matrix (κ × ι) (κ × ι) ℝ} {lam : ℝ}

/-- Under the Legendre–Hadamard condition with constant `λ > 0`, the symbol `A(η)` is invertible
at every `η ≠ 0`. -/
theorem isUnit_det_systemSymbol [DecidableEq κ] (hlam : 0 < lam)
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    {η : ι → ℝ} (hη : η ≠ 0) : IsUnit (systemSymbol A η).det := by
  have hη' : 0 < ∑ α, η α ^ 2 := dotProduct_self_eq_sum_sq η ▸ dotProduct_self_pos_iff.2 hη
  refine (isUnit_iff_isUnit_det _).1 (isUnit_of_quadratic_lower_bound (mul_pos hlam hη') ?_)
  intro ξ
  rw [EuclideanSpace.real_norm_sq_eq, ← dotProduct_self_eq_sum_sq ξ.ofLp]
  exact le_dotProduct_systemSymbol_mulVec hA η ξ.ofLp

/-- Under the Legendre–Hadamard condition with constant `λ > 0`, the inverse of the symbol has
Euclidean operator norm `‖A(η)⁻¹‖ ≤ (λ |η|²)⁻¹`. At `η = 0` both sides are `0`. -/
theorem l2_opNorm_inv_systemSymbol_le [DecidableEq κ] (hlam : 0 < lam)
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (η : ι → ℝ) : ‖(systemSymbol A η)⁻¹‖ ≤ (lam * ∑ α, η α ^ 2)⁻¹ := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  have hη' : 0 < ∑ α, η α ^ 2 := dotProduct_self_eq_sum_sq η ▸ dotProduct_self_pos_iff.2 hη
  exact l2_opNorm_inv_le_inv_of_forall_mul_norm_le _ (mul_pos hlam hη')
    (mul_norm_le_norm_toEuclideanLin_of_le_dotProduct_mulVec
      (le_dotProduct_systemSymbol_mulVec hA η))

end Invertibility

/-! ### Complex rank-one matrices -/

section Complex

open scoped ComplexConjugate

variable [Fintype κ] {A : Matrix (κ × ι) (κ × ι) ℝ} {lam : ℝ}

/-- **The Legendre–Hadamard condition on complex rank-one matrices.** If a real tensor `A`
satisfies the Legendre–Hadamard condition with constant `λ`, then for every `ζ ∈ ℂ^N` and
`η ∈ ℝ^d`, `Re ((ζ ⊗ η)^* A (ζ ⊗ η)) ≥ λ |ζ|² |η|²`: the real and imaginary parts of `ζ` contribute
separately. -/
theorem legendreHadamard_complex
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (ζ : κ → ℂ) (η : ι → ℝ) :
    lam * (∑ i, ‖ζ i‖ ^ 2) * (∑ α, η α ^ 2) ≤
      ∑ q, ∑ q', A q q' * (conj (ζ q.1 * η q.2) * (ζ q'.1 * η q'.2)).re := by
  have h := add_le_add (hA (fun i => (ζ i).re) η) (hA (fun i => (ζ i).im) η)
  convert h using 1
  · simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, Finset.sum_add_distrib]
    ring
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring

end Complex

/-! ### Dependence on the symmetric part -/

section SymmetricPart

/-- The Legendre condition `λ (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)` depends only on the symmetric part
`(A + Aᵀ) / 2` of the square matrix `A`, which may be a coefficient tensor (indexed by `κ × ι`) or
its symbol at a covector (indexed by `κ`). -/
theorem legendre_iff_of_coefficientSymmetricPart_eq {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : coefficientSymmetricPart A = coefficientSymmetricPart B) {lam : ℝ} :
    (∀ ξ : n → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) ↔
      ∀ ξ : n → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (B *ᵥ ξ) := by
  simp only [← dotProduct_coefficientSymmetricPart_mulVec A,
    ← dotProduct_coefficientSymmetricPart_mulVec B, h]

/-- The Legendre–Hadamard condition depends only on the symmetric part `(A + Aᵀ) / 2` of the
tensor. -/
theorem legendreHadamard_iff_of_coefficientSymmetricPart_eq [Fintype κ]
    {A B : Matrix (κ × ι) (κ × ι) ℝ}
    (h : coefficientSymmetricPart A = coefficientSymmetricPart B) {lam : ℝ} :
    (∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2)) ↔
      ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (B *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  simp only [← dotProduct_coefficientSymmetricPart_mulVec A,
    ← dotProduct_coefficientSymmetricPart_mulVec B, h]

/-- The Legendre–Hadamard condition at the covector `η` says that the symmetric part of the
symbol `A(η)` is at least `λ |η|²` times the identity. -/
theorem posSemidef_coefficientSymmetricPart_systemSymbol_sub_iff [Fintype κ] [DecidableEq κ]
    (A : Matrix (κ × ι) (κ × ι) ℝ) (lam : ℝ) (η : ι → ℝ) :
    (coefficientSymmetricPart (systemSymbol A η) - (lam * ∑ α, η α ^ 2) • 1).PosSemidef ↔
      ∀ ζ : κ → ℝ, lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  have hsymm : (coefficientSymmetricPart (systemSymbol A η) -
      (lam * ∑ α, η α ^ 2) • 1).IsHermitian :=
    (coefficientSymmetricPart_isSymm _).sub (isSymm_one.smul (lam * ∑ α, η α ^ 2))
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hsymm]
  refine forall_congr' fun ζ => ?_
  have hid : ζ ⬝ᵥ (((lam * ∑ α, η α ^ 2) • 1 : Matrix κ κ ℝ) *ᵥ ζ) =
      lam * (∑ i, ζ i ^ 2) * ∑ α, η α ^ 2 := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_self_eq_sum_sq, smul_eq_mul]
    ring
  simp only [star_trivial, sub_mulVec, dotProduct_sub, hid, sub_nonneg,
    dotProduct_coefficientSymmetricPart_mulVec, dotProduct_systemSymbol_mulVec]

end SymmetricPart

/-! ### The isotropic tensor -/

section Isotropic

variable [DecidableEq ι]

section CommSemiring

variable [CommSemiring R]

/-- The isotropic tensor with Lamé constants `λ` and `μ`, acting on `ξ : ι × ι → R` by
`C ξ = λ (tr ξ) I + μ (ξ + ξᵀ)`: its entries are
`C^{αβ}_{ij} = λ δ_{iα} δ_{jβ} + μ (δ_{ij} δ_{αβ} + δ_{iβ} δ_{jα})`. -/
def isotropicTensor (lam mu : R) : Matrix (ι × ι) (ι × ι) R :=
  lam • vecMulVec (fun q : ι × ι => if q.1 = q.2 then 1 else 0)
      (fun q : ι × ι => if q.1 = q.2 then 1 else 0) +
    mu • (1 + Equiv.Perm.permMatrix R (Equiv.prodComm ι ι))

omit [Fintype ι] in
/-- The entries `C^{αβ}_{ij} = λ δ_{iα} δ_{jβ} + μ (δ_{ij} δ_{αβ} + δ_{iβ} δ_{jα})` of the
isotropic tensor. -/
@[simp]
theorem isotropicTensor_apply (lam mu : R) (i α j β : ι) :
    isotropicTensor lam mu (i, α) (j, β) =
      lam * (if i = α ∧ j = β then 1 else 0) +
        mu * ((if i = j ∧ α = β then 1 else 0) + (if i = β ∧ α = j then 1 else 0)) := by
  simp [isotropicTensor, Matrix.one_apply, vecMulVec_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, mul_add, ← ite_and, and_comm]

omit [Fintype ι] in
/-- The isotropic tensor is symmetric: `C^{αβ}_{ij} = C^{βα}_{ji}`. -/
@[simp]
theorem isotropicTensor_transpose (lam mu : R) :
    (isotropicTensor lam mu : Matrix (ι × ι) (ι × ι) R)ᵀ = isotropicTensor lam mu := by
  simp [isotropicTensor, transpose_permMatrix, Equiv.Perm.inv_def, Equiv.prodComm_symm]

/-- The action `C ξ = λ (tr ξ) I + μ (ξ + ξᵀ)` of the isotropic tensor. -/
theorem isotropicTensor_mulVec (lam mu : R) (ξ : ι × ι → R) :
    isotropicTensor lam mu *ᵥ ξ =
      fun q => (if q.1 = q.2 then lam * ∑ i, ξ (i, i) else 0) + mu * (ξ q + ξ q.swap) := by
  simp only [isotropicTensor, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
    PEquiv.toMatrix_toPEquiv_mulVec]
  ext q
  simp [dotProduct, Fintype.sum_prod_type, mul_add]

/-- The quadratic form of the isotropic tensor, `λ (tr ξ)² + μ ∑ ξ_{iα} (ξ_{iα} + ξ_{αi})`, which
is `λ (tr ξ)² + 2μ |(ξ + ξᵀ) / 2|²` when `2` is invertible. -/
theorem dotProduct_isotropicTensor_mulVec (lam mu : R) (ξ : ι × ι → R) :
    ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ) =
      lam * (∑ i, ξ (i, i)) ^ 2 + mu * ∑ q, ξ q * (ξ q + ξ q.swap) := by
  have h₁ : (ξ ⬝ᵥ fun q => if q.1 = q.2 then lam * ∑ i, ξ (i, i) else 0) =
      lam * (∑ i, ξ (i, i)) ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.sum_mul]
    ring
  have hC : isotropicTensor lam mu *ᵥ ξ =
      (fun q => if q.1 = q.2 then lam * ∑ i, ξ (i, i) else 0) +
        mu • fun q => ξ q + ξ q.swap := by
    ext q
    simp [isotropicTensor_mulVec]
  rw [hC, dotProduct_add, dotProduct_smul, h₁, smul_eq_mul, dotProduct]

/-- On rank-one matrices the isotropic tensor gives
`(ζ ⊗ η) ⬝ᵥ C (ζ ⊗ η) = (λ + μ) (ζ ⬝ᵥ η)² + μ |ζ|² |η|²`. -/
theorem rankOne_dotProduct_isotropicTensor_mulVec (lam mu : R) (ζ η : ι → R) :
    (fun q : ι × ι => ζ q.1 * η q.2) ⬝ᵥ
        (isotropicTensor lam mu *ᵥ fun q : ι × ι => ζ q.1 * η q.2) =
      (lam + mu) * (ζ ⬝ᵥ η) ^ 2 + mu * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) := by
  have htr : ∑ i, ζ i * η i = ζ ⬝ᵥ η := by rw [dotProduct]
  have hswap : ∑ q : ι × ι, ζ q.1 * η q.2 * (ζ q.2 * η q.1) = (ζ ⬝ᵥ η) ^ 2 := by
    have h := mul_dotProduct_mul ζ η η ζ
    rw [dotProduct_comm η ζ, ← sq, dotProduct] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hself := (mul_dotProduct_mul ζ ζ η η).trans (by rw [dotProduct_self_eq_sum_sq,
    dotProduct_self_eq_sum_sq])
  rw [dotProduct] at hself
  rw [dotProduct_isotropicTensor_mulVec]
  simp only [Prod.fst_swap, Prod.snd_swap, mul_add, Finset.sum_add_distrib, hswap, hself, htr]
  ring

/-- The symbol of the isotropic tensor is `C(η) = μ |η|² I + (λ + μ) η ηᵀ`. -/
theorem systemSymbol_isotropicTensor (lam mu : R) (η : ι → R) :
    systemSymbol (isotropicTensor lam mu) η =
      (mu * ∑ α, η α ^ 2) • (1 : Matrix ι ι R) + (lam + mu) • vecMulVec η η := by
  ext i j
  simp [add_mul, mul_add, Finset.sum_add_distrib, ite_and, Matrix.one_apply, vecMulVec_apply, sq,
    Finset.mul_sum, mul_assoc]
  ring

/-- The symbol `C(η)` of the isotropic tensor multiplies `η` itself by `(λ + 2μ) |η|²`, its
longitudinal eigenvalue when `η ≠ 0`. -/
theorem systemSymbol_isotropicTensor_mulVec_self (lam mu : R) (η : ι → R) :
    systemSymbol (isotropicTensor lam mu) η *ᵥ η =
      ((lam + 2 * mu) * ∑ α, η α ^ 2) • η := by
  ext i
  simp [systemSymbol_isotropicTensor, add_mulVec, smul_mulVec, vecMulVec_mulVec,
    dotProduct_self_eq_sum_sq]
  ring

/-- The symbol `C(η)` of the isotropic tensor multiplies every vector `ζ` orthogonal to `η` by
`μ |η|²`, its transverse eigenvalue when there is such a `ζ ≠ 0`. -/
theorem systemSymbol_isotropicTensor_mulVec_of_dotProduct_eq_zero (lam mu : R) {η ζ : ι → R}
    (h : η ⬝ᵥ ζ = 0) :
    systemSymbol (isotropicTensor lam mu) η *ᵥ ζ = (mu * ∑ α, η α ^ 2) • ζ := by
  simp [systemSymbol_isotropicTensor, add_mulVec, smul_mulVec, vecMulVec_mulVec, h]

end CommSemiring

/-- The quadratic form of the isotropic tensor vanishes on the antisymmetric matrices
`ω - ωᵀ`. -/
theorem dotProduct_isotropicTensor_mulVec_sub_swap [CommRing R] (lam mu : R)
    (ω : ι × ι → R) :
    (fun q => ω q - ω q.swap) ⬝ᵥ (isotropicTensor lam mu *ᵥ fun q => ω q - ω q.swap) = 0 := by
  simp [dotProduct_isotropicTensor_mulVec]

/-- When `2` is invertible, the quadratic form of the isotropic tensor is
`λ (tr ξ)² + 2μ |(ξ + ξᵀ) / 2|²`. -/
theorem dotProduct_isotropicTensor_mulVec_eq_symmetricPart [Field R] [NeZero (2 : R)]
    (lam mu : R) (ξ : ι × ι → R) :
    ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ) =
      lam * (∑ i, ξ (i, i)) ^ 2 + 2 * mu * ∑ q, ((ξ q + ξ q.swap) / 2) ^ 2 := by
  have hswap : ∑ q : ι × ι, ξ q.swap ^ 2 = ∑ q, ξ q ^ 2 :=
    Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun _ => rfl
  have hpt (q : ι × ι) : 2 * ((ξ q + ξ q.swap) / 2) ^ 2 =
      ξ q * (ξ q + ξ q.swap) + (ξ q.swap ^ 2 - ξ q ^ 2) / 2 := by
    field_simp
    ring
  have hsum : ∑ q, ξ q * (ξ q + ξ q.swap) = 2 * ∑ q, ((ξ q + ξ q.swap) / 2) ^ 2 := by
    simp only [Finset.mul_sum, hpt, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_sub_distrib, hswap, sub_self, zero_div, add_zero]
  rw [dotProduct_isotropicTensor_mulVec, hsum, mul_left_comm, mul_assoc]

omit [Fintype ι] in
/-- The difference of the two tensors for the Lamé operator is antisymmetric in the
spatial indices. -/
theorem isotropicTensor_sub_antisymm [CommRing R] (lam mu : R) (i j α β : ι) :
    (isotropicTensor lam mu - (mu • 1 + isotropicTensor (lam + mu) 0) :
      Matrix (ι × ι) (ι × ι) R) (i, α) (j, β) =
      -(isotropicTensor lam mu - (mu • 1 + isotropicTensor (lam + mu) 0) :
        Matrix (ι × ι) (ι × ι) R) (i, β) (j, α) := by
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, isotropicTensor_apply, smul_eq_mul, eq_comm (a := j)]
  ring

/-- The quadratic form of the alternative Lamé tensor is `μ |ξ|² + (λ + μ) (tr ξ)²`. -/
theorem dotProduct_smul_one_add_isotropicTensor_mulVec [CommSemiring R] (lam mu : R)
    (ξ : ι × ι → R) :
    ξ ⬝ᵥ ((mu • 1 + isotropicTensor (lam + mu) 0) *ᵥ ξ) =
      mu * (ξ ⬝ᵥ ξ) + (lam + mu) * (∑ i, ξ (i, i)) ^ 2 := by
  simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_isotropicTensor_mulVec]

/-- If `λ + μ ≥ 0`, the alternative Lamé tensor satisfies the Legendre bound with constant `μ`.
For `μ > 0` and dimension at least two this distinguishes it from the isotropic tensor
by `isotropicTensor_legendre_nonpos`. -/
theorem smul_one_add_isotropicTensor_legendre [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {lam mu : R} (h : 0 ≤ lam + mu) (ξ : ι × ι → R) :
    mu * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ ((mu • 1 + isotropicTensor (lam + mu) 0) *ᵥ ξ) := by
  rw [dotProduct_smul_one_add_isotropicTensor_mulVec]
  exact le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _))

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {lam mu c : R}

/-- In dimension `d ≥ 2` the isotropic tensor satisfies the Legendre–Hadamard condition with
constant `c` exactly when `c ≤ min μ (λ + 2μ)`. -/
theorem isotropicTensor_legendreHadamard_iff [Nontrivial ι] :
    (∀ ζ η : ι → R, c * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : ι × ι => ζ q.1 * η q.2) ⬝ᵥ
        (isotropicTensor lam mu *ᵥ fun q : ι × ι => ζ q.1 * η q.2)) ↔
      c ≤ min mu (lam + 2 * mu) := by
  simp only [rankOne_dotProduct_isotropicTensor_mulVec]
  constructor
  · intro h
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have h₁ : c ≤ (lam + mu) + mu := by
      simpa [Pi.single_apply] using h (Pi.single i 1) (Pi.single i 1)
    have h₂ : c ≤ mu := by
      simpa [Pi.single_apply, hij] using h (Pi.single i 1) (Pi.single j 1)
    exact le_min h₂ (by linarith)
  · intro h ζ η
    have hcs := dotProduct_sq_le_dotProduct_self_mul_dotProduct_self ζ η
    rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq] at hcs
    have hST : 0 ≤ (∑ i, ζ i ^ 2) * ∑ α, η α ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h₁ := h.trans (min_le_left _ _)
    have h₂ := h.trans (min_le_right _ _)
    rcases le_total 0 (lam + mu) with hlm | hlm
    · nlinarith [mul_nonneg hlm (sq_nonneg (ζ ⬝ᵥ η)), mul_nonneg (sub_nonneg.2 h₁) hST]
    · nlinarith [mul_nonneg (neg_nonneg.2 hlm) (sub_nonneg.2 hcs),
        mul_nonneg (sub_nonneg.2 h₂) hST]

/-- In dimension `d ≥ 2` the isotropic tensor satisfies the Legendre–Hadamard condition with
some positive constant exactly when `μ > 0` and `λ + 2μ > 0`. -/
theorem isotropicTensor_exists_pos_legendreHadamard_iff [Nontrivial ι] :
    (∃ c > 0, ∀ ζ η : ι → R, c * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : ι × ι => ζ q.1 * η q.2) ⬝ᵥ
        (isotropicTensor lam mu *ᵥ fun q : ι × ι => ζ q.1 * η q.2)) ↔
      0 < mu ∧ 0 < lam + 2 * mu := by
  simp only [isotropicTensor_legendreHadamard_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨hc.trans_le (h.trans (min_le_left _ _)), hc.trans_le (h.trans (min_le_right _ _))⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨min mu (lam + 2 * mu), lt_min h₁ h₂, le_rfl⟩

/-- In dimension `d ≥ 2` the isotropic tensor satisfies the Legendre condition with no positive
constant: its quadratic form vanishes on the antisymmetric matrices. -/
theorem isotropicTensor_legendre_nonpos [Nontrivial ι]
    (h : ∀ ξ : ι × ι → R, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ)) : c ≤ 0 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  set ω : ι × ι → R := Pi.single (i, j) 1
  have hξ : (fun q => ω q - ω q.swap) ≠ 0 := fun h0 => by
    simpa [ω, Pi.single_apply, hij] using congr_fun h0 (i, j)
  have hpos : 0 < (fun q => ω q - ω q.swap) ⬝ᵥ (fun q => ω q - ω q.swap) :=
    dotProduct_self_pos_iff.2 hξ
  have := h fun q => ω q - ω q.swap
  rw [dotProduct_isotropicTensor_mulVec_sub_swap] at this
  exact nonpos_of_mul_nonpos_left this hpos

/-- In dimension one the isotropic tensor satisfies the Legendre–Hadamard condition with
constant `c` exactly when `c ≤ λ + 2μ`. -/
theorem isotropicTensor_legendreHadamard_iff_of_unique [Unique ι] :
    (∀ ζ η : ι → R, c * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : ι × ι => ζ q.1 * η q.2) ⬝ᵥ
        (isotropicTensor lam mu *ᵥ fun q : ι × ι => ζ q.1 * η q.2)) ↔
      c ≤ lam + 2 * mu := by
  simp only [rankOne_dotProduct_isotropicTensor_mulVec]
  simp only [dotProduct, Fintype.sum_unique]
  constructor
  · intro h
    have h₁ := h 1 1
    simp only [Pi.one_apply, one_pow, mul_one] at h₁
    linarith
  · intro h ζ η
    have : 0 ≤ ζ default ^ 2 * η default ^ 2 := by positivity
    nlinarith

/-- In dimension one the isotropic tensor satisfies the Legendre condition with constant `c`
exactly when `c ≤ λ + 2μ`. -/
theorem isotropicTensor_legendre_iff_of_unique [Unique ι] :
    (∀ ξ : ι × ι → R, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (isotropicTensor lam mu *ᵥ ξ)) ↔
      c ≤ lam + 2 * mu := by
  rw [legendre_iff_legendreHadamard_of_subsingleton_left,
    isotropicTensor_legendreHadamard_iff_of_unique]

end Isotropic

end TauCeti.PDE
