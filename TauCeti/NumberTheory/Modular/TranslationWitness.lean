/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable
import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import TauCeti.LinearAlgebra.FixedSubmodule.WeaklySemisimple
import TauCeti.NumberTheory.Modular.Representation

/-!
# Finite image, diagonal translation witnesses and intertwiners for representations of `SL₂(ℤ)`

A diagonal translation witness for a complex matrix representation `ρ` of `SL₂(ℤ)` is an
invertible matrix `E` with `E⁻¹ ρ(T) E = diag(exp(2πi r_j))`. Since `ρ(T)` is invertible, one with
exponents of real part in `[0, 1)` exists exactly when `ρ(T)` is semisimple
(`Matrix.exists_inv_mul_mul_eq_diagonal_exp_iff`).

For positive `L`, `MonoidHom.finite_range_of_Gamma_le_ker` gives finite image when
`Γ(L) ≤ ker ρ`. Thus `ρ(T)` has finite order, and for complex matrix representations
`MonoidHom.exists_inv_mul_mul_eq_diagonal_exp_of_Gamma_le_ker` gives a diagonal translation
witness with rational exponents.

Diagonal translation witnesses make the intertwiners between two such representations explicit.
If `E⁻¹ ρ(T) E = diag(exp(2πi r_j))` and `E'⁻¹ σ(T) E' = diag(exp(2πi s_l))`, a matrix `P`
satisfies `P ρ(γ) = σ(γ) P` for every `γ` exactly when `P ρ(S) = σ(S) P` and the exponent
difference `r_j - s_l` is an integer at each nonzero entry of `E'⁻¹ P E`
(`MonoidHom.forall_mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal_exp`). In these coordinates `P`
mixes only components with equal translation eigenvalues, whatever exponents were chosen for them.

Not every translation admits a witness: over any field, the image `[[1, 1], [0, 1]]` of `T` itself
is conjugate to no diagonal matrix
(`TauCeti.ModularGroup.not_exists_inv_mul_mul_map_T_eq_diagonal`), so the standard representation
`SL₂(ℤ) → GL₂(ℂ)` has none.

## References

* K. Conrad, *SL(2, Z)*, Theorem 3.2 and Corollary 3.4.
-/

public section

open Complex Matrix Real CongruenceSubgroup

open scoped MatrixGroups

namespace MonoidHom

/-- **Kernel containment gives finite image.** If the principal congruence subgroup `Γ(L)`, with
`L ≥ 1`, lies in the kernel of a homomorphism `ρ` from `SL₂(ℤ)`, then `ρ` has finite image:
the kernel of `ρ` has finite index, as `Γ(L)` does. -/
theorem finite_range_of_Gamma_le_ker {M : Type*} [MulOneClass M] {L : ℕ} [NeZero L]
    (ρ : SL(2, ℤ) →* M) (h : Gamma L ≤ ρ.ker) : (Set.range ρ).Finite :=
  ρ.finite_range_of_le_ker h

/-- If `Γ(L) ≤ ker ρ` for a complex matrix representation `ρ` of `SL₂(ℤ)` and some `L ≥ 1`,
then for some `N ≥ 1` the translation admits a diagonal witness
`E⁻¹ ρ(T) E = diag(exp(2πi a_j / N))` with natural numbers `a_j < N`. -/
theorem exists_inv_mul_mul_eq_diagonal_exp_of_Gamma_le_ker {ι : Type*} [Fintype ι]
    [DecidableEq ι] {L : ℕ} [NeZero L] (ρ : SL(2, ℤ) →* GL ι ℂ) (h : Gamma L ≤ ρ.ker) :
    ∃ N ≠ 0, ∃ (E : GL ι ℂ) (a : ι → ℕ), (∀ j, a j < N) ∧
      (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * (E : Matrix ι ι ℂ) =
        diagonal fun j ↦ exp (2 * π * I * (a j / N)) := by
  obtain ⟨N, hN, hpow⟩ := (ρ.isOfFinOrder_of_finite_range (ρ.finite_range_of_Gamma_le_ker h)
    ModularGroup.T).exists_pow_eq_one
  refine ⟨N, hN.ne', exists_inv_mul_mul_eq_diagonal_exp_of_pow_eq_one hN.ne' ?_⟩
  rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]

/-- **Intertwiners in diagonal translation coordinates.** Let `ρ` and `σ` be complex matrix
representations of `SL₂(ℤ)` with diagonal translation witnesses
`E⁻¹ ρ(T) E = diag(exp(2πi r_j))` and `E'⁻¹ σ(T) E' = diag(exp(2πi s_l))`. A matrix `P`, which need
not be square or invertible, satisfies `P ρ(γ) = σ(γ) P` for every `γ` exactly when
`P ρ(S) = σ(S) P` and the exponents `r_j` and `s_l` differ by an integer at each nonzero entry of
`E'⁻¹ P E`. -/
theorem forall_mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal_exp {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ρ : SL(2, ℤ) →* GL ι ℂ) (σ : SL(2, ℤ) →* GL κ ℂ)
    {E : GL ι ℂ} {E' : GL κ ℂ} {r : ι → ℂ} {s : κ → ℂ}
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ exp (2 * π * I * r j))
    (hE' : (↑E'⁻¹ : Matrix κ κ ℂ) * (σ ModularGroup.T : Matrix κ κ ℂ) * E' =
      diagonal fun l ↦ exp (2 * π * I * s l))
    (P : Matrix κ ι ℂ) :
    (∀ γ, P * (ρ γ : Matrix ι ι ℂ) = (σ γ : Matrix κ κ ℂ) * P) ↔
      P * (ρ ModularGroup.S : Matrix ι ι ℂ) = (σ ModularGroup.S : Matrix κ κ ℂ) * P ∧
        ∀ l j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j ≠ 0 →
          ∃ d : ℤ, r j = s l + d := by
  rw [forall_mul_eq_mul_iff_S_T, mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal_exp hE hE' P]

end MonoidHom

namespace TauCeti.ModularGroup

/-- **The standard translation has no diagonal witness.** Over any field `K`, the image
`[[1, 1], [0, 1]]` of `T` in `SL(2, K)` is conjugate to no diagonal matrix: it would be semisimple,
hence weakly semisimple, which the unipotent Jordan block is not. -/
theorem not_exists_inv_mul_mul_map_T_eq_diagonal {K : Type*} [Field K] :
    ¬∃ (E : GL (Fin 2) K) (d : Fin 2 → K), (↑E⁻¹ : Matrix (Fin 2) (Fin 2) K) *
      (SpecialLinearGroup.map (Int.castRingHom K) ModularGroup.T : Matrix (Fin 2) (Fin 2) K) * E =
        diagonal d := by
  rintro ⟨E, d, h⟩
  have hT : (SpecialLinearGroup.map (Int.castRingHom K) ModularGroup.T :
      Matrix (Fin 2) (Fin 2) K) = !![1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T]
  exact TauCeti.not_isWeaklySemisimple_toLin'_unipotent
    (hT ▸ isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal h).isWeaklySemisimple

end TauCeti.ModularGroup
