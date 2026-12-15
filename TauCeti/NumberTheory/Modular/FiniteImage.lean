/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.Modular.Relations
import TauCeti.NumberTheory.Modular.SpecialLinearPresentation
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Homomorphisms out of `SL(2, ℤ)` killing a principal congruence subgroup

Let `ρ : SL(2, ℤ) →* G` be a homomorphism into a monoid, for instance a linear representation
`Representation k SL(2, ℤ) V` or a matrix representation into `GL (Fin n) k`, and write
`A = ρ S`, `B = ρ T`. Three properties of `ρ` are related here:

* `Γ(L) ≤ ker ρ` for a level `L`;
* `ρ` has finite image;
* `B` has finite order.

The first is certified by a homomorphism `φ : SL(2, ℤ/L) →* G` out of the reduction quotient
(finite when `L ≠ 0`, infinite for `L = 0`) that matches `A` and `B` on the reductions of `S` and
`T`: since `S` and `T` generate `SL(2, ℤ)`, `φ` composed with reduction modulo `L` is then `ρ`,
so `ρ` kills the kernel `Γ(L)` of the reduction. Conversely, reduction modulo `L` is surjective,
so every `ρ` killing `Γ(L)` factors through it (`MonoidHom.Gamma_le_ker_iff_exists_map_S_T`).

The forward implications hold. For `L ≠ 0`, a homomorphism killing `Γ(L)` factors through the
finite group `SL(2, ℤ/L)` (`TauCeti.ModularGroup.exists_comp_map_eq_of_Gamma_le_ker`), so it has
finite image (`TauCeti.ModularGroup.finite_range_of_Gamma_le_ker`), and a homomorphism with
finite image takes values of finite order (`MonoidHom.isOfFinOrder_apply_of_finite_range`). More
precisely, `T ^ L ∈ Γ(L)`, so `B ^ L = 1` (`TauCeti.ModularGroup.pow_T_eq_one_of_Gamma_le_ker`).
For a complex representation this makes `B` semisimple (`Module.End.isSemisimple_of_pow_eq_one`),
and diagonal in some basis with eigenvalues `exp (2πi a_j / L)`, `0 ≤ a_j < L`
(`Module.End.exists_basis_apply_eq_cexp_smul_of_pow_eq_one`).

The converse fails: finite order of `B` does not give finite image. With `ω` a primitive cube
root of unity, `A = diag(-1, 1)` and `R = [[ω, 1], [0, 1]]` satisfy `A⁴ = 1 = A² = R³`, so they
define a representation sending `S` to `A` and `S T` to `R` (`TauCeti.ModularGroup.slLift`).
Its translation is `B = A⁻¹ R = [[-ω, -1], [0, 1]]`, with `B⁶ = 1`. But the commutator
`A R A⁻¹ R⁻¹` is `[[1, -2], [0, 1]]`, of infinite order, so the image is infinite and no `Γ(L)`
with `L ≠ 0` lies in the kernel.

## Main results

* `MonoidHom.Gamma_le_ker_iff_exists_map_S_T`: `Γ(L) ≤ ker ρ` exactly when some homomorphism out
  of `SL(2, ℤ/L)` agrees with `ρ` on the reductions of `S` and `T`.
* `TauCeti.ModularGroup.exists_comp_map_eq_of_Gamma_le_ker`: if `Γ(L) ≤ ker ρ`, then `ρ` factors
  through reduction modulo `L`.
* `TauCeti.ModularGroup.pow_T_eq_one_of_Gamma_le_ker`: if `Γ(L) ≤ ker ρ`, then `ρ T ^ L = 1`.
* `TauCeti.ModularGroup.finite_range_of_Gamma_le_ker`: if `Γ(L) ≤ ker ρ` with `L ≠ 0`, then `ρ`
  has finite range.
* `TauCeti.ModularGroup.exists_pow_T_eq_one_and_infinite_range`,
  `TauCeti.ModularGroup.exists_pow_T_eq_one_and_not_Gamma_le_ker`: a representation of
  `SL(2, ℤ)` on `ℂ²` with `ρ T ^ 6 = 1` and infinite image, which kills no `Γ(L)`, `L ≠ 0`.

## References

* K. Conrad, *SL₂(ℤ)*, expository notes, Theorem 1.1 (the generators `S` and `T`), and
  Theorem 3.2 and Corollary 3.4 (reduction modulo `L` is surjective with kernel `Γ(L)`).
-/

open scoped MatrixGroups
open Matrix ModularGroup CongruenceSubgroup

public section

namespace MonoidHom

variable {G : Type*} [Monoid G]

/-- **Congruence containment from a reduction-quotient witness.** A homomorphism `ρ` out of
`SL(2, ℤ)` kills the principal congruence subgroup `Γ(L)` exactly when some homomorphism out of
`SL(2, ℤ/L)` (a finite group when `L ≠ 0`) agrees with `ρ` on the reductions of `S` and `T`;
such a homomorphism `φ` then satisfies
`φ.comp (SpecialLinearGroup.map (Int.castRingHom (ZMod L))) = ρ`. -/
theorem Gamma_le_ker_iff_exists_map_S_T (ρ : SL(2, ℤ) →* G) (L : ℕ) :
    Gamma L ≤ ρ.ker ↔ ∃ φ : SL(2, ZMod L) →* G,
      φ (SpecialLinearGroup.map (Int.castRingHom (ZMod L)) S) = ρ S ∧
        φ (SpecialLinearGroup.map (Int.castRingHom (ZMod L)) T) = ρ T := by
  rw [← TauCeti.ModularGroup.existsUnique_comp_eq_iff_exists_map_S_T
      SpecialLinearGroup.map_intCast_zmod_surjective,
    existsUnique_comp_eq_iff_ker_le _ _ SpecialLinearGroup.map_intCast_zmod_surjective,
    ker_map_intCast_zmod]

end MonoidHom

namespace TauCeti.ModularGroup

variable {G : Type*} [Monoid G] {ρ : SL(2, ℤ) →* G} {L : ℕ}

/-- A homomorphism out of `SL(2, ℤ)` killing `Γ(L)` sends the translation `T` to an element `B`
with `B ^ L = 1`, since `T ^ L ∈ Γ(L)`. -/
theorem pow_T_eq_one_of_Gamma_le_ker (h : Gamma L ≤ ρ.ker) : ρ T ^ L = 1 := by
  have hT := ModularGroup_T_pow_mem_Gamma L L dvd_rfl
  rw [Int.natAbs_natCast, zpow_natCast] at hT
  rw [← map_pow]
  exact h hT

/-- **A congruence kernel gives a factorization through `SL(2, ℤ/L)`.** A homomorphism out of
`SL(2, ℤ)` killing `Γ(L)` is the composite of reduction modulo `L` with a homomorphism out of
`SL(2, ℤ/L)`. -/
theorem exists_comp_map_eq_of_Gamma_le_ker (h : Gamma L ≤ ρ.ker) :
    ∃ φ : SL(2, ZMod L) →* G, φ.comp (SpecialLinearGroup.map (Int.castRingHom (ZMod L))) = ρ := by
  rw [← ker_map_intCast_zmod] at h
  exact ((MonoidHom.existsUnique_comp_eq_iff_ker_le ρ _
    SpecialLinearGroup.map_intCast_zmod_surjective).2 h).exists

/-- **A congruence kernel gives finite image.** For `L ≠ 0`, a homomorphism out of `SL(2, ℤ)`
killing `Γ(L)` factors through the finite group `SL(2, ℤ/L)`, so it has finitely many values. -/
theorem finite_range_of_Gamma_le_ker [NeZero L] (h : Gamma L ≤ ρ.ker) : (Set.range ρ).Finite := by
  obtain ⟨φ, rfl⟩ := exists_comp_map_eq_of_Gamma_le_ker h
  rw [MonoidHom.coe_comp, Set.range_comp]
  exact (Set.finite_range φ).subset (Set.image_subset_range _ _)

/-! ### Finite translation order does not give a congruence kernel -/

section NonCongruence

variable {w : ℂ}

/-- The involution `A = diag(-1, 1)`. -/
private def matA : GL (Fin 2) ℂ :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- The matrix `R = [[w, 1], [0, 1]]`, with inverse `[[w², -w²], [0, 1]]` as `w³ = 1`. -/
private def matR (hw : w ^ 2 + w + 1 = 0) : GL (Fin 2) ℂ :=
  ⟨!![w, 1; 0, 1], !![w ^ 2, -w ^ 2; 0, 1],
    by
      have := pow_three_eq_one_of_sq_add_add_one_eq_zero hw
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> grind,
    by
      have := pow_three_eq_one_of_sq_add_add_one_eq_zero hw
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      grind⟩

private theorem matA_pow_four : (matA : GL (Fin 2) ℂ) ^ 4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, pow_succ]

/-- `A² = 1 = R³`. -/
private theorem matA_sq_eq_matR_pow_three (hw : w ^ 2 + w + 1 = 0) :
    (matA : GL (Fin 2) ℂ) ^ 2 = matR hw ^ 3 := by
  have := pow_three_eq_one_of_sq_add_add_one_eq_zero hw
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, matR, pow_succ] <;> grind

/-- **Finite translation order does not give finite image.** There is a representation `ρ` of
`SL(2, ℤ)` on `ℂ²` with `ρ T ^ 6 = 1` and infinitely many values. It sends `S` to
`A = diag(-1, 1)` and `S T` to `R = [[ω, 1], [0, 1]]` for a primitive cube root of unity `ω`, so
`ρ T = A⁻¹ R = [[-ω, -1], [0, 1]]`, while the commutator `A R A⁻¹ R⁻¹ = [[1, -2], [0, 1]]` has
infinite order. -/
theorem exists_pow_T_eq_one_and_infinite_range :
    ∃ ρ : SL(2, ℤ) →* GL (Fin 2) ℂ, ρ T ^ 6 = 1 ∧ (Set.range ρ).Infinite := by
  set w := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hw : w ^ 2 + w + 1 = 0 := by
    have := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
    linear_combination this
  have := pow_three_eq_one_of_sq_add_add_one_eq_zero hw
  set ρ := slLift matA (matR hw) matA_pow_four (matA_sq_eq_matR_pow_three hw)
  refine ⟨ρ, ?_, ?_⟩
  · rw [← S_inv_mul_R, map_mul, map_inv, slLift_S, slLift_R]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matA, matR, pow_succ] <;> grind
  · -- the commutator `S R S⁻¹ R⁻¹` is sent to the transvection `[[1, -2], [0, 1]]`, whose
    -- powers are distinct
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hg : ρ (S * R * S⁻¹ * R⁻¹) = transvectionUnit h01 (-2) := by
      simp only [ρ, map_mul, map_inv, slLift_S, slLift_R]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matA, matR, transvection] <;> grind
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ρ ((S * R * S⁻¹ * R⁻¹) ^ n))
      (fun m n hmn ↦ ?_) (fun n ↦ Set.mem_range_self _)
    simp only [map_pow, hg, transvectionUnit_pow] at hmn
    simpa using transvectionUnit_injective h01 hmn

/-- **Finite translation order does not give a congruence kernel.** There is a representation `ρ`
of `SL(2, ℤ)` on `ℂ²` with `ρ T ^ 6 = 1` whose kernel contains no principal congruence subgroup
`Γ(L)`, `L ≠ 0`: its image is infinite (`exists_pow_T_eq_one_and_infinite_range`), while a
homomorphism killing `Γ(L)` has finite image. -/
theorem exists_pow_T_eq_one_and_not_Gamma_le_ker :
    ∃ ρ : SL(2, ℤ) →* GL (Fin 2) ℂ, ρ T ^ 6 = 1 ∧ ∀ L, L ≠ 0 → ¬Gamma L ≤ ρ.ker := by
  obtain ⟨ρ, hT, hρ⟩ := exists_pow_T_eq_one_and_infinite_range
  refine ⟨ρ, hT, fun L hL h ↦ ?_⟩
  have : NeZero L := ⟨hL⟩
  exact hρ (finite_range_of_Gamma_le_ker h)

end NonCongruence

end TauCeti.ModularGroup
