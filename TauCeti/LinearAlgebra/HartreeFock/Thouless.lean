/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.HartreeFock.OrbitalDensity
public import TauCeti.LinearAlgebra.HartreeFock.Slater
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Thouless' theorem for Slater determinants

Thouless' theorem parametrizes every Slater determinant that is not orthogonal to a given
orthonormal one by a unique operator mapping the occupied orbitals into their orthogonal
complement. This operator has square zero, and the transformed determinant is obtained by
applying its exponential to every particle.

## Main results

* `TauCeti.HartreeFock.inner_slater_update_thouless`: the single-excitation amplitudes of a
  Thouless transformation.
* `TauCeti.HartreeFock.exp_thouless`: the exponential of an operator of Thouless form.
* `TauCeti.HartreeFock.thouless`: existence and uniqueness of the Thouless parametrization.

## References

* D. J. Thouless, *Stability conditions and nuclear rotations in the Hartree-Fock theory*,
  Nuclear Phys. 21 (1960), 225–232.
-/

public section

namespace TauCeti.HartreeFock

open Matrix

variable {ι : Type*} {N : ℕ} [Fintype ι] [DecidableEq ι]

section
variable {φ : Fin N → ι → ℂ} {X : Matrix ι ι ℂ}
  (hφ : Orthonormal ℂ (fun i ↦ WithLp.toLp 2 (φ i)))
  (hX : (1 - orbitalDensity φ) * X * orbitalDensity φ = X)
include hφ hX

/-- An operator of Thouless form lands in the orthogonal complement of the occupied orbitals. -/
theorem orbitalDensity_mul_eq_zero_of_thouless : orbitalDensity φ * X = 0 := by
  calc
    orbitalDensity φ * X =
        orbitalDensity φ * ((1 - orbitalDensity φ) * X * orbitalDensity φ) := by rw [hX]
    _ = (orbitalDensity φ - orbitalDensity φ * orbitalDensity φ) * X * orbitalDensity φ := by
      noncomm_ring
    _ = 0 := by simp [orbitalDensity_mul_self hφ]

/-- An operator of Thouless form is unchanged by first projecting onto the occupied orbitals. -/
theorem thouless_mul_orbitalDensity : X * orbitalDensity φ = X := by
  calc
    X * orbitalDensity φ =
        ((1 - orbitalDensity φ) * X * orbitalDensity φ) * orbitalDensity φ := by rw [hX]
    _ = (1 - orbitalDensity φ) * X * (orbitalDensity φ * orbitalDensity φ) := by
      simp only [mul_assoc]
    _ = X := by rw [orbitalDensity_mul_self hφ, hX]

/-- An operator of Thouless form has square zero. -/
theorem thouless_mul_self_eq_zero : X * X = 0 := by
  calc
    X * X = X * orbitalDensity φ * X := by rw [thouless_mul_orbitalDensity hφ hX]
    _ = X * (orbitalDensity φ * X) := mul_assoc _ _ _
    _ = 0 := by rw [orbitalDensity_mul_eq_zero_of_thouless hφ hX, mul_zero]

/-- The image of an operator of Thouless form is orthogonal to every occupied orbital. -/
theorem star_dotProduct_thouless_mulVec_eq_zero (k : Fin N) (v : ι → ℂ) :
    star (φ k) ⬝ᵥ (X *ᵥ v) = 0 := by
  rw [← star_dotProduct_orbitalDensity_mulVec hφ k (X *ᵥ v), mulVec_mulVec,
    orbitalDensity_mul_eq_zero_of_thouless hφ hX, zero_mulVec, dotProduct_zero]

/-- An operator of Thouless form is determined by its values on the occupied orbitals. -/
theorem thouless_mulVec (v : ι → ℂ) :
    X *ᵥ v = ∑ i, (star (φ i) ⬝ᵥ v) • (X *ᵥ φ i) := by
  calc
    X *ᵥ v = (X * orbitalDensity φ) *ᵥ v := by rw [thouless_mul_orbitalDensity hφ hX]
    _ = X *ᵥ ∑ i, (star (φ i) ⬝ᵥ v) • φ i := by rw [← mulVec_mulVec, orbitalDensity_mulVec]
    _ = _ := by simp [mulVec_sum, mulVec_smul]

private lemma overlap_update {a : ι → ℂ} (ha : ∀ k, star (φ k) ⬝ᵥ a = 0) (i k j : Fin N) :
    star (Function.update φ i a k) ⬝ᵥ (φ j + X *ᵥ φ j) =
      if k = i then star a ⬝ᵥ (X *ᵥ φ j) else if k = j then 1 else 0 := by
  by_cases hk : k = i
  · subst hk
    have hai : star a ⬝ᵥ φ j = 0 := by rw [star_dotProduct, ha j, star_zero]
    simp [dotProduct_add, hai]
  · simp [hk, dotProduct_add,
      EuclideanSpace.orthonormal_toLp_iff_star_dotProduct.mp hφ,
      star_dotProduct_thouless_mulVec_eq_zero hφ hX]

/-- The single-excitation amplitudes of a Thouless transformation are overlaps with the Slater
determinants obtained by replacing one orbital by an orthogonal vector. -/
theorem inner_slater_update_thouless {a : ι → ℂ} (ha : ∀ k, star (φ k) ⬝ᵥ a = 0) (i : Fin N) :
    star (slater (Function.update φ i a)) ⬝ᵥ slater (fun j ↦ φ j + X *ᵥ φ j)
      = star a ⬝ᵥ (X *ᵥ φ i) := by
  rw [inner_slater]
  have hrow : ∀ k ≠ i,
      (Matrix.of fun k j ↦ star (Function.update φ i a k) ⬝ᵥ (φ j + X *ᵥ φ j)) k =
        (1 : Matrix (Fin N) (Fin N) ℂ) k := by
    intro k hk
    funext j
    rw [Matrix.of_apply, overlap_update hφ hX ha, ite_eq_right hk, Matrix.one_apply]
  rw [Matrix.det_eq_apply_of_forall_ne_row_eq_one hrow]
  simp [overlap_update hφ hX ha]

/-- The exponential of an operator of Thouless form is `1 + X`. -/
theorem exp_thouless : NormedSpace.exp X = 1 + X :=
  NormedSpace.exp_eq_one_add_of_sq_eq_zero ℂ (by rw [sq]; exact thouless_mul_self_eq_zero hφ hX)

end

omit [DecidableEq ι] in
private lemma inner_normalized {φ ψ : Fin N → ι → ℂ}
    (hM : IsUnit (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j).det) (l j : Fin N) :
    star (φ l) ⬝ᵥ (∑ k, (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j)⁻¹ k j • ψ k) =
      if l = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hM) l) j
  simpa [dotProduct_sum, dotProduct_smul, Matrix.mul_apply, Matrix.one_apply, mul_comm] using h

private lemma thouless_exists (φ ψ : Fin N → ι → ℂ)
    (hφ : Orthonormal ℂ (fun i ↦ WithLp.toLp 2 (φ i)))
    (hc : star (slater φ) ⬝ᵥ slater ψ ≠ 0) :
    ∃ X : Matrix ι ι ℂ, (1 - orbitalDensity φ) * X * orbitalDensity φ = X ∧
      slater ψ = (star (slater φ) ⬝ᵥ slater ψ) • slater (fun i ↦ φ i + X *ᵥ φ i) := by
  set M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j with _
  have hcM : star (slater φ) ⬝ᵥ slater ψ = M.det := inner_slater φ ψ
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hcM ▸ hc)
  set χ : Fin N → ι → ℂ := fun j ↦ ∑ k, M⁻¹ k j • ψ k with hχ
  have hinner : ∀ l j, star (φ l) ⬝ᵥ χ j = if l = j then 1 else 0 :=
    fun l j ↦ inner_normalized hunit l j
  have hγ : ∀ j, orbitalDensity φ *ᵥ χ j = φ j := fun j ↦ by simp [hinner]
  set X : Matrix ι ι ℂ := ∑ j, vecMulVec (χ j - orbitalDensity φ *ᵥ χ j) (star (φ j))
    with _
  have hXv : ∀ v, X *ᵥ v =
      ∑ j, (star (φ j) ⬝ᵥ v) • (χ j - orbitalDensity φ *ᵥ χ j) :=
    fun v ↦ by
      simp only [X, Matrix.sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have hleft : (1 - orbitalDensity φ) * X = X := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, hXv, sub_mulVec, one_mulVec, mulVec_sum, sub_eq_self]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mulVec_smul, mulVec_sub, mulVec_mulVec, orbitalDensity_mul_self hφ, sub_self, smul_zero]
  have hright : X * orbitalDensity φ = X := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, hXv, hXv]
    simp only [star_dotProduct_orbitalDensity_mulVec hφ]
  refine ⟨X, by rw [hleft, hright], ?_⟩
  have hfamily : (fun j ↦ φ j + X *ᵥ φ j) = χ := by
    funext j
    simp [hXv, EuclideanSpace.orthonormal_toLp_iff_star_dotProduct.mp hφ, hγ]
  rw [hfamily, hχ, slater_sum_smul, smul_smul, hcM, mul_comm,
    Matrix.det_nonsing_inv_mul_det (A := M) hunit, one_smul]

open scoped ComplexOrder in
/-- **Thouless' theorem.** If the Slater determinant of `ψ` is not orthogonal to that of an
orthonormal family `φ`, there is a unique operator `X` from the occupied space into its orthogonal
complement such that `slater ψ` is the overlap multiplied by the Slater determinant of
`φ i + X *ᵥ φ i`. -/
theorem thouless (φ ψ : Fin N → ι → ℂ)
    (hφ : Orthonormal ℂ (fun i ↦ WithLp.toLp 2 (φ i)))
    (hc : star (slater φ) ⬝ᵥ slater ψ ≠ 0) :
    ∃! X : Matrix ι ι ℂ, (1 - orbitalDensity φ) * X * orbitalDensity φ = X ∧
      slater ψ = (star (slater φ) ⬝ᵥ slater ψ) • slater (fun i ↦ φ i + X *ᵥ φ i) := by
  obtain ⟨X, hX, hXs⟩ := thouless_exists φ ψ hφ hc
  refine ⟨X, ⟨hX, hXs⟩, ?_⟩
  rintro Y ⟨hY, hYs⟩
  have heq : slater (fun i ↦ φ i + Y *ᵥ φ i) = slater (fun i ↦ φ i + X *ᵥ φ i) :=
    smul_right_injective _ hc (hYs.symm.trans hXs)
  have hpt : ∀ i, Y *ᵥ φ i = X *ᵥ φ i := by
    intro i
    set a := Y *ᵥ φ i - X *ᵥ φ i with hadef
    have ha : ∀ k, star (φ k) ⬝ᵥ a = 0 := by
      intro k
      simp [hadef, dotProduct_sub, star_dotProduct_thouless_mulVec_eq_zero hφ hX,
        star_dotProduct_thouless_mulVec_eq_zero hφ hY]
    have h1 := inner_slater_update_thouless hφ hY ha i
    have h2 := inner_slater_update_thouless hφ hX ha i
    rw [heq, h2] at h1
    have hz : star a ⬝ᵥ a = 0 := by
      rw [hadef, dotProduct_sub, ← hadef, h1, sub_self]
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hz)
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [thouless_mulVec hφ hY, thouless_mulVec hφ hX]
  simp [hpt]

/-- Applying `1 + X` to every particle transforms the Slater determinant of `φ` into the Slater
determinant of the transformed orbitals `φ j + X *ᵥ φ j`. -/
theorem kroneckerPower_one_add_mulVec_slater (φ : Fin N → ι → ℂ) (X : Matrix ι ι ℂ) :
    (1 + X).kroneckerPower (Fin N) *ᵥ slater φ = slater (fun j ↦ φ j + X *ᵥ φ j) := by
  rw [kroneckerPower_mulVec_slater]
  congr 1
  funext j
  simp [add_mulVec]

end TauCeti.HartreeFock
