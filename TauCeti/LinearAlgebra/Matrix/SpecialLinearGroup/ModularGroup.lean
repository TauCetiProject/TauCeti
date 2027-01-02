/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Algebra.Group.Subgroup.Closure

/-!
# The modular-group generators in special linear groups

This module records the matrix of the standard modular-group generator `S` after scalar extension
from `SL₂(ℤ)` to `SL₂(R)`, writes it as a word in three transvections, and shows that `S` and
`U = T S` generate `SL₂(ℤ)`. It also makes explicit the right action `r ↦ r γ` of `S` and `T` on
row vectors over any ring, through the integer cast of the entries; the general composition laws
of that action are in `TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic`.

## Main declarations

* `TauCeti.Matrix.SpecialLinearGroup.coe_modularGroup_S`: the scalar extension of
  `ModularGroup.S` has matrix `!![0, -1; 1, 0]`.
* `TauCeti.Matrix.SpecialLinearGroup.modularGroup_S_decompose`: over any commutative ring,
  `S = x₀₁(-1) x₁₀(1) x₀₁(-1)` is a word in three transvections, the word that defines the Weyl
  representative `n_r(-1)` of a rank-one Chevalley group.
* `TauCeti.Matrix.SpecialLinearGroup.mem_op_modularGroup_S_smul_diagonalTorus_iff`: the
  antidiagonal elements of `SL₂(R)` form the right coset `T S` of the diagonal torus.
* `TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S`: `S` and `T S` generate `SL₂(ℤ)`; this
  follows from Mathlib's `Matrix.SpecialLinearGroup.SL2Z_generators` for `S` and `T`, since
  `T = (T S) S⁻¹`. In particular `SL₂(ℤ)` is finitely generated (`Group.FG`).
* `TauCeti.Matrix.SpecialLinearGroup.closure_S_transvection`: `S` and the lower shear
  `!![1, 0; 1, 1]` generate `SL₂(ℤ)`, since `T = S L⁻¹ S⁻¹`.
* `TauCeti.Matrix.SpecialLinearGroup.submonoidClosure_S_T`: `S` and `T` generate `SL₂(ℤ)` already as
  a monoid, since `S⁻¹ = S³` and `T⁻¹ = S² (S T)² S`.
* `TauCeti.Matrix.SpecialLinearGroup.apply_smul_eq_of_S_smul_of_T_smul`: a function on an
  `SL₂(ℤ)`-set that is invariant under `S` and `T` is invariant under all of `SL₂(ℤ)`.
* `MonoidHom.range_le_iff_S_T`: a homomorphism out of `SL₂(ℤ)` takes values in a subgroup `K`
  exactly when it sends `S` and `T` into `K`.
* `TauCeti.Matrix.SpecialLinearGroup.eq_of_le_of_perm_S_T`: a subgroup `H ≤ K ≤ SL₂(ℤ)` equals `K`
  when a family `R i` (with `R 0 = 1` and meeting `K` only at `0`) has its left cosets `R i · H`
  permuted under left multiplication by `S` and `T`.

* `TauCeti.Matrix.SpecialLinearGroup.vecMul_map_modularGroup_S`,
  `TauCeti.Matrix.SpecialLinearGroup.vecMul_map_modularGroup_T`: `r S = (r₂, -r₁)` and
  `r T = (r₁, r₁ + r₂)`.
* `TauCeti.ModularGroup.mul_T_zpow_apply_apply_zero`,
  `TauCeti.ModularGroup.mul_T_zpow_apply_apply_one`, `TauCeti.ModularGroup.mul_S_apply_apply_zero`,
  `TauCeti.ModularGroup.mul_S_apply_apply_one`, `TauCeti.ModularGroup.neg_mul_S_apply_apply_zero`,
  `TauCeti.ModularGroup.neg_mul_S_apply_apply_one`: the columns of `γ Tⁿ`, `γ S` and `-(γ S)` in
  terms of those of `γ`.
* `TauCeti.ModularGroup.monoidHom_ext`: monoid homomorphisms out of `SL₂(ℤ)` agreeing on `S`
  and `T` are equal.
* `TauCeti.ModularGroup.freeGroupLift_S_T_surjective`: every element of `SL₂(ℤ)` is a word in
  `S^{±1}` and `T^{±1}`.
* `Matrix.SpecialLinearGroup.coe_mul_T_zpow`, `Matrix.SpecialLinearGroup.coe_mul_S`: explicit
  `2 × 2` matrices of `γ * T ^ n` and `γ * S` for `γ ∈ SL₂(ℤ)`.
* `Matrix.SpecialLinearGroup.coe_S_inv_mul_mul_S`, `Matrix.SpecialLinearGroup.coe_S_mul_mul_S_inv`:
  over any commutative ring, conjugation by `S` is inverse transpose,
  `S⁻¹ γ S = (γ⁻¹)ᵀ = S γ S⁻¹`.
* `Matrix.SpecialLinearGroup.mapGL_S_mul_diagonal_mul_inv`: in `GL₂(R)`, conjugation by `S`
  swaps the entries of a diagonal matrix, `S diag(a, b) S⁻¹ = diag(b, a)`.
-/

public section

open Matrix
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- Multiplying `γ ∈ SL₂(ℤ)` on the right by `Tⁿ` adds `n` times the first column to the second. -/
theorem coe_mul_T_zpow (γ : SL(2, ℤ)) (n : ℤ) :
    (↑(γ * ModularGroup.T ^ n) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0, γ 0 0 * n + γ 0 1; γ 1 0, γ 1 0 * n + γ 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Multiplying `γ ∈ SL₂(ℤ)` on the right by `S` swaps the columns and negates the new second
column. -/
theorem coe_mul_S (γ : SL(2, ℤ)) :
    (↑(γ * ModularGroup.S) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 1, -γ 0 0; γ 1 1, -γ 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- **Conjugation by the modular inversion is inverse transpose.** Every `γ ∈ SL₂(R)` satisfies
`S⁻¹ γ S = (γ⁻¹)ᵀ`, where `S = (0, -1; 1, 0)` is `ModularGroup.S` and
`S⁻¹ = (0, 1; -1, 0)`. -/
theorem coe_S_inv_mul_mul_S {R : Type*} [CommRing R] (γ : SL(2, R)) :
    ((((_root_.ModularGroup.S : SL(2, ℤ)) : SL(2, R))⁻¹ * γ *
        ((_root_.ModularGroup.S : SL(2, ℤ)) : SL(2, R)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2_inv_expl, _root_.ModularGroup.coe_S, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

/-- **Conjugation by the inverse of the modular inversion is inverse transpose too.** Every
`γ ∈ SL₂(R)` satisfies `S γ S⁻¹ = (γ⁻¹)ᵀ`, as well as `S⁻¹ γ S = (γ⁻¹)ᵀ`
(`coe_S_inv_mul_mul_S`): inverse transpose is an involution. -/
theorem coe_S_mul_mul_S_inv {R : Type*} [CommRing R] (γ : SL(2, R)) :
    ((((_root_.ModularGroup.S : SL(2, ℤ)) : SL(2, R)) * γ *
        ((_root_.ModularGroup.S : SL(2, ℤ)) : SL(2, R))⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)ᵀ := by
  -- Apply `coe_S_inv_mul_mul_S` to the inverse of `S γ S⁻¹`, whose conjugate by `S⁻¹` is `γ⁻¹`.
  have h := coe_S_inv_mul_mul_S
    (((_root_.ModularGroup.S : SL(2, ℤ)) : SL(2, R)) * γ *
      ((_root_.ModularGroup.S : SL(2, ℤ)) : SL(2, R))⁻¹)⁻¹
  rw [inv_inv, conj_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
    inv_mul_cancel_right] at h
  rw [h, Matrix.transpose_transpose]

/-- The modular inversion conjugates every symmetric determinant-one matrix to its inverse.
In particular this applies to the diagonal torus. -/
theorem S_mul_mul_S_inv_of_isSymm {R : Type*} [CommRing R] {γ : SL(2, R)}
    (hγ : γ.val.IsSymm) :
    (_root_.ModularGroup.S : SL(2, R)) * γ * (_root_.ModularGroup.S : SL(2, R))⁻¹ = γ⁻¹ := by
  apply Subtype.ext
  rw [coe_S_mul_mul_S_inv, coe_inv]
  exact hγ.adjugate.eq

/-- **The modular inversion swaps the entries of a diagonal matrix.** In `GL₂(R)`,
`S diag(a, b) S⁻¹ = diag(b, a)`; for instance `S diag(p, 1) S⁻¹ = diag(1, p)`. -/
theorem mapGL_S_mul_diagonal_mul_inv {R : Type*} [CommRing R] (a b : Rˣ) :
    mapGL R ModularGroup.S * GeneralLinearGroup.diagonal ![a, b] * (mapGL R ModularGroup.S)⁻¹ =
      GeneralLinearGroup.diagonal ![b, a] := by
  rw [← map_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapGL_coe_matrix, SL2_inv_expl, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two,
      GeneralLinearGroup.coe_diagonal_apply]

end Matrix.SpecialLinearGroup

namespace TauCeti.Matrix.SpecialLinearGroup

universe u

/-- The scalar extension of `ModularGroup.S` to a commutative ring has its standard matrix. -/
theorem coe_modularGroup_S {R : Type u} [CommRing R] :
    (((ModularGroup.S : SL(2, ℤ)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -1; 1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_matrix_coe, ModularGroup.coe_S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The scalar extension of `ModularGroup.S` is the word `x₀₁(-1) x₁₀(1) x₀₁(-1)` in the upper
and lower transvections. -/
theorem modularGroup_S_decompose {R : Type u} [CommRing R] :
    ((ModularGroup.S : SL(2, ℤ)) : SL(2, R)) =
      Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (-1) *
        Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) 1 *
        Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (-1) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe,
    coe_modularGroup_S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

open scoped Pointwise in
/-- The antidiagonal elements of `SL₂(R)` form the right coset `T S` of the diagonal torus `T`,
where `S = !![0, -1; 1, 0]`. -/
theorem mem_op_modularGroup_S_smul_diagonalTorus_iff {R : Type u} [CommRing R] {g : SL(2, R)} :
    g ∈ MulOpposite.op ((ModularGroup.S : SL(2, ℤ)) : SL(2, R)) •
        (Matrix.SpecialLinearGroup.diagonalTorus R 2 : Set SL(2, R)) ↔
      (g : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := by
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, Matrix.SpecialLinearGroup.mem_diagonalTorus_two_iff] at ht
    simp [MulOpposite.smul_eq_mul_unop, Matrix.mul_apply, Fin.sum_univ_two, ht]
  · rintro ⟨h0, h1⟩
    refine ⟨g * ((ModularGroup.S : SL(2, ℤ)) : SL(2, R))⁻¹, ?_, by simp⟩
    rw [SetLike.mem_coe, Matrix.SpecialLinearGroup.mem_diagonalTorus_two_iff,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_modularGroup_S,
      Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

open ModularGroup in
/-- `S` and `U = T S` generate `SL₂(ℤ)`. -/
theorem closure_S_T_mul_S : Subgroup.closure {S, T * S} = (⊤ : Subgroup SL(2, ℤ)) := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hS : S ∈ Subgroup.closure {S, T * S} := Subgroup.subset_closure (by simp)
  have hU : T * S ∈ Subgroup.closure {S, T * S} := Subgroup.subset_closure (by simp)
  -- `T = (T S) S⁻¹`
  exact Set.pair_subset hS (by simpa using mul_mem hU (inv_mem hS))

open ModularGroup in
/-- `S` and the lower shear `L = !![1, 0; 1, 1]` generate `SL₂(ℤ)`, since `T = S L⁻¹ S⁻¹`. -/
theorem closure_S_transvection :
    Subgroup.closure {S, SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (1 : ℤ)} =
      (⊤ : Subgroup SL(2, ℤ)) := by
  set L := SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (1 : ℤ)
  have hT : T = S * L⁻¹ * S⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, coe_S, coe_T, _root_.Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two,
        _root_.Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hS : S ∈ Subgroup.closure {S, L} := Subgroup.subset_closure (by simp)
  have hL : L ∈ Subgroup.closure {S, L} := Subgroup.subset_closure (by simp)
  exact Set.pair_subset hS (hT ▸ mul_mem (mul_mem hS (inv_mem hL)) (inv_mem hS))

open ModularGroup in
/-- `S` and `T` generate `SL₂(ℤ)` as a monoid: no inverses are needed, because `S⁻¹ = S³` and
`T⁻¹ = S² (S T)² S`. -/
theorem submonoidClosure_S_T : Submonoid.closure {S, T} = (⊤ : Submonoid SL(2, ℤ)) := by
  have hS : S ∈ Submonoid.closure {S, T} := Submonoid.subset_closure (by simp)
  have hT : T ∈ Submonoid.closure {S, T} := Submonoid.subset_closure (by simp)
  have hS' : S⁻¹ = S ^ 3 := by decide +kernel
  have hT' : T⁻¹ = S ^ 2 * (S * T) ^ 2 * S := by decide +kernel
  rw [eq_top_iff, ← Subgroup.top_toSubmonoid, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_toSubmonoid, Submonoid.closure_le, Set.inv_insert, Set.inv_singleton]
  refine Set.union_subset Submonoid.subset_closure (Set.pair_subset ?_ ?_)
  · exact hS' ▸ pow_mem hS 3
  · exact hT' ▸ mul_mem (mul_mem (pow_mem hS 2) (pow_mem (mul_mem hS hT) 2)) hS

open ModularGroup in
/-- `SL₂(ℤ)` is finitely generated, by `S` and `T`. -/
instance : Group.FG SL(2, ℤ) :=
  Group.fg_iff.2 ⟨{S, T}, SpecialLinearGroup.SL2Z_generators, by simp⟩

open ModularGroup in
/-- A function on an `SL₂(ℤ)`-set that is invariant under the generators `S` and `T` is invariant
under all of `SL₂(ℤ)`. -/
theorem apply_smul_eq_of_S_smul_of_T_smul {X α : Type*} [MulAction SL(2, ℤ) X] {f : X → α}
    (hS : ∀ x, f (S • x) = f x) (hT : ∀ x, f (T • x) = f x) (γ : SL(2, ℤ)) (x : X) :
    f (γ • x) = f x := by
  have hγ : γ ∈ Subgroup.closure {S, T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction hγ using Subgroup.closure_induction generalizing x with
  | one => rw [one_smul]
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact hS x
    · exact hT x
  | mul g h _ _ hg hh => rw [mul_smul, hg, hh]
  | inv g _ hg => rw [← hg, smul_inv_smul]

open ModularGroup in
/-- **The subgroup test on `S` and `T`.** A homomorphism out of `SL₂(ℤ)` takes values in a
subgroup `K` exactly when it sends `S` and `T` into `K`. With `K = Matrix.unitaryGroupOf Q`, a
matrix representation preserves the form of the Gram matrix `Q` exactly when `ρ S` and `ρ T` do. -/
theorem _root_.MonoidHom.range_le_iff_S_T {G : Type*} [Group G] (ρ : SL(2, ℤ) →* G)
    (K : Subgroup G) : ρ.range ≤ K ↔ ρ S ∈ K ∧ ρ T ∈ K := by
  rw [MonoidHom.range_le_iff_of_closure_eq_top SpecialLinearGroup.SL2Z_generators]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

open ModularGroup in
/-- If `H ≤ K ≤ SL(2, ℤ)` and `R : Fin n → SL(2, ℤ)` with `R 0 = 1` meets `K` only at `0` while
left multiplication by `S` and `T` permutes the left cosets `R i · H`, then `H = K`. -/
theorem eq_of_le_of_perm_S_T {n : ℕ} [NeZero n] {H K : Subgroup SL(2, ℤ)} (hle : H ≤ K)
    (R : Fin n → SL(2, ℤ)) (hR0 : R 0 = 1) (hRK : ∀ i, R i ∈ K → i = 0)
    (hS : ∃ σ : Equiv.Perm (Fin n), ∀ i, (R (σ i))⁻¹ * S * R i ∈ H)
    (hT : ∃ σ : Equiv.Perm (Fin n), ∀ i, (R (σ i))⁻¹ * T * R i ∈ H) :
    H = K := by
  let M : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∃ σ : Equiv.Perm (Fin n), ∀ i, (R (σ i))⁻¹ * g * R i ∈ H}
      one_mem' := ⟨1, fun i ↦ by simp [one_mem]⟩
      mul_mem' := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦
        ⟨σ₁ * σ₂, fun i ↦ by simpa [mul_assoc] using mul_mem (h₁ (σ₂ i)) (h₂ i)⟩
      inv_mem' := fun ⟨σ, h⟩ ↦
        ⟨σ⁻¹, fun i ↦ by simpa [mul_assoc] using inv_mem (h (σ⁻¹ i))⟩ }
  have hMtop : M = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    exact Set.pair_subset hS hT
  refine le_antisymm hle fun k hk ↦ ?_
  obtain ⟨σ, hσ⟩ : k ∈ M := hMtop.symm ▸ Subgroup.mem_top k
  have hi : (R (σ 0))⁻¹ * k ∈ H := by simpa [hR0] using hσ 0
  have hRσ : R (σ 0) ∈ K := by simpa using inv_mem (mul_mem (hle hi) (inv_mem hk))
  simpa [hRK (σ 0) hRσ, hR0] using hi

/-- The row vector `r` multiplied on the right by `S = [[0, -1], [1, 0]]` is `(r₂, -r₁)`. -/
theorem vecMul_map_modularGroup_S {R : Type u} [Ring R] (r : Fin 2 → R) :
    r ᵥ* (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom R) = ![r 1, -r 0] := by
  ext i
  fin_cases i <;> simp [ModularGroup.coe_S, vecMul, dotProduct, Fin.sum_univ_two]

/-- The row vector `r` multiplied on the right by `T = [[1, 1], [0, 1]]` is `(r₁, r₁ + r₂)`. -/
theorem vecMul_map_modularGroup_T {R : Type u} [Ring R] (r : Fin 2 → R) :
    r ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom R) =
      ![r 0, r 0 + r 1] := by
  ext i
  fin_cases i <;> simp [ModularGroup.coe_T, vecMul, dotProduct, Fin.sum_univ_two]

end TauCeti.Matrix.SpecialLinearGroup

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-- `S² = -I` in the integral modular group. -/
@[simp]
theorem S_sq : S ^ 2 = (-1 : SL(2, ℤ)) :=
  by rw [pow_two, S_mul_S_eq]

/-- The reduction of `S` modulo two is an involution, since `S² = -I` and `-1 = 1` in `ZMod 2`. -/
theorem map_zmod_two_S_sq :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) S ^ 2 = 1 := by
  decide +kernel

/-- `S⁴ = I` in the integral modular group. -/
theorem S_pow_four : S ^ 4 = (1 : SL(2, ℤ)) := by
  calc
    S ^ 4 = (S ^ 2) ^ 2 := pow_mul S 2 2
    _ = 1 := by rw [S_sq]; decide

/-- Two monoid homomorphisms out of `SL(2, ℤ)` that agree on `S` and on `T` are equal, since `S`
and `T` generate `SL(2, ℤ)`. -/
@[ext]
theorem monoidHom_ext {M : Type*} [Monoid M] {f g : SL(2, ℤ) →* M} (hS : f S = g S)
    (hT : f T = g T) : f = g :=
  MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators <| by
    rintro _ (rfl | rfl) <;> assumption

/-- Every element of `SL(2, ℤ)` is a word in `S^{±1}` and `T^{±1}`: evaluating words of the free
group on `Fin 2` at `0 ↦ S`, `1 ↦ T` is surjective. -/
theorem freeGroupLift_S_T_surjective :
    Function.Surjective (FreeGroup.lift ![S, T]) := by
  rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, Matrix.range_cons_cons_empty,
    ← SpecialLinearGroup.SL2Z_generators]

/-- The first column of `γ Tⁿ` is that of `γ`. -/
theorem mul_T_zpow_apply_apply_zero (γ : SL(2, ℤ)) (n : ℤ) (i : Fin 2) :
    (γ * T ^ n) i 0 = γ i 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- The second column of `γ Tⁿ` is `n` times the first column of `γ` plus its second column. -/
theorem mul_T_zpow_apply_apply_one (γ : SL(2, ℤ)) (n : ℤ) (i : Fin 2) :
    (γ * T ^ n) i 1 = γ i 0 * n + γ i 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first column of `γ S` is the second column of `γ`. -/
theorem mul_S_apply_apply_zero (γ : SL(2, ℤ)) (i : Fin 2) : (γ * S) i 0 = γ i 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two]

/-- The second column of `γ S` is minus the first column of `γ`. -/
theorem mul_S_apply_apply_one (γ : SL(2, ℤ)) (i : Fin 2) : (γ * S) i 1 = -γ i 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first column of `-(γ S)` is minus the second column of `γ`. -/
theorem neg_mul_S_apply_apply_zero (γ : SL(2, ℤ)) (i : Fin 2) : (-(γ * S)) i 0 = -γ i 1 := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, mul_S_apply_apply_zero]

/-- The second column of `-(γ S)` is the first column of `γ`. -/
theorem neg_mul_S_apply_apply_one (γ : SL(2, ℤ)) (i : Fin 2) : (-(γ * S)) i 1 = γ i 0 := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, mul_S_apply_apply_one, neg_neg]

end TauCeti.ModularGroup
