/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Reindex
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import TauCeti.LinearAlgebra.SymplecticGroup.Card

/-!
# The even-subset representation `S₆ ≃* Sp₄(𝔽₂)`

Let `U = 𝔽₂⁶`, on which the symmetric group `S₆` acts by permuting coordinates, so that
`σ` sends the basis vector `rᵢ` to `r_{σ i}`; on functions this is `x ↦ x ∘ σ⁻¹`. The vectors of
`U` are the subsets of the six letters, and the sum-zero hyperplane `U⁰` consists of the even
subsets. Since six is even, `U⁰` contains the all-ones vector, spanning a line `L`, and the
quotient `W = U⁰ / L` is a four-dimensional `𝔽₂`-representation of `S₆`. The dot product of `U`,
the parity of `|A ∩ B|`, restricts to `U⁰` with radical `L` and descends to a nondegenerate
alternating form on `W`. Its isometry group is `Sp₄(𝔽₂)`, and the action of `S₆` on `W` is the
exceptional isomorphism `S₆ ≅ Sp₄(𝔽₂)`.

This file normalizes that isomorphism in the ordered basis

```text
e₁ = r₁ + r₂,  e₂ = r₃ + r₄,  e₃ = r₃ + r₅,  e₄ = r₁ + r₆
```

of `W` (over `𝔽₂`, `rᵢ - rⱼ = rᵢ + rⱼ`). The six letters are `0, …, 5 : Fin 6`, so the letter
`k` of the text is `k - 1` in Lean. The map `TauCeti.EvenSubset.coord : U → 𝔽₂⁴` takes a vector to
the coordinates of its class in this basis: on `U⁰` it is surjective with kernel `L`
(`TauCeti.EvenSubset.coord_lift`, `TauCeti.EvenSubset.coord_eq_zero_iff`), with section
`TauCeti.EvenSubset.lift` sending `eⱼ` to the vector `fⱼ` of `U⁰` given by the same formula. The
matrix of `σ` on `W` is `TauCeti.EvenSubset.matrix σ`, characterized by
`coord (x ∘ σ⁻¹) = matrix σ *ᵥ coord x` for `x ∈ U⁰` (`TauCeti.EvenSubset.coord_comp_inv`). In
this basis the form is the antidiagonal matrix `TauCeti.EvenSubset.form`, which over `𝔽₂` is
`(0, S; -S, 0)` with `S` the antidiagonal `2 × 2` identity: `e₁` pairs with `e₄` and `e₂` with
`e₃`.

The values of the isomorphism on the generators `(12)(34)(56)`, `(12)` and `(12345)` are
`(I₂, I₂; 0, I₂)`, `I₄ + E₁₄` and the matrix with rows `(0,0,1,1), (1,1,0,0), (1,1,1,0),
(1,0,1,1)`. A transposition `(i j)` acts by the symplectic transvection along the class of the
pair `{i, j}` (`TauCeti.EvenSubset.matrix_swap`), and every nonzero vector of `W` is the
class of a pair (`TauCeti.EvenSubset.exists_pair_eq`), so the transpositions are exactly the
fifteen symplectic transvections. Reordering the basis as `e₁, e₂, e₄, e₃` carries `form` to
Mathlib's `Matrix.J (Fin 2) (ZMod 2)` (`TauCeti.EvenSubset.reindex_form`), and gives the
isomorphism `TauCeti.EvenSubset.permMulEquivSymplecticGroup` of `S₆` with
`Matrix.symplecticGroup (Fin 2) (ZMod 2)`. It is injective because a permutation acting trivially
on `W` fixes every pair, and bijective because both groups have order `720`
(`Matrix.card_symplecticGroup_field`).

## Main declarations

* `TauCeti.EvenSubset.matrix`: the matrix of a permutation of six letters on `W` in the basis
  `e₁, …, e₄`, with `TauCeti.EvenSubset.matrix_one`, `TauCeti.EvenSubset.matrix_mul` and
  `TauCeti.EvenSubset.matrix_injective`.
* `TauCeti.EvenSubset.transpose_matrix_mul_form_mul_matrix`: the matrices preserve the form.
* `TauCeti.EvenSubset.isUnit_det_matrix`, `TauCeti.EvenSubset.isUnit_det_form`: the matrices and
  the form are invertible.
* `TauCeti.EvenSubset.matrix_swap_zero_one`,
  `TauCeti.EvenSubset.matrix_swap_zero_one_mul_swap_two_three_mul_swap_four_five`,
  `TauCeti.EvenSubset.matrix_cycleRange_four`: the values on `(12)`, `(12)(34)(56)` and `(12345)`.
* `TauCeti.EvenSubset.matrix_swap_zero_one_mul_swap_two_three`,
  `TauCeti.EvenSubset.matrix_swap_zero_one_mul_swap_two_four_mul_swap_three_five`: the values
  `I₄ + E₁₄ + E₂₃` and `I₄ + E₁₂ + E₃₄` on the involutions `(12)(34)` and `(12)(35)(46)`.
* `TauCeti.EvenSubset.matrix_swap`: transpositions act by symplectic transvections.
* `TauCeti.EvenSubset.permMulEquivSymplecticGroup`: the isomorphism `S₆ ≃* Sp₄(𝔽₂)`.
* `TauCeti.EvenSubset.exists_matrix_eq_iff`: the matrices `TauCeti.EvenSubset.matrix σ` are exactly
  the matrices preserving `TauCeti.EvenSubset.form`.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*, §8.1
  and Lemma 8.1.3.
-/

public section

namespace TauCeti.EvenSubset

open Matrix Equiv

/-- The coordinates, in the basis `e₁ = r₁ + r₂, e₂ = r₃ + r₄, e₃ = r₃ + r₅, e₄ = r₁ + r₆`, of
the class in `W = U⁰ / L` of a vector `x` of `U = 𝔽₂⁶`. On the sum-zero hyperplane `U⁰` this map
is surjective with kernel the line `L` of constant vectors. -/
def coord : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x := ![x 0 + x 5, x 0 + x 1 + x 3 + x 5, x 0 + x 1 + x 4 + x 5, x 0 + x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The section `u ↦ u₁ f₁ + u₂ f₂ + u₃ f₃ + u₄ f₄` of `TauCeti.EvenSubset.coord`, where
`f₁ = r₁ + r₂`, `f₂ = r₃ + r₄`, `f₃ = r₃ + r₅` and `f₄ = r₁ + r₆` lift the basis of `W`. -/
def lift : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun u := ![u 0 + u 3, u 0, u 1 + u 2, u 1, u 2, u 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem coord_apply (x : Fin 6 → ZMod 2) :
    coord x = ![x 0 + x 5, x 0 + x 1 + x 3 + x 5, x 0 + x 1 + x 4 + x 5, x 0 + x 1] :=
  (rfl)

theorem lift_apply (u : Fin 4 → ZMod 2) :
    lift u = ![u 0 + u 3, u 0, u 1 + u 2, u 1, u 2, u 3] :=
  (rfl)

/-- `TauCeti.EvenSubset.lift` is a section of `TauCeti.EvenSubset.coord`. -/
@[simp]
theorem coord_lift (u : Fin 4 → ZMod 2) : coord (lift u) = u := by
  ext i
  fin_cases i <;> simp [coord_apply, lift_apply] <;> ring_nf <;> reduce_mod_char

/-- The lifted vectors lie in the sum-zero hyperplane `U⁰`. -/
@[simp]
theorem sum_lift (u : Fin 4 → ZMod 2) : ∑ k, lift u k = 0 := by
  simp only [lift_apply, Fin.sum_univ_six]
  simp
  ring_nf
  reduce_mod_char

/-- The constant vectors, the line `L`, have coordinates zero. -/
@[simp]
theorem coord_const (t : ZMod 2) : coord (fun _ ↦ t) = 0 := by
  ext i
  fin_cases i <;> simp [coord_apply] <;> ring_nf <;> reduce_mod_char

/-- A vector of the sum-zero hyperplane is the lift of its coordinates plus a constant vector. -/
theorem lift_coord_add_const {x : Fin 6 → ZMod 2} (hx : ∑ k, x k = 0) :
    lift (coord x) + (fun _ ↦ x 0 + x 1 + x 5) = x := by
  have h2 : x 2 = x 0 + x 1 + x 3 + x 4 + x 5 := by
    rw [Fin.sum_univ_six] at hx
    linear_combination (norm := (ring_nf; reduce_mod_char)) hx
  ext k
  fin_cases k <;> simp [coord_apply, lift_apply, h2] <;> ring_nf <;> reduce_mod_char

/-- On the sum-zero hyperplane `U⁰`, the kernel of `TauCeti.EvenSubset.coord` is the line `L` of
constant vectors, so `coord` identifies `W = U⁰ / L` with `𝔽₂⁴`. -/
theorem coord_eq_zero_iff {x : Fin 6 → ZMod 2} (hx : ∑ k, x k = 0) :
    coord x = 0 ↔ ∃ t, x = fun _ ↦ t := by
  refine ⟨fun h ↦ ⟨x 0 + x 1 + x 5, ?_⟩, ?_⟩
  · have := lift_coord_add_const hx
    rwa [h, map_zero, zero_add, eq_comm] at this
  · rintro ⟨t, rfl⟩
    exact coord_const t

/-- The matrix, in the basis `e₁, …, e₄` of `W = U⁰ / L`, of the action of a permutation `σ` of
the six letters, which sends `rᵢ` to `r_{σ i}`. Its `j`-th column is the class of `σ fⱼ`. -/
noncomputable def matrix (σ : Perm (Fin 6)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  LinearMap.toMatrix' (coord ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) ⇑σ⁻¹ ∘ₗ lift)

/-- `matrix σ` acts on coordinates by lifting to `U⁰`, permuting and taking coordinates again. -/
theorem matrix_mulVec (σ : Perm (Fin 6)) (u : Fin 4 → ZMod 2) :
    matrix σ *ᵥ u = coord (lift u ∘ ⇑σ⁻¹) := by
  have h : LinearMap.funLeft (ZMod 2) (ZMod 2) ⇑σ⁻¹ (lift u) = lift u ∘ ⇑σ⁻¹ :=
    funext fun k ↦ LinearMap.funLeft_apply _ _ _ _ _
  rw [matrix, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply, h]

/-- The characterization of `TauCeti.EvenSubset.matrix`: on the sum-zero hyperplane, taking
coordinates intertwines the permutation action on `U` with `matrix σ`. -/
theorem coord_comp_inv {x : Fin 6 → ZMod 2} (hx : ∑ k, x k = 0) (σ : Perm (Fin 6)) :
    coord (x ∘ ⇑σ⁻¹) = matrix σ *ᵥ coord x := by
  conv_lhs => rw [← lift_coord_add_const hx]
  rw [matrix_mulVec, Pi.add_comp, map_add]
  exact add_eq_left.mpr (coord_const _)

@[simp]
theorem matrix_one : matrix 1 = 1 := by
  refine ext_iff_mulVec.mpr fun u ↦ ?_
  rw [matrix_mulVec, one_mulVec, inv_one, Perm.coe_one, Function.comp_id, coord_lift]

private theorem sum_lift_comp (u : Fin 4 → ZMod 2) (σ : Perm (Fin 6)) :
    ∑ k, (lift u ∘ ⇑σ) k = 0 :=
  (Equiv.sum_comp σ (lift u)).trans (sum_lift u)

@[simp]
theorem matrix_mul (σ τ : Perm (Fin 6)) : matrix (σ * τ) = matrix σ * matrix τ := by
  refine ext_iff_mulVec.mpr fun u ↦ ?_
  rw [← mulVec_mulVec, matrix_mulVec (σ * τ), matrix_mulVec τ,
    ← coord_comp_inv (sum_lift_comp u τ⁻¹) σ, _root_.mul_inv_rev, Perm.coe_mul, Function.comp_assoc]

/-- The matrix of `τ⁻¹` is a right inverse of the matrix of `τ`. -/
theorem matrix_mul_matrix_inv (τ : Perm (Fin 6)) : matrix τ * matrix τ⁻¹ = 1 := by
  rw [← matrix_mul, mul_inv_cancel, matrix_one]

/-- The matrices `TauCeti.EvenSubset.matrix τ` are invertible. -/
theorem isUnit_det_matrix (τ : Perm (Fin 6)) : IsUnit (matrix τ).det :=
  isUnit_det_of_right_inverse (matrix_mul_matrix_inv τ)

/-- The Gram matrix, in the basis `e₁, …, e₄`, of the alternating form on `W` induced by the dot
product of `U`: `e₁` pairs with `e₄` and `e₂` with `e₃`. Over `𝔽₂` it is `(0, S; -S, 0)` with `S`
the antidiagonal `2 × 2` identity. -/
def form : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

theorem form_def : form = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] :=
  (rfl)

/-- The form `TauCeti.EvenSubset.form` is its own inverse. -/
theorem form_mul_form : form * form = 1 := by
  rw [form_def]
  decide +kernel

/-- The form `TauCeti.EvenSubset.form` is nondegenerate. -/
theorem isUnit_det_form : IsUnit form.det :=
  isUnit_det_of_right_inverse form_mul_form

/-- The dot product of two lifted vectors is computed by `TauCeti.EvenSubset.form`. -/
theorem lift_dotProduct_lift (u v : Fin 4 → ZMod 2) : lift u ⬝ᵥ lift v = u ⬝ᵥ (form *ᵥ v) := by
  simp [lift_apply, form, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four, mulVec]
  ring_nf
  reduce_mod_char

/-- On the sum-zero hyperplane, the dot product of `U` is the form `TauCeti.EvenSubset.form`
evaluated on the coordinates in `W`. -/
theorem dotProduct_eq_coord_dotProduct {x y : Fin 6 → ZMod 2} (hx : ∑ k, x k = 0)
    (hy : ∑ k, y k = 0) : x ⬝ᵥ y = coord x ⬝ᵥ (form *ᵥ coord y) := by
  conv_lhs => rw [← lift_coord_add_const hx, ← lift_coord_add_const hy]
  have h₁ (u : Fin 4 → ZMod 2) (t : ZMod 2) : lift u ⬝ᵥ (fun _ ↦ t) = 0 := by
    rw [dotProduct, ← Finset.sum_mul, sum_lift, zero_mul]
  have h₂ (t : ZMod 2) (v : Fin 4 → ZMod 2) : (fun _ ↦ t) ⬝ᵥ lift v = 0 := by
    rw [dotProduct, ← Finset.mul_sum, sum_lift, mul_zero]
  have h₃ (t t' : ZMod 2) : (fun _ : Fin 6 ↦ t) ⬝ᵥ (fun _ ↦ t') = 0 := by
    revert t t'
    decide
  rw [add_dotProduct, dotProduct_add, dotProduct_add, lift_dotProduct_lift, h₁, h₂, h₃, add_zero,
    add_zero, add_zero]

/-- The matrices `TauCeti.EvenSubset.matrix σ` preserve the alternating form of `W`. -/
theorem transpose_matrix_mul_form_mul_matrix (σ : Perm (Fin 6)) :
    (matrix σ)ᵀ * form * matrix σ = form := by
  -- Compare the bilinear forms `u, v ↦ uᵀ M v` of both sides, lifting the coordinates to `U⁰`.
  refine LinearEquiv.injective Matrix.toBilin' (LinearMap.ext₂ fun u v ↦ ?_)
  have h := dotProduct_eq_coord_dotProduct (sum_lift_comp u σ⁻¹) (sum_lift_comp v σ⁻¹)
  rw [comp_equiv_dotProduct_comp_equiv, lift_dotProduct_lift, ← matrix_mulVec, ← matrix_mulVec] at h
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, ← h]

/-- The coordinates in `W` of the class of the even subset `{i, j}`, that is of `rᵢ + rⱼ`. -/
def pair (i j : Fin 6) : Fin 4 → ZMod 2 :=
  coord (Pi.single i 1 + Pi.single j 1)

theorem pair_def (i j : Fin 6) : pair i j = coord (Pi.single i 1 + Pi.single j 1) :=
  (rfl)

/-- The classes of distinct two-element subsets are nonzero. -/
theorem pair_ne_zero {i j : Fin 6} (hij : i ≠ j) : pair i j ≠ 0 := by
  revert i j
  decide +kernel

/-- Two two-element subsets have the same class in `W` exactly when they are equal. -/
theorem pair_eq_pair_iff {i j k l : Fin 6} (hij : i ≠ j) (hkl : k ≠ l) :
    pair i j = pair k l ↔ i = k ∧ j = l ∨ i = l ∧ j = k := by
  revert i j k l
  decide +kernel

/-- Every nonzero vector of `W` is the class of a two-element subset; with
`TauCeti.EvenSubset.pair_eq_pair_iff`, the fifteen pairs of letters are the fifteen nonzero
vectors of `W`. -/
theorem exists_pair_eq {u : Fin 4 → ZMod 2} (hu : u ≠ 0) : ∃ i j, i ≠ j ∧ pair i j = u := by
  revert u
  decide +kernel

private theorem sum_single_add_single (i j : Fin 6) :
    ∑ k, (Pi.single i 1 + Pi.single j 1 : Fin 6 → ZMod 2) k = 0 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true]
  decide

/-- A permutation maps the class of `{i, j}` to the class of `{σ i, σ j}`. -/
@[simp]
theorem matrix_mulVec_pair (σ : Perm (Fin 6)) (i j : Fin 6) :
    matrix σ *ᵥ pair i j = pair (σ i) (σ j) := by
  rw [pair_def, ← coord_comp_inv (sum_single_add_single i j), pair_def, Pi.add_comp,
    Pi.single_comp_equiv, Pi.single_comp_equiv, Perm.inv_def, symm_symm]

/-- **Transpositions act by symplectic transvections.** The transposition `(i j)` acts on `W` by
the transvection `u ↦ u + ω(v, u) v`, where `v` is the class of `{i, j}` and `ω` is the form
`TauCeti.EvenSubset.form`. -/
theorem matrix_swap (i j : Fin 6) :
    matrix (swap i j) = form.unitaryTransvection (RingHom.id (ZMod 2)) (pair i j) 1 := by
  refine ext_iff_mulVec.mpr fun u ↦ ?_
  rw [unitaryTransvection_mulVec, RingHom.coe_id, Function.id_comp, one_mul]
  have hswap : lift u ∘ ⇑(swap i j) =
      lift u + (lift u i + lift u j) • (Pi.single i 1 + Pi.single j 1) := by
    ext k
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      swap_apply_def]
    split_ifs <;> subst_vars <;> ring_nf <;> reduce_mod_char
  have hpair : pair i j ⬝ᵥ (form *ᵥ u) = lift u i + lift u j := by
    rw [pair_def, ← coord_lift u, ← dotProduct_eq_coord_dotProduct (sum_single_add_single i j)
      (sum_lift _), coord_lift, add_dotProduct, single_one_dotProduct, single_one_dotProduct]
  rw [matrix_mulVec, swap_inv, hswap, map_add, map_smul, coord_lift, hpair, pair_def]

/-- A permutation acting trivially on `W` fixes every two-element subset, hence every letter. -/
private theorem eq_one_of_matrix_eq_one {ρ : Perm (Fin 6)} (hρ : matrix ρ = 1) : ρ = 1 := by
  have h : ∀ i j, i ≠ j → ρ i = i ∨ ρ i = j := by
    intro i j hij
    have := matrix_mulVec_pair ρ i j
    rw [hρ, one_mulVec, eq_comm, pair_eq_pair_iff (ρ.injective.ne hij) hij] at this
    tauto
  refine Equiv.ext fun i ↦ ?_
  rw [Perm.one_apply]
  rcases h i (i + 1) (by fin_cases i <;> decide) with h1 | h1
  · exact h1
  rcases h i (i + 2) (by fin_cases i <;> decide) with h2 | h2
  · exact h2
  exact absurd (h1.symm.trans h2) (by fin_cases i <;> decide)

/-- `S₆` acts faithfully on `W`. -/
theorem matrix_injective : Function.Injective matrix := by
  intro σ τ h
  have : matrix (τ⁻¹ * σ) = 1 := by
    rw [matrix_mul, h, ← matrix_mul, inv_mul_cancel, matrix_one]
  exact (inv_mul_eq_one.mp (eq_one_of_matrix_eq_one this)).symm

/-- Only the identity acts trivially on `W`. -/
@[simp]
theorem matrix_eq_one_iff {σ : Perm (Fin 6)} : matrix σ = 1 ↔ σ = 1 := by
  rw [← matrix_one, matrix_injective.eq_iff]

/-- The transposition `(12)` acts by the transvection `I₄ + E₁₄`. -/
theorem matrix_swap_zero_one :
    matrix (swap 0 1) = !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  decide +kernel

/-- The triple transposition `(12)(34)(56)` acts by `(I₂, I₂; 0, I₂)`. -/
theorem matrix_swap_zero_one_mul_swap_two_three_mul_swap_four_five :
    matrix (swap 0 1 * swap 2 3 * swap 4 5) =
      !![1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1] := by
  decide +kernel

/-- The five-cycle `(12345)`, which is `Fin.cycleRange 4` on `Fin 6`, acts by the matrix with
rows `(0,0,1,1), (1,1,0,0), (1,1,1,0), (1,0,1,1)`. -/
theorem matrix_cycleRange_four :
    matrix (Fin.cycleRange 4) = !![0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 1, 0; 1, 0, 1, 1] := by
  decide +kernel

/-- The double transposition `(12)(34)` acts by `I₄ + E₁₄ + E₂₃`. -/
theorem matrix_swap_zero_one_mul_swap_two_three :
    matrix (swap 0 1 * swap 2 3) = !![1, 0, 0, 1; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  decide +kernel

/-- The triple transposition `(12)(35)(46)` acts by `I₄ + E₁₂ + E₃₄`. -/
theorem matrix_swap_zero_one_mul_swap_two_four_mul_swap_three_five :
    matrix (swap 0 1 * swap 2 4 * swap 3 5) =
      !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1] := by
  decide +kernel

/-- The reordering `e₁, e₂, e₄, e₃` of the basis of `W` as the standard symplectic index
`inl 0, inl 1, inr 0, inr 1` of `Matrix.J (Fin 2)`. -/
def symplecticIndex : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (swap (2 : Fin 4) 3).trans (finSumFinEquiv (m := 2) (n := 2)).symm

@[simp]
theorem symplecticIndex_symm_inl_zero : symplecticIndex.symm (.inl 0) = 0 := by
  decide

@[simp]
theorem symplecticIndex_symm_inl_one : symplecticIndex.symm (.inl 1) = 1 := by
  decide

@[simp]
theorem symplecticIndex_symm_inr_zero : symplecticIndex.symm (.inr 0) = 3 := by
  decide

@[simp]
theorem symplecticIndex_symm_inr_one : symplecticIndex.symm (.inr 1) = 2 := by
  decide

/-- Reordering the basis carries `TauCeti.EvenSubset.form` to the standard alternating form
`Matrix.J (Fin 2) (ZMod 2)`. -/
theorem reindex_form : reindex symplecticIndex symplecticIndex form = J (Fin 2) (ZMod 2) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> decide +kernel

/-- The form `TauCeti.EvenSubset.form` is `Matrix.J (Fin 2) (ZMod 2)` read back in the basis
`e₁, …, e₄`. -/
private theorem form_eq_reindex_J :
    form = reindex symplecticIndex.symm symplecticIndex.symm (J (Fin 2) (ZMod 2)) := by
  rw [← reindex_form, ← reindex_symm, Equiv.symm_apply_apply]

/-- In the reordered basis the matrices `TauCeti.EvenSubset.matrix σ` are symplectic. -/
theorem reindex_matrix_mem (σ : Perm (Fin 6)) :
    reindex symplecticIndex symplecticIndex (matrix σ) ∈ symplecticGroup (Fin 2) (ZMod 2) := by
  have := transpose_matrix_mul_form_mul_matrix σ
  rw [form_eq_reindex_J, transpose_mul_reindex_J_mul_eq_iff, Equiv.symm_symm] at this
  exact this

/-- The action of `S₆` on `W` as a homomorphism to Mathlib's `Sp₄(𝔽₂)`. -/
private noncomputable def toSymplecticGroup : Perm (Fin 6) →* symplecticGroup (Fin 2) (ZMod 2) where
  toFun σ := ⟨reindex symplecticIndex symplecticIndex (matrix σ), reindex_matrix_mem σ⟩
  map_one' := Subtype.ext <| by
    rw [Subtype.coe_mk, matrix_one, reindex_apply, submatrix_one_equiv, Submonoid.coe_one]
  map_mul' σ τ := Subtype.ext <| by
    rw [Subtype.coe_mk, Submonoid.coe_mul, Subtype.coe_mk, Subtype.coe_mk, matrix_mul,
      ← coe_reindexAlgEquiv (ZMod 2) (ZMod 2), map_mul]

/-- The action of `S₆` on `W` is injective, and `|S₆| = 720 = |Sp₄(𝔽₂)|`. -/
private theorem toSymplecticGroup_bijective : Function.Bijective toSymplecticGroup := by
  refine (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun σ τ h ↦ matrix_injective ((reindex _ _).injective (congrArg Subtype.val h)), ?_⟩
  rw [Matrix.card_symplecticGroup_field (Fin 2) (ZMod 2), Nat.card_eq_fintype_card,
    Fintype.card_perm]
  simp [Finset.prod_range_succ, Nat.factorial]

/-- **The exceptional isomorphism `S₆ ≃* Sp₄(𝔽₂)`**, given by the action of the permutations of
six letters on the even subsets modulo the full set, in the basis `e₁, e₂, e₄, e₃`. -/
noncomputable def permMulEquivSymplecticGroup : Perm (Fin 6) ≃* symplecticGroup (Fin 2) (ZMod 2) :=
  MulEquiv.ofBijective toSymplecticGroup toSymplecticGroup_bijective

@[simp]
theorem coe_permMulEquivSymplecticGroup_apply (σ : Perm (Fin 6)) :
    (permMulEquivSymplecticGroup σ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) =
      reindex symplecticIndex symplecticIndex (matrix σ) :=
  (rfl)

/-- **The image of `S₆` is the isometry group of the form.** A matrix is
`TauCeti.EvenSubset.matrix σ` for some permutation `σ` exactly when it preserves
`TauCeti.EvenSubset.form`. -/
theorem exists_matrix_eq_iff {A : Matrix (Fin 4) (Fin 4) (ZMod 2)} :
    (∃ σ, matrix σ = A) ↔ Aᵀ * form * A = form := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ transpose_matrix_mul_form_mul_matrix σ, fun hA ↦ ?_⟩
  rw [form_eq_reindex_J, transpose_mul_reindex_J_mul_eq_iff, Equiv.symm_symm] at hA
  refine ⟨permMulEquivSymplecticGroup.symm ⟨_, hA⟩,
    (reindex symplecticIndex symplecticIndex).injective ?_⟩
  rw [← coe_permMulEquivSymplecticGroup_apply, MulEquiv.apply_symm_apply]

end TauCeti.EvenSubset
