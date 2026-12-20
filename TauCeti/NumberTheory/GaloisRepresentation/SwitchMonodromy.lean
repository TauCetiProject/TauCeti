/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.CyclicLaplacian
public import TauCeti.LinearAlgebra.Matrix.Block.Frame
public import TauCeti.LinearAlgebra.Matrix.CyclicLaplacian
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.Transvection.Pow

/-!
# The switch coefficient and words in two opposite unipotents

Let `C → B` be the cyclic cover of degree `n` of an elliptic curve used to switch primes in the
modularity of elliptic curves over imaginary quadratic fields, and `θ` a character of its deck
group `μ_n` with value `u = θ(ζ)` on a generator. On the `θ`-part of its first homology, the local
monodromies at two degenerations of the family are the opposite unipotents
`[[1, σ c(u)], [0, 1]]` and `[[1, 0], [τ c(u), 1]]`, where `σ, τ ∈ {1, -1}` are Picard–Lefschetz
signs and
`c(u) = 2 - u - u⁻¹ = -(u - 1)² / u`
is the value at `u` of the cyclic Laplacian `2 - u - u⁻¹` of the group ring. This file studies
these matrices over an arbitrary field, such as the residue field of a coefficient prime `ℓ`.

The scalar `c(u)` is `TauCeti.switchCoefficient u`. It is invariant under `u ↦ u⁻¹`, commutes
with field homomorphisms, and vanishes at a nonzero `u` only for `u = 1`. At a primitive cube root
of unity it is `3`. When it is nonzero, the two unipotents have the distinct fixed lines `K e₀` and
`K e₁` (`Matrix.transvection_mulVec_eq_self_iff`), do not commute
(`Matrix.commute_transvection_transvection_iff`) and have no common invariant line
(`Matrix.eq_bot_or_eq_top_of_transvection_mulVec_mem`).

`TauCeti.switchMonodromyWord c σ τ k` is the word `[[1, σ c], [0, 1]] [[1, 0], [τ c, 1]]ᵏ`. It has
determinant one and trace `2 + σ τ k c²`, so it has distinct eigenvalues exactly when
`σ τ k c² ≠ 0` and `σ τ k c² ≠ -4`. One word length then serves for all characters of a given
order and both sign products `σ τ = ±1`:

* for characters of order three (`c = 3`) and the word of length `k = 2`, the traces are `20` and
  `-16`, and the word is regular in every characteristic other than `2`, `3`, `7` and `11`, in
  particular modulo `5` and modulo every prime `p > 11`
  (`IsPrimitiveRoot.separable_charpoly_switchMonodromyWord_two` and
  `IsPrimitiveRoot.separable_charpoly_switchMonodromyWord_two_of_charP`);
* in characteristic three, for every nonzero `u` with `u²⁰ ≠ 1`, the word of length `k = 1` is
  regular (`TauCeti.separable_charpoly_switchMonodromyWord_one_of_charP_three`). This rests on
  the fact that in characteristic three `c(u)² = 4` forces `u⁴ = 1` and `c(u)² = -4` forces
  `u¹⁰ = 1`. It applies to characters of every prime order `p > 5`.

The two opposite unipotents are the restrictions to a character part of the monodromies on the whole
first homology. By Theorem 4.5 of the preprint, in an integral symplectic basis
`(a_i, b_i)_{i ∈ ℤ/m}` on which the deck generator acts by `i ↦ i + 1`, the two monodromies are the
block matrices `[[1, σ L], [0, 1]]` and `[[1, 0], [τ L, 1]]` in the cyclic Laplacian
`L = TauCeti.cyclicLaplacian m`. For an additive character `ψ` of `ℤ/m`, the word
`[[1, σ L], [0, 1]] [[1, 0], [τ L, 1]]ᵏ` maps the span of `(ψ, 0)` and `(0, ψ)`, the columns of
`TauCeti.blockFrame ψ`, into itself, and acts there by the switch monodromy word with coefficient
`c(ψ 1)` (`TauCeti.blockFrame_mul_switchMonodromyWord_switchCoefficient`). These block matrices
are the matrices of the multitwists along the adjacent differences `a_i - a_{i+1}` and
`b_i - b_{i+1}`, the vanishing cycles of the two degenerations, so the word in the two
multitwists acts on the character part by the switch monodromy word
(`TauCeti.blockFrame_mul_switchMonodromyWord_eq_toMatrix_multitwist`).

## Main definitions

* `TauCeti.switchCoefficient`: the scalar `c(u) = 2 - u - u⁻¹`.
* `TauCeti.switchMonodromyWord`: the word `[[1, σ c], [0, 1]] [[1, 0], [τ c, 1]]ᵏ`.

## Main results

* `TauCeti.mul_switchCoefficient`: `u c(u) = -(u - 1)²`.
* `TauCeti.switchCoefficient_eq_zero_iff`: `c(u) = 0 ↔ u = 1` for `u ≠ 0`.
* `TauCeti.pow_four_eq_one_of_switchCoefficient_sq_eq_four`,
  `TauCeti.pow_ten_eq_one_of_switchCoefficient_sq_eq_neg_four`: the characteristic three bounds.
* `TauCeti.det_switchMonodromyWord`, `TauCeti.trace_switchMonodromyWord`.
* `TauCeti.separable_charpoly_switchMonodromyWord_iff`: the regularity criterion.
* `IsPrimitiveRoot.separable_charpoly_switchMonodromyWord_two`,
  `TauCeti.separable_charpoly_switchMonodromyWord_one_of_charP_three`: one regular word for all
  characters of order three, respectively for all `u` with `u²⁰ ≠ 1` in characteristic three.
* `TauCeti.blockFrame_mul_switchMonodromyWord_switchCoefficient`: on the span of `(ψ, 0)` and
  `(0, ψ)`, for an additive character `ψ` of `ℤ/m`, the word
  `[[1, σ L], [0, 1]] [[1, 0], [τ L, 1]]ᵏ` in the cyclic Laplacian `L` acts by the switch
  monodromy word with coefficient `c(ψ 1)`.
* `TauCeti.blockFrame_mul_switchMonodromyWord_eq_toMatrix_multitwist`: the same for the word in
  the multitwists along the adjacent differences of the two halves of a symplectic basis.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, preprint dated
  4 October 2026, Theorem 4.5 (the two monodromies in one basis) and Lemma 8.1 (their
  irreducibility and regular words).
-/

public section

open Matrix Polynomial

namespace TauCeti

section Coefficient

variable {K : Type*} [Field K] {u : K}

/-- The *switch coefficient* `c(u) = 2 - u - u⁻¹`, the value at `u` of the cyclic Laplacian
`2 - u - u⁻¹`. For `u` the value of a character of the deck group of a cyclic cover, it is the
off-diagonal entry of the two local unipotent monodromies on the corresponding character part. -/
def switchCoefficient (u : K) : K :=
  2 - u - u⁻¹

theorem switchCoefficient_def (u : K) : switchCoefficient u = 2 - u - u⁻¹ :=
  (rfl)

/-- The switch coefficient is invariant under inversion, so a character and its inverse give the
same coefficient. -/
@[simp]
theorem switchCoefficient_inv (u : K) : switchCoefficient u⁻¹ = switchCoefficient u := by
  simp only [switchCoefficient_def, inv_inv]
  ring

@[simp]
theorem switchCoefficient_one : switchCoefficient (1 : K) = 0 := by
  rw [switchCoefficient_def, inv_one]
  ring

@[simp]
theorem switchCoefficient_neg_one : switchCoefficient (-1 : K) = 4 := by
  rw [switchCoefficient_def, inv_neg, inv_one]
  ring

theorem switchCoefficient_two : switchCoefficient (2 : K) = -2⁻¹ := by
  rw [switchCoefficient_def]
  ring

/-- The switch coefficient commutes with field homomorphisms, such as the reduction of a
characteristic zero character value to a residue field. -/
@[simp]
theorem map_switchCoefficient {L : Type*} [Field L] (f : K →+* L) (u : K) :
    f (switchCoefficient u) = switchCoefficient (f u) := by
  simp [switchCoefficient_def, map_inv₀, map_ofNat]

/-- **Factorization of the switch coefficient**: `u c(u) = -(u - 1)²`. -/
theorem mul_switchCoefficient (hu : u ≠ 0) : u * switchCoefficient u = -(u - 1) ^ 2 := by
  rw [switchCoefficient_def, mul_sub, mul_sub, mul_inv_cancel₀ hu]
  ring

theorem switchCoefficient_eq_neg_sq_div (hu : u ≠ 0) :
    switchCoefficient u = -(u - 1) ^ 2 / u := by
  rw [eq_div_iff hu, mul_comm, mul_switchCoefficient hu]

/-- **The switch coefficient vanishes only at the trivial character**: for `u ≠ 0`,
`c(u) = 0 ↔ u = 1`. -/
theorem switchCoefficient_eq_zero_iff (hu : u ≠ 0) : switchCoefficient u = 0 ↔ u = 1 := by
  rw [← mul_eq_zero_iff_left hu, mul_switchCoefficient hu, neg_eq_zero, sq_eq_zero_iff,
    sub_eq_zero]

/-- At a primitive cube root of unity the switch coefficient is `3`. -/
theorem _root_.IsPrimitiveRoot.switchCoefficient_eq_three (hu : IsPrimitiveRoot u 3) :
    switchCoefficient u = 3 := by
  have hu0 : u ≠ 0 := hu.ne_zero three_ne_zero
  have h := hu.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  rw [← mul_right_inj' hu0, mul_switchCoefficient hu0]
  linear_combination (-1 : K) * h

/-- In characteristic three, `c(u)² = 4` forces `u⁴ = 1`. Indeed `u² (c(u)² - 4)` is then
`(u² + 1) (u + 1)²`. -/
theorem pow_four_eq_one_of_switchCoefficient_sq_eq_four [CharP K 3] (hu : u ≠ 0)
    (h : switchCoefficient u ^ 2 = 4) : u ^ 4 = 1 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hc := mul_switchCoefficient hu
  have key : (u ^ 2 + 1) * (u + 1) ^ 2 = 0 := by
    linear_combination (-(u * switchCoefficient u - (u - 1) ^ 2)) * hc + u ^ 2 * h +
      (2 * u ^ 3 + 2 * u) * h3
  rcases mul_eq_zero.1 key with h' | h'
  · linear_combination (u ^ 2 - 1) * h'
  · rw [sq_eq_zero_iff, add_eq_zero_iff_eq_neg] at h'
    rw [h']
    norm_num

/-- In characteristic three, `c(u)² = -4` forces `u¹⁰ = 1`. Indeed `u² (c(u)² + 4)` is then
`u⁴ - u³ + u² - u + 1`, which divides `u⁵ + 1`. -/
theorem pow_ten_eq_one_of_switchCoefficient_sq_eq_neg_four [CharP K 3] (hu : u ≠ 0)
    (h : switchCoefficient u ^ 2 = -4) : u ^ 10 = 1 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hc := mul_switchCoefficient hu
  linear_combination (u ^ 5 - 1) * (u + 1) *
    ((-(u * switchCoefficient u - (u - 1) ^ 2)) * hc + u ^ 2 * h + (u ^ 3 - 3 * u ^ 2 + u) * h3)

end Coefficient

section Word

variable {R : Type*} [CommRing R]

/-- The *switch monodromy word* `[[1, σ c], [0, 1]] [[1, 0], [τ c, 1]]ᵏ` in the two opposite
unipotents with off-diagonal entries `σ c` and `τ c`. For `c` a switch coefficient and signs
`σ, τ ∈ {1, -1}`, these unipotents are the two local monodromies on a character part of the
first homology of a cyclic cover. -/
def switchMonodromyWord (c σ τ : R) (k : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  transvection 0 1 (σ * c) * transvection 1 0 (τ * c) ^ k

theorem switchMonodromyWord_def (c σ τ : R) (k : ℕ) :
    switchMonodromyWord c σ τ k = transvection 0 1 (σ * c) * transvection 1 0 (τ * c) ^ k :=
  (rfl)

/-- The entries of the switch monodromy word. -/
theorem switchMonodromyWord_fin_two (c σ τ : R) (k : ℕ) :
    switchMonodromyWord c σ τ k = !![1 + σ * τ * k * c ^ 2, σ * c; k * (τ * c), 1] := by
  rw [switchMonodromyWord_def, transvection_pow (by decide)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection, Matrix.mul_apply, Fin.sum_univ_two, sq, mul_comm, mul_left_comm,
      mul_assoc]

@[simp]
theorem switchMonodromyWord_zero (c σ τ : R) :
    switchMonodromyWord c σ τ 0 = transvection 0 1 (σ * c) := by
  rw [switchMonodromyWord_def, pow_zero, Matrix.mul_one]

@[simp]
theorem det_switchMonodromyWord (c σ τ : R) (k : ℕ) : (switchMonodromyWord c σ τ k).det = 1 := by
  rw [switchMonodromyWord_fin_two, det_fin_two_of]
  ring

@[simp]
theorem trace_switchMonodromyWord (c σ τ : R) (k : ℕ) :
    (switchMonodromyWord c σ τ k).trace = 2 + σ * τ * k * c ^ 2 := by
  rw [switchMonodromyWord_fin_two, trace_fin_two_of]
  ring

/-- The switch monodromy word commutes with ring homomorphisms, such as reduction modulo a
coefficient prime. -/
@[simp]
theorem map_switchMonodromyWord {S : Type*} [CommRing S] (f : R →+* S) (c σ τ : R) (k : ℕ) :
    (switchMonodromyWord c σ τ k).map f = switchMonodromyWord (f c) (f σ) (f τ) k := by
  rw [switchMonodromyWord_fin_two, switchMonodromyWord_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Word

section Regular

variable {K : Type*} [Field K] {c σ τ u : K} {k : ℕ}

/-- **Regularity of a switch monodromy word**: it has distinct eigenvalues exactly when
`σ τ k c²` is neither `0` nor `-4`. -/
theorem separable_charpoly_switchMonodromyWord_iff :
    (switchMonodromyWord c σ τ k).charpoly.Separable ↔
      σ * τ * k * c ^ 2 ≠ 0 ∧ σ * τ * k * c ^ 2 ≠ -4 := by
  rw [separable_charpoly_iff_of_det_eq_one_fin_two (det_switchMonodromyWord c σ τ k),
    trace_switchMonodromyWord]
  grind

/-- **One word for all signs**: if `k c²` is none of `0`, `4` and `-4`, the switch monodromy word
of length `k` has distinct eigenvalues whenever the product `σ τ` of the signs is `1` or `-1`. -/
theorem separable_charpoly_switchMonodromyWord_of_sign (hστ : σ * τ = 1 ∨ σ * τ = -1)
    (h₀ : (k : K) * c ^ 2 ≠ 0) (h₄ : (k : K) * c ^ 2 ≠ 4) (h₄' : (k : K) * c ^ 2 ≠ -4) :
    (switchMonodromyWord c σ τ k).charpoly.Separable := by
  rw [separable_charpoly_switchMonodromyWord_iff]
  have he : σ * τ * k * c ^ 2 = σ * τ * (k * c ^ 2) := by ring
  rcases hστ with h | h <;> rw [he, h]
  · rw [one_mul]
    exact ⟨h₀, h₄'⟩
  · rw [neg_one_mul, neg_ne_zero, Ne, Ne, neg_inj]
    exact ⟨h₀, h₄⟩

/-- **The regular word for characters of order three**: at a primitive cube root of unity `u`,
the switch monodromy word of length `2` has trace `20` or `-16` and distinct eigenvalues for both
sign products `σ τ = ±1`, as long as `2`, `7` and `11` are nonzero in `K`. -/
theorem _root_.IsPrimitiveRoot.separable_charpoly_switchMonodromyWord_two
    (hu : IsPrimitiveRoot u 3) (h₂ : (2 : K) ≠ 0) (h₇ : (7 : K) ≠ 0) (h₁₁ : (11 : K) ≠ 0)
    (hστ : σ * τ = 1 ∨ σ * τ = -1) :
    (switchMonodromyWord (switchCoefficient u) σ τ 2).charpoly.Separable := by
  have h₃ : (3 : K) ≠ 0 := by
    have := hu.neZero'
    exact_mod_cast NeZero.ne ((3 : ℕ) : K)
  refine separable_charpoly_switchMonodromyWord_of_sign hστ ?_ ?_ ?_ <;>
    rw [hu.switchCoefficient_eq_three] <;> push_cast
  · exact mul_ne_zero h₂ (pow_ne_zero 2 h₃)
  · intro h
    exact mul_ne_zero h₂ h₇ (by linear_combination h)
  · intro h
    exact mul_ne_zero h₂ h₁₁ (by linear_combination h)

/-- **The regular word modulo `5` and modulo large primes**: in characteristic `ℓ` with `ℓ = 5` or
`ℓ > 11`, the switch monodromy word of length `2` at a primitive cube root of unity has distinct
eigenvalues for both sign products `σ τ = ±1`. -/
theorem _root_.IsPrimitiveRoot.separable_charpoly_switchMonodromyWord_two_of_charP {ℓ : ℕ}
    [CharP K ℓ] (hℓ : ℓ = 5 ∨ 11 < ℓ) (hu : IsPrimitiveRoot u 3)
    (hστ : σ * τ = 1 ∨ σ * τ = -1) :
    (switchMonodromyWord (switchCoefficient u) σ τ 2).charpoly.Separable := by
  -- The primes `2`, `7` and `11` are nonzero in `K`.
  have hne (q : ℕ) (hq : q ∈ ({2, 7, 11} : Finset ℕ)) : (q : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K ℓ]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hℓ with rfl | hℓ
    · rcases hq with rfl | rfl | rfl <;> norm_num
    · exact fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  exact hu.separable_charpoly_switchMonodromyWord_two (by exact_mod_cast hne 2 (by simp))
    (by exact_mod_cast hne 7 (by simp)) (by exact_mod_cast hne 11 (by simp)) hστ

/-- **The regular word in characteristic three**: for a nonzero `u` in characteristic three with
`u ^ 20 ≠ 1`, for instance a primitive `p`-th root of unity for a prime `p > 5`, the switch
monodromy word of length `1` has distinct eigenvalues for both sign products `σ τ = ±1`. -/
theorem separable_charpoly_switchMonodromyWord_one_of_charP_three [CharP K 3] (hu₀ : u ≠ 0)
    (hu : u ^ 20 ≠ 1) (hστ : σ * τ = 1 ∨ σ * τ = -1) :
    (switchMonodromyWord (switchCoefficient u) σ τ 1).charpoly.Separable := by
  refine separable_charpoly_switchMonodromyWord_of_sign hστ ?_ ?_ ?_ <;>
    rw [Nat.cast_one, one_mul]
  · refine pow_ne_zero 2 fun h ↦ hu ?_
    rw [(switchCoefficient_eq_zero_iff hu₀).1 h, one_pow]
  · intro h
    rw [show 20 = 4 * 5 by rfl, pow_mul, pow_four_eq_one_of_switchCoefficient_sq_eq_four hu₀ h,
      one_pow] at hu
    exact hu rfl
  · intro h
    rw [show 20 = 10 * 2 by rfl, pow_mul,
      pow_ten_eq_one_of_switchCoefficient_sq_eq_neg_four hu₀ h, one_pow] at hu
    exact hu rfl

end Regular

section Character

variable {m : ℕ} [NeZero m]

/-- **The switch monodromy word on a character part**: let `L` be the cyclic Laplacian of `ℤ/m`
and `ψ` an additive character of `ℤ/m` with values in `R`. For the block matrices
`T_a = [[1, σ L], [0, 1]]` and `T_b = [[1, 0], [τ L, 1]]`, the word `T_a T_bᵏ` maps the span of
the two columns of `blockFrame ψ`, which are `ψ` in each of the two blocks of `ℤ/m ⊕ ℤ/m`, into
itself, and acts there, in the basis of these columns, by the switch monodromy word with
coefficient `2 - ψ 1 - ψ (-1)`. -/
theorem blockFrame_mul_switchMonodromyWord {R : Type*} [CommRing R] (σ τ : R) (k : ℕ)
    (ψ : AddChar (ZMod m) R) :
    blockFrame ⇑ψ * switchMonodromyWord (2 - ψ 1 - ψ (-1)) σ τ k =
      fromBlocks 1 (σ • cyclicLaplacian m R) 0 1 *
        fromBlocks 1 0 (τ • cyclicLaplacian m R) 1 ^ k * blockFrame ⇑ψ := by
  have hL (s : R) :
      (s • cyclicLaplacian m R) *ᵥ ⇑ψ = (s * (2 - ψ 1 - ψ (-1))) • ⇑ψ := by
    rw [smul_mulVec, cyclicLaplacian_mulVec_addChar, smul_smul]
  rw [switchMonodromyWord_def, ← Matrix.mul_assoc, blockFrame_mul_transvection_zero_one (hL σ),
    Matrix.mul_assoc, blockFrame_mul_transvection_one_zero_pow (hL τ), Matrix.mul_assoc]

/-- **The switch monodromy word on a character part, over a field**: the word
`[[1, σ L], [0, 1]] [[1, 0], [τ L, 1]]ᵏ` in the cyclic Laplacian `L` of `ℤ/m` maps the span of
the two columns of `blockFrame ψ` into itself, and acts there by the switch monodromy word whose
coefficient is the switch coefficient `c(ψ 1)` of the character value `ψ 1`. -/
theorem blockFrame_mul_switchMonodromyWord_switchCoefficient {K : Type*} [Field K] (σ τ : K)
    (k : ℕ) (ψ : AddChar (ZMod m) K) :
    blockFrame ⇑ψ * switchMonodromyWord (switchCoefficient (ψ 1)) σ τ k =
      fromBlocks 1 (σ • cyclicLaplacian m K) 0 1 *
        fromBlocks 1 0 (τ • cyclicLaplacian m K) 1 ^ k * blockFrame ⇑ψ := by
  rw [switchCoefficient_def, ← AddChar.map_neg_eq_inv]
  exact blockFrame_mul_switchMonodromyWord σ τ k ψ

/-- **The word in the two multitwists of a symplectic basis on a character part**: let `B` be a
bilinear form with Gram matrix `J` in a basis `e` indexed by `ℤ/m ⊕ ℤ/m`, let `T_a` be the
multitwist along the differences `e (inl i) - e (inl (i + 1))` with multiplicities `c`, and `T_b`
the multitwist along the differences `e (inr i) - e (inr (i + 1))` with multiplicities `d`. For an
additive character `ψ` of `ℤ/m`, the matrix of `T_a T_bᵏ` in `e` maps the span of the two columns
of `blockFrame ψ` into itself, and acts there by the switch monodromy word with signs `c` and `-d`
and coefficient `2 - ψ 1 - ψ (-1)`. -/
theorem blockFrame_mul_switchMonodromyWord_eq_toMatrix_multitwist {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
    {e : Module.Basis (ZMod m ⊕ ZMod m) R M} (he : B.toMatrix e = J (ZMod m) R)
    (c d : R) (k : ℕ) (ψ : AddChar (ZMod m) R) :
    blockFrame ⇑ψ * switchMonodromyWord (2 - ψ 1 - ψ (-1)) c (-d) k =
      LinearMap.toMatrix e e
          ((LinearMap.BilinForm.isAlt_of_toMatrix_eq_J he).multitwist
              (fun i ↦ e (.inl i) - e (.inl (i + 1)))
              (LinearMap.BilinForm.pairwise_apply_sub_apply_add_one_eq_zero_inl he) (fun _ ↦ c) *
            (LinearMap.BilinForm.isAlt_of_toMatrix_eq_J he).multitwist
              (fun i ↦ e (.inr i) - e (.inr (i + 1)))
              (LinearMap.BilinForm.pairwise_apply_sub_apply_add_one_eq_zero_inr he) (fun _ ↦ d) ^ k
            ).val.toLinearMap *
        blockFrame ⇑ψ := by
  rw [LinearMap.BilinForm.toMatrix_multitwist_sub_add_one_inl_mul_inr_pow he]
  exact blockFrame_mul_switchMonodromyWord c (-d) k ψ

end Character

end TauCeti
