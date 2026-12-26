/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Fourier.ZMod.CirculantNorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stencils, their symbols and their matrices on periodic grids

A constant-coefficient finite difference operator on the line is given by a *stencil*, a finitely
supported `a : ℤ →₀ ℂ`: it sends a grid function `u` to `j ↦ ∑ₘ aₘ u (j + m)`. This file sets up
the two objects of von Neumann's stability analysis of such operators.

* The *symbol* `TauCeti.stencilSymbol a θ = ∑ₘ aₘ e^(imθ)`, a `2π`-periodic trigonometric
  polynomial: the factor by which the operator multiplies the Fourier mode `j ↦ e^(ijθ)`.
* The *stencil matrix* `TauCeti.stencilMatrix a N`, the matrix of the operator on the periodic
  grid `ZMod N`. It is the circulant matrix whose first column has entry `∑ {aₘ : -m ≡ r}` at `r`.

The discrete Fourier transform of that first column at `k : ZMod N` is the symbol at the grid
frequency `θₖ = 2π k.val / N`, so the character `j ↦ e^(2πijk/N)` is an eigenvector of the
stencil matrix with eigenvalue `ρ_a(θₖ)`. For a two-level scheme `B uⁿ⁺¹ = A uⁿ` with stencils `b`
and `a` and a symbol `ρ_b` without zeros at the grid frequencies, the `ℓ²` operator norm of the
`n`-th power of its step matrix `B⁻¹ A` is therefore the `n`-th power of the largest modulus of the
amplification factor `ρ_a / ρ_b` at the grid frequencies.

## Main definitions

* `TauCeti.stencilSymbol a θ`: the symbol `∑ₘ aₘ e^(imθ)` of the stencil `a`.
* `TauCeti.stencilMatrix a N`: the matrix of the stencil `a` on `ZMod N`.

## Main results

* `TauCeti.stencilMatrix_mulVec_apply`: the stencil matrix sends `u` to `j ↦ ∑ₘ aₘ u (j + m)`.
* `TauCeti.stencilMatrix_mulVec_stdAddChar_mul`: the characters are eigenvectors of the stencil
  matrix, with the symbol at the grid frequencies as eigenvalues.
* `TauCeti.isUnit_stencilMatrix_iff`: the stencil matrix is invertible exactly when the symbol
  has no zero at the grid frequencies.
* `TauCeti.isUnit_stencilMatrix_of_forall_ne_zero`: if the symbol has no zero at all, the stencil
  matrix is invertible on every periodic grid.
* `TauCeti.norm_toEuclideanCLM_inv_stencilMatrix_mul_stencilMatrix_pow`: the `ℓ²` operator norm
  of `(B⁻¹ A) ^ n` on `ZMod N` is the `n`-th power of the largest modulus of `ρ_a(θₖ) / ρ_b(θₖ)`.
* `TauCeti.norm_toEuclideanCLM_stencilMatrix_pow`: the same for an explicit scheme, `B = 1`.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996, Theorems 3.3 and 3.4, pp. 138 and 141, and §4.4.
-/

public section

open Matrix Real

namespace TauCeti

/-! ### The symbol of a stencil -/

/-- The symbol of the stencil `a`: the trigonometric polynomial `θ ↦ ∑ₘ aₘ e^(imθ)`. -/
noncomputable def stencilSymbol (a : ℤ →₀ ℂ) (θ : ℝ) : ℂ :=
  a.sum fun m c => c * Complex.exp (m * θ * Complex.I)

/-- The symbol at `θ` is the linear combination of the Fourier modes `e^(imθ)` with the
coefficients of the stencil. -/
theorem stencilSymbol_eq_linearCombination (a : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol a θ =
      Finsupp.linearCombination ℂ (fun m : ℤ => Complex.exp (m * θ * Complex.I)) a := by
  simp [stencilSymbol, Finsupp.linearCombination_apply]

@[simp]
theorem stencilSymbol_zero (θ : ℝ) : stencilSymbol 0 θ = 0 := by
  simp [stencilSymbol]

@[simp]
theorem stencilSymbol_single (m : ℤ) (c : ℂ) (θ : ℝ) :
    stencilSymbol (Finsupp.single m c) θ = c * Complex.exp (m * θ * Complex.I) := by
  simp [stencilSymbol]

@[simp]
theorem stencilSymbol_add (a b : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (a + b) θ = stencilSymbol a θ + stencilSymbol b θ := by
  simp only [stencilSymbol_eq_linearCombination, map_add]

@[simp]
theorem stencilSymbol_neg (a : ℤ →₀ ℂ) (θ : ℝ) : stencilSymbol (-a) θ = -stencilSymbol a θ := by
  simp only [stencilSymbol_eq_linearCombination, map_neg]

@[simp]
theorem stencilSymbol_sub (a b : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (a - b) θ = stencilSymbol a θ - stencilSymbol b θ := by
  simp only [stencilSymbol_eq_linearCombination, map_sub]

@[simp]
theorem stencilSymbol_smul (c : ℂ) (a : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (c • a) θ = c * stencilSymbol a θ := by
  simp only [stencilSymbol_eq_linearCombination, map_smul, smul_eq_mul]

/-- The symbol of a stencil is a trigonometric polynomial, hence continuous. -/
@[fun_prop]
theorem continuous_stencilSymbol (a : ℤ →₀ ℂ) : Continuous (stencilSymbol a) := by
  unfold stencilSymbol Finsupp.sum
  fun_prop

/-- The symbol of a stencil is a trigonometric polynomial, hence real analytic. -/
theorem analyticOnNhd_stencilSymbol (a : ℤ →₀ ℂ) : AnalyticOnNhd ℝ (stencilSymbol a) Set.univ := by
  intro θ _
  unfold stencilSymbol
  have h : AnalyticAt ℂ (fun z : ℂ => a.sum fun m c => c * Complex.exp (m * z * Complex.I)) θ := by
    unfold Finsupp.sum
    fun_prop
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt θ)

/-- The symbol of a stencil has period `2π`. -/
theorem stencilSymbol_periodic (a : ℤ →₀ ℂ) : Function.Periodic (stencilSymbol a) (2 * π) := by
  intro θ
  unfold stencilSymbol Finsupp.sum
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  have h : (m : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * Complex.I =
      m * θ * Complex.I + m * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### The matrix of a stencil on a periodic grid -/

/-- The matrix of the stencil `a` on the periodic grid `ZMod N`, which sends `u` to
`j ↦ ∑ₘ aₘ u (j + m)` (`TauCeti.stencilMatrix_mulVec_apply`): the circulant matrix whose first
column has entry `∑ {aₘ : -m ≡ r}` at `r`. -/
noncomputable def stencilMatrix (a : ℤ →₀ ℂ) (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  circulant ⇑(a.mapDomain fun m : ℤ => ((-m : ℤ) : ZMod N))

theorem stencilMatrix_eq_circulant (a : ℤ →₀ ℂ) (N : ℕ) :
    stencilMatrix a N = circulant ⇑(a.mapDomain fun m : ℤ => ((-m : ℤ) : ZMod N)) := by
  rw [stencilMatrix]

variable {N : ℕ}

@[simp]
theorem stencilMatrix_zero : stencilMatrix 0 N = 0 := by
  simp [stencilMatrix_eq_circulant, circulant_zero]

theorem stencilMatrix_single (m : ℤ) (c : ℂ) :
    stencilMatrix (Finsupp.single m c) N = circulant (Pi.single ((-m : ℤ) : ZMod N) c) := by
  classical
  rw [stencilMatrix_eq_circulant, Finsupp.mapDomain_single, Finsupp.coe_single]

/-- The stencil `δ₀` acts as the identity. -/
@[simp]
theorem stencilMatrix_single_zero_one : stencilMatrix (Finsupp.single 0 1) N = 1 := by
  classical
  rw [stencilMatrix_single, neg_zero, Int.cast_zero, circulant_single_one]

@[simp]
theorem stencilMatrix_add (a b : ℤ →₀ ℂ) :
    stencilMatrix (a + b) N = stencilMatrix a N + stencilMatrix b N := by
  simp only [stencilMatrix_eq_circulant, Finsupp.mapDomain_add, FunLike.coe_add, circulant_add]

@[simp]
theorem stencilMatrix_sub (a b : ℤ →₀ ℂ) :
    stencilMatrix (a - b) N = stencilMatrix a N - stencilMatrix b N := by
  simp only [stencilMatrix_eq_circulant, Finsupp.mapDomain_sub, FunLike.coe_sub, circulant_sub]

@[simp]
theorem stencilMatrix_neg (a : ℤ →₀ ℂ) : stencilMatrix (-a) N = -stencilMatrix a N := by
  rw [← zero_sub, stencilMatrix_sub, stencilMatrix_zero, zero_sub]

@[simp]
theorem stencilMatrix_smul (c : ℂ) (a : ℤ →₀ ℂ) :
    stencilMatrix (c • a) N = c • stencilMatrix a N := by
  simp only [stencilMatrix_eq_circulant, Finsupp.mapDomain_smul, FunLike.coe_smul, circulant_smul]

variable [NeZero N]

/-- The stencil matrix of `a` sends a grid function `u` on `ZMod N` to `j ↦ ∑ₘ aₘ u (j + m)`. -/
theorem stencilMatrix_mulVec_apply (a : ℤ →₀ ℂ) (u : ZMod N → ℂ) (j : ZMod N) :
    (stencilMatrix a N *ᵥ u) j = a.sum fun m c => c * u (j + m) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [stencilMatrix_add, add_mulVec, Pi.add_apply, ha, hb,
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | single m c =>
    have h (x : ZMod N) : j - x = ((-m : ℤ) : ZMod N) ↔ j + m = x := by
      push_cast
      constructor <;> intro h <;> linear_combination h
    rw [stencilMatrix_single, Finsupp.sum_single_index (zero_mul _)]
    simp only [mulVec, dotProduct, circulant_apply, Pi.single_apply, h, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The discrete Fourier transform of the first column of the stencil matrix of `a` is the symbol
of `a` at the grid frequencies: its value at `k : ZMod N` is `ρ_a(2π k.val / N)`. -/
theorem dft_mapDomain_neg_intCast (a : ℤ →₀ ℂ) (k : ZMod N) :
    ZMod.dft ⇑(a.mapDomain fun m : ℤ => ((-m : ℤ) : ZMod N)) k =
      stencilSymbol a (2 * π * k.val / N) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, FunLike.coe_add, map_add, Pi.add_apply, ha, hb, stencilSymbol_add]
  | single m c =>
    have hmk : -(((-m : ℤ) : ZMod N) * k) = ((m * k.val : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    simp only [Finsupp.mapDomain_single, Finsupp.coe_single, dft_single, hmk,
      ZMod.stdAddChar_coe, stencilSymbol_single, smul_eq_mul, mul_comm c]
    congr 1
    push_cast
    field_simp

/-- The character `j ↦ e^(2πijk/N)` on `ZMod N` is an eigenvector of the stencil matrix of `a`,
with eigenvalue the symbol of `a` at the grid frequency `2π k.val / N`. -/
theorem stencilMatrix_mulVec_stdAddChar_mul (a : ℤ →₀ ℂ) (k : ZMod N) :
    stencilMatrix a N *ᵥ (fun j => (ZMod.stdAddChar (j * k) : ℂ)) =
      stencilSymbol a (2 * π * k.val / N) • fun j => (ZMod.stdAddChar (j * k) : ℂ) := by
  rw [stencilMatrix_eq_circulant, circulant_mulVec_stdAddChar_mul, dft_mapDomain_neg_intCast]

/-- The stencil matrix of `b` on `ZMod N` is invertible exactly when the symbol of `b` does not
vanish at the grid frequencies `2π k.val / N`. -/
theorem isUnit_stencilMatrix_iff (b : ℤ →₀ ℂ) :
    IsUnit (stencilMatrix b N) ↔ ∀ k : ZMod N, stencilSymbol b (2 * π * k.val / N) ≠ 0 := by
  simp_rw [stencilMatrix_eq_circulant, isUnit_circulant_iff, dft_mapDomain_neg_intCast]

/-- If the symbol of `b` has no zero, the stencil matrix of `b` is invertible on every periodic
grid, so that `B uⁿ⁺¹ = A uⁿ` determines `uⁿ⁺¹` from `uⁿ` there. -/
theorem isUnit_stencilMatrix_of_forall_ne_zero {b : ℤ →₀ ℂ} (hb : ∀ θ, stencilSymbol b θ ≠ 0) :
    IsUnit (stencilMatrix b N) :=
  (isUnit_stencilMatrix_iff b).2 fun _ => hb _

/-- **The `ℓ²` norm of the powers of a two-level scheme on a periodic grid.** If the symbol of
`b` does not vanish at the grid frequencies `θₖ = 2π k.val / N`, the `ℓ²` operator norm of the
`n`-th power of the step matrix `B⁻¹ A` of the scheme `B uⁿ⁺¹ = A uⁿ` on `ZMod N` is the `n`-th
power of the largest modulus of the amplification factor `ρ_a(θₖ) / ρ_b(θₖ)`. -/
theorem norm_toEuclideanCLM_inv_stencilMatrix_mul_stencilMatrix_pow (a b : ℤ →₀ ℂ)
    (hb : ∀ k : ZMod N, stencilSymbol b (2 * π * k.val / N) ≠ 0) (n : ℕ) :
    ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (((stencilMatrix b N)⁻¹ * stencilMatrix a N) ^ n)‖ =
      ‖fun k : ZMod N =>
        stencilSymbol a (2 * π * k.val / N) / stencilSymbol b (2 * π * k.val / N)‖ ^ n := by
  simp_rw [stencilMatrix_eq_circulant, ← dft_mapDomain_neg_intCast] at hb ⊢
  exact norm_toEuclideanCLM_inv_circulant_mul_circulant_pow _ _ hb n

/-- The `ℓ²` operator norm of the `n`-th power of the stencil matrix of `a` on `ZMod N` is the
`n`-th power of the largest modulus of the symbol of `a` at the grid frequencies
`2π k.val / N`. -/
theorem norm_toEuclideanCLM_stencilMatrix_pow (a : ℤ →₀ ℂ) (n : ℕ) :
    ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix a N ^ n)‖ =
      ‖fun k : ZMod N => stencilSymbol a (2 * π * k.val / N)‖ ^ n := by
  simp_rw [stencilMatrix_eq_circulant, ← dft_mapDomain_neg_intCast]
  exact norm_toEuclideanCLM_circulant_pow _ n

end TauCeti
