/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Matrices of period-lattice multipliers

Multiplication by a nonzero multiplier of the period lattice of `τ` gives an integral matrix
fixing `τ`. Its determinant is the squared norm of the multiplier, and its Möbius denominator
at `τ` is the multiplier itself.

This matrix construction gives the lattice step in Cox, _Primes of the Form x² + ny²_,
proof of Theorem 11.1(ii), pp. 237–238. It adapts the cyclic-sublattice argument in
[`Cox.prime_norm_diagonal_root` from SmwYin/XYin](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L44-L77)
to integral matrices of fixed determinant.
-/

public section

open Matrix FixedDetMatrices
open scoped MatrixGroups

namespace UpperHalfPlane

/-- A multiplier of nonzero norm `n` gives a determinant-`n` matrix fixing `τ`, with the
multiplier itself as the Möbius denominator at `τ`. -/
theorem exists_smul_eq_and_denom_eq_of_mem_leftOrder {τ : ℍ} {α : ℂ} {n : ℕ}
    (hn : n ≠ 0) (hα : α ∈ τ.periodPair.lattice.leftOrder) (hN : Complex.normSq α = n) :
    ∃ A : FixedDetMatrix (Fin 2) ℤ n, let g := toGLReal (Int.natCast_ne_zero.mpr hn) A
      g • τ = τ ∧ denom g τ = α := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp
    (Submodule.mem_leftOrder_iff.mp hα _ τ.periodPair.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp
    (Submodule.mem_leftOrder_iff.mp hα _ τ.periodPair.ω₂_mem_lattice)
  have hdet := (PeriodPair.intCast_mul_sub_mul_eq_normSq hab hcd).trans hN
  let A : FixedDetMatrix (Fin 2) ℤ n :=
    ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact_mod_cast hdet⟩
  let g := toGLReal (Int.natCast_ne_zero.mpr hn) A
  have hpos : 0 < g.det.val := by
    simp only [g, det_toGLReal]
    exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hab hcd
  have hden : denom g τ = α := by
    simp only [g, denom, toGLReal_apply, Complex.ofReal_intCast]
    exact hcd
  have hnum : num g τ = α * τ := by
    simp only [g, num, toGLReal_apply, Complex.ofReal_intCast]
    exact hab
  refine ⟨A, UpperHalfPlane.ext ?_, hden⟩
  rw [coe_smul_of_det_pos hpos, hnum, hden, mul_div_cancel_left₀]
  exact hden ▸ denom_ne_zero g τ

end UpperHalfPlane
