/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial

/-!
# The modular equation at the norm of a lattice endomorphism

Let `α` preserve the lattice `ℤ τ + ℤ`. Its multiplication matrix gives a Möbius transformation
fixing `τ`, of determinant `|α|²` and denominator `α` at `τ`. At squarefree norm the matrix is
primitive, so the modular equation at that very level vanishes on the diagonal. For an
endomorphism of prime norm `p`, this gives the level required for subsequent reduction modulo `p`
in Cox, *Primes of the Form x² + ny²*, proof of Theorem 11.1(ii), p. 238.
-/

public section

open Matrix UpperHalfPlane FixedDetMatrices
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

namespace TauCeti.ModularForm

/-- At a squarefree norm of a lattice multiplier, `j(τ)` is a root of the cyclic-isogeny
polynomial of that level. In particular, a multiplier of norm `p` gives the diagonal equation
at the specified prime `p`. -/
theorem isRoot_cyclicIsogenyPolynomial_j_of_mem_leftOrder {τ : ℍ} {α : ℂ} {n : ℕ}
    (hn : Squarefree n) (hα : α ∈ τ.periodPair.lattice.leftOrder) (hN : Complex.normSq α = n) :
    have : NeZero n := ⟨hn.ne_zero⟩
    (cyclicIsogenyPolynomial n j τ).IsRoot (j τ) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨A, hfix, -⟩ :=
    UpperHalfPlane.exists_smul_eq_and_denom_eq_of_mem_leftOrder hn.ne_zero hα hN
  simpa only [hfix] using isRoot_cyclicIsogenyPolynomial j_smul_SL2Z
    (isPrimitive_of_squarefree (Int.squarefree_natCast.mpr hn) A) τ

end TauCeti.ModularForm
