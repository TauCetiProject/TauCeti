/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Homothety
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Matrices of period-lattice multipliers and inclusions

Multiplication by a nonzero multiplier of the period lattice of `τ` gives an integral matrix
fixing `τ`. Its determinant is the squared norm of the multiplier, and its Möbius denominator
at `τ` is the multiplier itself. A normalized sublattice of positive index `n` gives a matrix
of determinant `n` carrying the ambient period to the sublattice period.

## Provenance

The multiplier matrix is the lattice construction in Xiangmiao Yin’s
[prime-norm argument](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L44-L77).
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

/-- A normalized sublattice of positive relative index gives an integral matrix of
that determinant carrying the ambient period to the sublattice period. -/
theorem exists_smul_eq_of_relIndex {τ z : ℍ} {u : ℂˣ} {n : ℕ}
    (hn : n ≠ 0) (hle : (u • z.periodPair).lattice ≤ τ.periodPair.lattice)
    (hidx : (u • z.periodPair).lattice.toAddSubgroup.relIndex
      τ.periodPair.lattice.toAddSubgroup = n) :
    ∃ A : FixedDetMatrix (Fin 2) ℤ n, toGLReal (Int.natCast_ne_zero.mpr hn) A • τ = z := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle (u • z.periodPair).ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hle (u • z.periodPair).ω₂_mem_lattice)
  have hdet := (PeriodPair.relIndex_lattice_smul_eq_natAbs u (L := z.periodPair)
    (L' := τ.periodPair) hab hcd).symm.trans hidx
  simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, periodPair_ω₁, periodPair_ω₂, mul_one]
    at hab hcd
  let δ := a * d - b * c
  have hδ : δ ≠ 0 := Int.natAbs_ne_zero.mp (hdet.trans_ne hn)
  let B : FixedDetMatrix (Fin 2) ℤ δ := ⟨!![a, b; c, d], det_fin_two_of ..⟩
  let g := toGLReal hδ B
  have hnum : num g τ = u * (z : ℂ) := by
    simpa only [g, num, toGLReal_apply, Complex.ofReal_intCast] using! hab
  have hden : denom g τ = u := by
    simpa only [g, denom, toGLReal_apply, Complex.ofReal_intCast] using! hcd
  have hratio : num g τ / denom g τ = z := by rw [hnum, hden, mul_div_cancel_left₀ _ u.ne_zero]
  have hpos : 0 < (g.det : ℝ) := by
    have him := moebius_im g τ
    rw [hratio] at him
    exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right (normSq_denom_pos g τ.im_ne_zero)).mp
      (him ▸ z.im_pos)) τ.im_pos.le
  have hδpos : 0 < δ := by
    simpa only [g, det_toGLReal, Int.cast_pos] using hpos
  have heq : δ = (n : ℤ) := by rw [← hdet, Int.natCast_natAbs, abs_of_pos hδpos]
  refine ⟨⟨B.val, B.property.trans heq⟩, UpperHalfPlane.ext ?_⟩
  have hg : toGLReal (Int.natCast_ne_zero.mpr hn) ⟨B.val, B.property.trans heq⟩ = g := by
    ext i j
    exact (toGLReal_apply (Int.natCast_ne_zero.mpr hn) ⟨B.val, B.property.trans heq⟩ i j).trans
      (toGLReal_apply hδ B i j).symm
  rw [hg, coe_smul_of_det_pos hpos, hratio]

end UpperHalfPlane
