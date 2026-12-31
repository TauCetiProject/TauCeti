/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal.Equivalence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Invariants of diagonal gauges

If the composite fusion spaces of a block `F^{abc}_d` have at most one basis vector for each
internal label, then a normalized gauge changes this block by diagonal matrices with invertible
entries. Hence the products `F[x, y] * F⁻¹[y, x]`, and more generally the products
`∏ k, F[xₖ, yₖ] * F⁻¹[yₖ, xₖ₊₁]` with `xₙ = x₀`, do not depend on the gauge. This holds in
particular for multiplicity-free fusion rules.

The products `F[x, y] * F⁻¹[y, x]` add up to `1` in every row and in every column
(`TauCeti.PreFSymbols.sum_F_mul_Finv_row` and `TauCeti.PreFSymbols.sum_F_mul_Finv_column`), and a
relabeling of the simple objects permutes the products along closed walks
(`TauCeti.FSymbols.prod_reindex_F_mul_reindex_Finv`).

The hypotheses concern one block: `N_{ab}^e * N_{ec}^d ≤ 1` for all `e`, and
`N_{bc}^f * N_{af}^d ≤ 1` for all `f`.

## Main results

* `TauCeti.FusionRules.gaugeGroup.exists_units_smul_F_eq`: such a block changes by invertible
  diagonal matrices.
* `TauCeti.FusionRules.gaugeGroup.prod_smul_F_mul_smul_Finv`: products along closed walks are gauge
  invariant.
* `TauCeti.FusionRules.gaugeGroup.smul_F_mul_smul_Finv`: the case of the products
  `F[x, y] * F⁻¹[y, x]`.
-/

public section

open Finset
open Matrix.GeneralLinearGroup (coe_diagonal_apply)

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R] {N : FusionRules ι}

/-- Two different indices of a composite fusion basis have different internal labels, if every
internal label has at most one basis vector. -/
private theorem fst_ne_of_ne {κ : Type*} {m n : κ → ℕ} (h : ∀ e, m e * n e ≤ 1)
    {x y : Σ e, Fin (m e) × Fin (n e)} (hxy : x ≠ y) : x.1 ≠ y.1 := by
  obtain ⟨e, p⟩ := x
  obtain ⟨e', q⟩ := y
  rintro rfl
  have : Subsingleton (Fin (m e) × Fin (n e)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa using h e)
  exact hxy (by rw [Subsingleton.elim p q])

namespace FusionRules.gaugeGroup

variable (g : N.gaugeGroup R) (P : PreFSymbols R N) {a b c d : ι}

/-- **Diagonal gauges.** If every internal label has at most one basis vector in the two composite
fusion spaces of the block `F^{abc}_d`, then a normalized gauge multiplies the rows and the columns
of this block by units, and those of the inverse block by the inverse units. -/
theorem exists_units_smul_F_eq (hL : ∀ e, N.N a b e * N.N e c d ≤ 1)
    (hR : ∀ f, N.N b c f * N.N a f d ≤ 1) :
    ∃ (s : N.Left a b c d → Rˣ) (t : N.Right a b c d → Rˣ),
      (∀ x y, (g • P).F a b c d x y = s x * P.F a b c d x y * ↑(t y)⁻¹) ∧
        ∀ y x, (g • P).Finv a b c d y x = t y * P.Finv a b c d y x * ↑(s x)⁻¹ := by
  obtain ⟨s, hs⟩ := (mem_range_diagGL_iff (g := left g a b c d)).mpr fun x y h ↦ by
    rw [left_val]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (fst_ne_of_ne hL h)
  obtain ⟨t, ht⟩ := (mem_range_diagGL_iff (g := right g a b c d)).mpr fun x y h ↦ by
    rw [right_val]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (fst_ne_of_ne hR h)
  refine ⟨s, t, fun x y ↦ ?_, fun y x ↦ ?_⟩
  · rw [smul_preFSymbols_F, change_def, ← hs, ← ht, ← map_inv, coe_diagonal_apply,
      coe_diagonal_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply]
  · rw [smul_preFSymbols_Finv, ← hs, ← ht, ← map_inv, coe_diagonal_apply,
      coe_diagonal_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply]

/-- **Products along closed walks are gauge invariant.** If every internal label has at most one
basis vector in the two composite fusion spaces of the block `F^{abc}_d`, then the products
`∏ k, F[xₖ, yₖ] * F⁻¹[yₖ, xₖ₊₁]` with `xₙ = x₀` do not change under a normalized gauge. -/
theorem prod_smul_F_mul_smul_Finv (hL : ∀ e, N.N a b e * N.N e c d ≤ 1)
    (hR : ∀ f, N.N b c f * N.N a f d ≤ 1) {n : ℕ} {x : ℕ → N.Left a b c d} (hx : x n = x 0)
    (y : ℕ → N.Right a b c d) :
    ∏ k ∈ range n, (g • P).F a b c d (x k) (y k) * (g • P).Finv a b c d (y k) (x (k + 1)) =
      ∏ k ∈ range n, P.F a b c d (x k) (y k) * P.Finv a b c d (y k) (x (k + 1)) := by
  obtain ⟨s, t, hF, hFinv⟩ := exists_units_smul_F_eq g P hL hR
  exact Matrix.prod_range_mul_eq_of_forall_eq_units_mul s t hF hFinv hx y

/-- The products `F[x, y] * F⁻¹[y, x]` are gauge invariant, if every internal label has at most one
basis vector in the two composite fusion spaces of the block `F^{abc}_d`. -/
theorem smul_F_mul_smul_Finv (hL : ∀ e, N.N a b e * N.N e c d ≤ 1)
    (hR : ∀ f, N.N b c f * N.N a f d ≤ 1) (x : N.Left a b c d) (y : N.Right a b c d) :
    (g • P).F a b c d x y * (g • P).Finv a b c d y x =
      P.F a b c d x y * P.Finv a b c d y x := by
  simpa using prod_smul_F_mul_smul_Finv g P hL hR (n := 1) (x := fun _ ↦ x) rfl fun _ ↦ y

end FusionRules.gaugeGroup

end TauCeti
