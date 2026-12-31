/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.Redei.ConicField.Basic
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol
import TauCeti.NumberTheory.Redei.ConicField.InfinitePlace

/-!
# The local comparison of Rédei values with Hilbert symbols at the real places

Let `(a, b, c)` be a Rédei admissible triple (`TauCeti.IsRedeiAdmissible`) and `L = ℚ(√a)`. Let `F`
and `F'` be conic fields of `(a, b)` and `(a, c)` at points `(x, y, z)` and `(x', y', z')`, and put
`β = x + y √a` and `γ = x' + y' √a`. The product of the Hilbert symbols `(β, γ)_w` over the real
places `w` of `L` compares the archimedean contributions to the two Rédei values
`TauCeti.redeiValue F c` and `TauCeti.redeiValue F' b`. No ramification condition on `F` and `F'` is
needed.

If `a < 0`, there are no real places, and `b, c > 0`. If `a > 0`, there are two real places, at
which `β` takes the values `x + y √a` and `x - y √a`; these have the same sign exactly when `b > 0`,
because their product is `b z²`.

## Main results

* `TauCeti.IsRedeiAdmissible.prod_hilbertSymbol_unitAtRealPlace_eq_one_iff`: the product of the
  symbols `(β, γ)_w` over the real places is `1` exactly when
  `archDefect F c + archDefect F' b = 0`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 8.1;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti

namespace IsRedeiAdmissible

variable {a b c : ℤ} {L : Type*} [Field L] [NumberField L] {F F' : Type*} [Field F] [Algebra ℚ F]
  [Field F'] [Algebra ℚ F'] {x y z x' y' z' : ℚ} {α : L}

omit [Algebra ℚ F'] in
/-- The archimedean contributions for `b > 0 > c`: only that of `F` at `c` can be nonzero. The
numbers `x ± y s` have the same sign and the numbers `x' ± y' s` have opposite signs, so the
condition on the two real places says that `x + y s` is positive, that is, that `F` is totally
real. -/
private theorem or_iff_or_iff_archDefect_add_eq_zero (hF : IsConicFieldOf (a : ℚ) b x y z F)
    (hb : 0 < b) (hc : c < 0) {s : ℝ} (hs : s ^ 2 = (a : ℚ)) (hz : z ≠ 0) (hz' : z' ≠ 0)
    (hpt' : (x' : ℝ) ^ 2 - (a : ℚ) * y' ^ 2 - c * z' ^ 2 = 0) :
    ((0 < (x : ℝ) + y * s ∨ 0 < (x' : ℝ) + y' * s) ↔
      (0 < (x : ℝ) - y * s ∨ 0 < (x' : ℝ) - y' * s)) ↔
      archDefect F c + archDefect F' b = 0 := by
  have hpt : (x : ℝ) ^ 2 - (a : ℚ) * y ^ 2 - b * z ^ 2 = 0 := by
    exact_mod_cast (isConicFieldOf_iff.mp hF).2.1
  have hβ := add_mul_pos_iff_sub_mul_pos hs (Int.cast_pos.mpr hb) (Rat.cast_ne_zero.mpr hz) hpt
  have hγ := add_mul_pos_iff_not_sub_mul_pos hs (Int.cast_lt_zero.mpr hc)
    (Rat.cast_ne_zero.mpr hz') hpt'
  have hdefect : archDefect F c + archDefect F' b = 0 ↔ 0 < (x : ℝ) + y * s := by
    simp only [archDefect_of_nonneg hb.le, add_zero, archDefect_eq_zero_iff, hc.not_ge, false_or,
      hF.isTotallyReal_iff hz (Int.cast_pos.mpr hb) hs]
  rw [hdefect]
  tauto

open Classical in
/-- **The local comparison at the real places.** Let `(a, b, c)` be an admissible triple,
`L = ℚ(√a)`, and let `F` and `F'` be conic fields of `(a, b)` and `(a, c)` at `(x, y, z)` and
`(x', y', z')`. Put `β = x + y √a` and `γ = x' + y' √a`. Then the product of the Hilbert symbols
`(β, γ)_w` over the real places `w` of `L` is `1` exactly when the archimedean contribution to the
Rédei value of `F` at `c` equals that to the Rédei value of `F'` at `b`. -/
theorem prod_hilbertSymbol_unitAtRealPlace_eq_one_iff (h : IsRedeiAdmissible a b c)
    (hL : Module.finrank ℚ L = 2) (hα : α ^ 2 = a) {β γ : Lˣ} (hβ : (β : L) = x + y * α)
    (hγ : (γ : L) = x' + y' * α) (hF : IsConicFieldOf (a : ℚ) b x y z F)
    (hF' : IsConicFieldOf (a : ℚ) c x' y' z' F') :
    (∏ w : {w : InfinitePlace L // w.IsReal},
      hilbertSymbol (unitAtRealPlace w β) (unitAtRealPlace w γ)) = 1 ↔
      archDefect F c + archDefect F' b = 0 := by
  have ha := h.not_isSquare_left
  have hb0 := h.squarefree₂.ne_zero
  have hc0 := h.squarefree₃.ne_zero
  rcases h.squarefree₁.ne_zero.lt_or_gt with ha0 | ha0
  · -- There are no real places, and `b` and `c` are positive.
    have : IsTotallyComplex L := NumberField.isTotallyComplex_of_sq_ratCast_of_neg (x := α)
      (r := a) (by simpa using hα) (by exact_mod_cast ha0)
    have : IsEmpty {w : InfinitePlace L // w.IsReal} :=
      Fintype.card_eq_zero_iff.mp (IsTotallyComplex.nrRealPlaces_eq_zero L)
    obtain ⟨hb, hc⟩ := h.swap_left.swap_right.pos_of_neg ha0
    simp [archDefect_of_nonneg, hb.le, hc.le]
  have hs : Real.sqrt a ^ 2 = ((a : ℚ) : ℝ) := by
    rw [Real.sq_sqrt (by exact_mod_cast ha0.le), Rat.cast_intCast]
  obtain ⟨w, w', hne, hw, hw'⟩ :=
    NumberField.exists_realPlaces_of_sq_eq hL (α := α) (by simpa using hα) ha hs
  set s := Real.sqrt a
  -- The values of `β` and `γ` at the two real places, which are related by the norm equations.
  have hβw : embedding_of_isReal w.property (β : L) = x + y * s := by simp [hβ, hw]
  have hβw' : embedding_of_isReal w'.property (β : L) = x - y * s := by
    simp [hβ, hw', sub_eq_add_neg]
  have hγw : embedding_of_isReal w.property (γ : L) = x' + y' * s := by simp [hγ, hw]
  have hγw' : embedding_of_isReal w'.property (γ : L) = x' - y' * s := by
    simp [hγ, hw', sub_eq_add_neg]
  have hz : (z : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (hF.z_ne_zero ha)
  have hz' : (z' : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (hF'.z_ne_zero ha)
  have hpt : (x : ℝ) ^ 2 - (a : ℚ) * y ^ 2 - b * z ^ 2 = 0 := by
    exact_mod_cast (isConicFieldOf_iff.mp hF).2.1
  have hpt' : (x' : ℝ) ^ 2 - (a : ℚ) * y' ^ 2 - c * z' ^ 2 = 0 := by
    exact_mod_cast (isConicFieldOf_iff.mp hF').2.1
  rw [NumberField.prod_realPlace_eq_mul_of_finrank_eq_two hL hne, ← Int.units_eq_iff_mul_eq_one,
    ← Int.units_eq_one_iff_eq_one_iff_eq]
  simp only [hilbertSymbol_unitAtRealPlace_eq_one_iff, hβw, hβw', hγw, hγw']
  rcases hc0.lt_or_gt with hc | hc
  · exact or_iff_or_iff_archDefect_add_eq_zero (F' := F') hF (h.pos_of_neg hc).2 hc hs
      (hF.z_ne_zero ha) (hF'.z_ne_zero ha) hpt'
  rcases hb0.lt_or_gt with hb | hb
  · rw [add_comm (archDefect F c), or_comm, or_comm (a := 0 < (x : ℝ) - y * s)]
    exact or_iff_or_iff_archDefect_add_eq_zero (F' := F) hF' hc hb hs (hF'.z_ne_zero ha)
      (hF.z_ne_zero ha) hpt
  · simp only [archDefect_of_nonneg, hb.le, hc.le, add_zero, iff_true]
    rw [add_mul_pos_iff_sub_mul_pos hs (by exact_mod_cast hb) hz hpt,
      add_mul_pos_iff_sub_mul_pos hs (by exact_mod_cast hc) hz' hpt']

end IsRedeiAdmissible

end TauCeti
