/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.Redei.ConicField.Basic
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.Algebra.Field.Basic
import TauCeti.Data.Int.Units
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol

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

* `TauCeti.IsConicFieldOf.isTotallyReal_iff`: for `a, b > 0`, a conic field of `(a, b)` at
  `(x, y, z)` is totally real exactly when `x + y √a > 0`.
* `TauCeti.IsRedeiAdmissible.prod_hilbertSymbol_unitAtRealPlace_eq_one_iff`: the product of the
  symbols `(β, γ)_w` over the real places is `1` exactly when
  `archDefect F c + archDefect F' b = 0`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 8.1;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField NumberField NumberField.InfinitePlace

namespace TauCeti

/-- At a point of `x² - a y² - b z² = 0` with `b > 0` and `z ≠ 0`, the numbers `x + y s` and
`x - y s`, for `s² = a`, have the same sign. -/
private theorem pos_iff_pos {a b x y z s : ℝ} (hs : s ^ 2 = a) (hb : 0 < b) (hz : z ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) : 0 < x + y * s ↔ 0 < x - y * s := by
  have h : 0 < (x + y * s) * (x - y * s) := by
    rw [show (x + y * s) * (x - y * s) = b * z ^ 2 by linear_combination hpt - y ^ 2 * hs]
    positivity
  exact pos_iff_pos_of_mul_pos h

/-- At a point of `x² - a y² - b z² = 0` with `b < 0` and `z ≠ 0`, the numbers `x + y s` and
`x - y s`, for `s² = a`, have opposite signs. -/
private theorem pos_iff_not_pos {a b x y z s : ℝ} (hs : s ^ 2 = a) (hb : b < 0) (hz : z ≠ 0)
    (hpt : x ^ 2 - a * y ^ 2 - b * z ^ 2 = 0) : 0 < x + y * s ↔ ¬0 < x - y * s := by
  have h : (x + y * s) * (x - y * s) < 0 := by
    rw [show (x + y * s) * (x - y * s) = b * z ^ 2 by linear_combination hpt - y ^ 2 * hs]
    exact mul_neg_of_neg_of_pos hb (by positivity)
  rcases mul_neg_iff.mp h with h | h
  · exact iff_of_true h.1 h.2.not_gt
  · exact iff_of_false h.1.not_gt (not_not.mpr h.2)

/-- **Total reality of a conic field.** Let `a > 0` and `b > 0` be rational numbers with `a` not a
square, and `s` a real square root of `a`. A conic field of `(a, b)` at `(x, y, z)` is totally real
exactly when the real number `x + y s` is positive. -/
theorem IsConicFieldOf.isTotallyReal_iff {F : Type*} [Field F] [NumberField F] {a b x y z : ℚ}
    (h : IsConicFieldOf a b x y z F) (ha : ¬IsSquare a) (hb : 0 < b) {s : ℝ} (hs : s ^ 2 = a) :
    IsTotallyReal F ↔ 0 < (x : ℝ) + y * s := by
  have hz : (z : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (h.z_ne_zero ha)
  obtain ⟨-, hpt, sa, sb, r, hsa, hsb, hr, htop⟩ := isConicFieldOf_iff.mp h
  have hsign := pos_iff_pos (x := x) (y := y) hs (Rat.cast_pos.mpr hb) hz (by exact_mod_cast hpt)
  refine ⟨fun _ ↦ ?_, fun hpos ↦ ?_⟩
  · -- A real embedding `ψ` sends `r` to a real square root of `x + y s` or `x - y s`.
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    let ψ := embedding_of_isReal (IsTotallyReal.isReal w)
    have hψa : ψ sa ^ 2 = s ^ 2 := by rw [← map_pow, hsa, hs]; simp
    have hψr : ψ r ^ 2 = x + y * ψ sa := by rw [← map_pow, hr]; simp
    have hprod : ((x : ℝ) + y * s) * (x - y * s) ≠ 0 := by
      rw [show ((x : ℝ) + y * s) * (x - y * s) = b * z ^ 2 by
        have : (x : ℝ) ^ 2 - a * y ^ 2 - b * z ^ 2 = 0 := by exact_mod_cast hpt
        linear_combination this - (y : ℝ) ^ 2 * hs]
      have : (0 : ℝ) < b := Rat.cast_pos.mpr hb
      positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hψa with h1 | h1 <;> rw [h1] at hψr
    · exact lt_of_le_of_ne (hψr ▸ sq_nonneg _) (left_ne_zero_of_mul hprod).symm
    · refine hsign.mpr (lt_of_le_of_ne ?_ (right_ne_zero_of_mul hprod).symm)
      rw [sub_eq_add_neg, ← mul_neg, ← hψr]
      exact sq_nonneg _
  · refine isTotallyReal_of_adjoin_eq_top htop fun w hw φ ↦ Complex.sq_nonneg_iff.mp ?_
    have hφa : φ sa ^ 2 = (s : ℂ) ^ 2 := by
      rw [← map_pow, hsa, ← Complex.ofReal_pow, hs]; simp
    rw [← map_pow]
    rcases hw with rfl | rfl | rfl
    · rw [map_pow, hφa]
      exact_mod_cast sq_nonneg s
    · rw [hsb, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.zero_le_real]
      exact_mod_cast hb.le
    · rw [hr]
      simp only [map_add, map_mul, eq_ratCast, map_ratCast]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hφa with h1 | h1 <;> rw [h1]
      · exact_mod_cast hpos.le
      · have := (hsign.mp hpos).le
        rw [sub_eq_add_neg, ← mul_neg] at this
        exact_mod_cast this

open Classical in
/-- In a quadratic field generated by a square root `α` of `a`, a product over the real places is
the product of the values at two of them, at which `α` is `s` and `-s`, for any real square root
`s` of `a`. -/
private theorem exists_prod_realPlace_eq {L : Type*} [Field L] [NumberField L]
    (hL : Module.finrank ℚ L = 2) {a : ℚ} {α : L} (hα : α ^ 2 = algebraMap ℚ L a)
    (ha : ¬IsSquare a) {s : ℝ} (hs : s ^ 2 = a) :
    ∃ w w' : {w : InfinitePlace L // w.IsReal}, embedding_of_isReal w.property α = s ∧
      embedding_of_isReal w'.property α = -s ∧
        ∀ f : {w : InfinitePlace L // w.IsReal} → ℤˣ, ∏ v, f v = f w * f w' := by
  have htop : adjoin ℚ {α} = ⊤ := TauCeti.IntermediateField.adjoin_simple_eq_top_of_finrank_prime
    (hL ▸ Nat.prime_two) (mem_bot.not.mpr (notMem_range_algebraMap_of_sq_eq_of_not_isSquare ha hα))
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by simpa using hs.symm⟩
  -- Real embeddings are determined by their value at `α`, which is `s` or `-s`.
  have hext {φ ψ : L →+* ℝ} (h : φ α = ψ α) : φ = ψ :=
    TauCeti.IntermediateField.ringHom_ext_of_adjoin_eq_top htop (Subsingleton.elim _ _)
      (by simpa using h)
  have hval (φ : L →+* ℝ) : φ α = s ∨ φ α = -s :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hα, hs]; simp)
  have hplace {w w' : {w : InfinitePlace L // w.IsReal}}
      (h : embedding_of_isReal w.property α = embedding_of_isReal w'.property α) : w = w' :=
    Subtype.ext <| InfinitePlace.ext _ _ fun k ↦ by
      rw [← norm_embedding_of_isReal w.property, ← norm_embedding_of_isReal w'.property, hext h]
  have hexists : ∃ φ φ' : L →+* ℝ, φ α = s ∧ φ' α = -s := by
    have : IsTotallyReal L := isTotallyReal_of_adjoin_eq_top htop fun _ hx φ ↦ by
      rw [hx, ← Complex.sq_nonneg_iff, ← map_pow, hα, eq_ratCast, map_ratCast,
        ← Complex.ofReal_ratCast, Complex.zero_le_real, ← hs]
      exact sq_nonneg s
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
    let φ := embedding_of_isReal (IsTotallyReal.isReal w)
    obtain ⟨τ, hτ⟩ := exists_algEquiv_apply_eq_neg_of_sq_eq hL htop hα
    have hφτ : (φ.comp (τ : L →+* L)) α = -φ α := by simp [hτ]
    rcases hval φ with h | h
    · exact ⟨φ, _, h, by rw [hφτ, h]⟩
    · exact ⟨_, φ, by rw [hφτ, h, neg_neg], h⟩
  obtain ⟨φ, φ', hφ, hφ'⟩ := hexists
  obtain ⟨w, hw, rfl⟩ := exists_embedding_of_isReal_eq φ
  obtain ⟨w', hw', rfl⟩ := exists_embedding_of_isReal_eq φ'
  refine ⟨⟨w, hw⟩, ⟨w', hw'⟩, hφ, hφ', fun f ↦ Fintype.prod_eq_mul _ _ (fun h ↦ ?_) fun v hv ↦ ?_⟩
  · cases h
    exact hs0 (self_eq_neg.mp (hφ.symm.trans hφ'))
  · rcases hval (embedding_of_isReal v.property) with h | h
    · exact absurd (hplace (h.trans hφ.symm)) hv.1
    · exact absurd (hplace (h.trans hφ'.symm)) hv.2

namespace IsRedeiAdmissible

variable {a b c : ℤ} {L : Type*} [Field L] [NumberField L] {F F' : Type*} [Field F] [NumberField F]
  [Field F'] [NumberField F'] {x y z x' y' z' : ℚ} {α : L}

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
  have ha := h.squarefree₁.isSquare_intCast_rat_iff_eq_one.not.mpr h.ne_one₁
  have hb0 := h.squarefree₂.ne_zero
  have hc0 := h.squarefree₃.ne_zero
  rcases h.squarefree₁.ne_zero.lt_or_gt with ha0 | ha0
  · -- There are no real places, and `b` and `c` are positive.
    have hempty : IsEmpty {w : InfinitePlace L // w.IsReal} := ⟨fun w ↦ by
      have h1 := congrArg (embedding_of_isReal w.property) hα
      rw [map_pow, map_intCast] at h1
      have h2 : (a : ℝ) < 0 := by exact_mod_cast ha0
      nlinarith [sq_nonneg (embedding_of_isReal w.property α)]⟩
    obtain ⟨hb, hc⟩ := h.swap_left.swap_right.pos_of_neg ha0
    simp [archDefect_of_nonneg, hb.le, hc.le]
  have hs : Real.sqrt a ^ 2 = ((a : ℚ) : ℝ) := by
    rw [Real.sq_sqrt (by exact_mod_cast ha0.le), Rat.cast_intCast]
  obtain ⟨w, w', hw, hw', hprod⟩ := exists_prod_realPlace_eq hL (α := α) (by simpa using hα) ha hs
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
  rw [hprod, Int.units_mul_eq_one_iff,
    hilbertSymbol_unitAtRealPlace_eq_one_iff, hilbertSymbol_unitAtRealPlace_eq_one_iff,
    hβw, hβw', hγw, hγw']
  rcases hc0.lt_or_gt with hc | hc
  · have hb := (h.pos_of_neg hc).2
    rw [archDefect_of_nonneg hb.le, add_zero, archDefect_eq_zero_iff, or_iff_right hc.not_ge,
      hF.isTotallyReal_iff ha (by exact_mod_cast hb) hs,
      ← pos_iff_pos hs (by exact_mod_cast hb) hz hpt,
      pos_iff_not_pos hs (by exact_mod_cast hc) hz' hpt']
    tauto
  · rcases hb0.lt_or_gt with hb | hb
    · rw [archDefect_of_nonneg hc.le, zero_add, archDefect_eq_zero_iff, or_iff_right hb.not_ge,
        hF'.isTotallyReal_iff ha (by exact_mod_cast hc) hs,
        ← pos_iff_pos hs (by exact_mod_cast hc) hz' hpt',
        pos_iff_not_pos hs (by exact_mod_cast hb) hz hpt]
      tauto
    · simp only [archDefect_of_nonneg, hb.le, hc.le, add_zero, iff_true]
      rw [pos_iff_pos hs (by exact_mod_cast hb) hz hpt,
        pos_iff_pos hs (by exact_mod_cast hc) hz' hpt']

end IsRedeiAdmissible

end TauCeti
