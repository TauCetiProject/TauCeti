/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Basic.ENNReal.Action
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.Real.Pointwise

/-!
# `ENNReal.ofReal` of positive parts, differences, and suprema over classes of functions

Because `ENNReal.ofReal` vanishes on `(-∞, 0]`, it absorbs the positive part
(`ENNReal.ofReal_posPart`), and for `p > 1` it preserves the Hölder conjugate ratio `p / (p - 1)`
(`ENNReal.ofReal_div_sub_one`). For `0 ≤ q ≤ p`, `ENNReal.ofReal` splits `p` into `p - q` and `q`.
With `p = 1` and `q = θ`, this says that the interpolation weights `1 - θ` and `θ` sum to one in
`ℝ≥0∞`. In the other direction, `ENNReal.toReal` vanishes at `∞`, so an exponent `q` with
`0 < a * q.toReal` is finite, and `ENNReal.toReal` of `min 1 p` is positive for `p ≠ 0`; its
inverse minus one is the exponent `(1 / p - 1)₊`, written `(p⁻¹ - 1).toReal`. For finite `x` and
`y`, the sum `x - y + (y - x)` of the two truncated differences, one of which vanishes, is read in
`ℝ` as `|x.toReal - y.toReal|`. Apart from `∞` and `0`, every `y : ℝ≥0∞` is `ENNReal.ofReal b` for
some `b > 0`, which gives a case split for statements about `y` (`ENNReal.cases_top_zero_ofReal`).

For a class `P` of functions `α → ℝ`, the quantity
`⨆ (F : α → ℝ) (_ : P F), ENNReal.ofReal (⨆ x, F x)` in `ℝ≥0∞` is the supremum over the class of the
real suprema `⨆ x, F x`, with negative ones replaced by `0`. The real supremum `⨆ x, F x` is the
maximum of `F` when `F` attains one, and it is `0` by convention when `F` is unbounded above or `α`
is empty. Capacities in symplectic geometry, such as the Hofer–Zehnder capacity
and its variants, are defined this way, and their conformality and symplectic invariance reduce to
the two facts here: the supremum scales with a rescaling of the class, and it is unchanged by a
reparametrization of the class along surjections.

## Main results

* `ENNReal.ofReal_add_sub_add_ofReal_sub` relates the two positive parts of a shifted difference:
  the positive part of `b - a` plus `c + a - b` is `c` plus the positive part of `a - b`, when `c`
  and `c + a - b` are nonnegative.
* `ENNReal.smul_ofReal_add_smul_ofReal`: `ENNReal.ofReal` commutes with combinations of nonnegative
  reals with weights in `ℝ≥0`.
* `ENNReal.ofReal_posPart`: `ENNReal.ofReal (x⁺) = ENNReal.ofReal x`.
* `ENNReal.toNNReal_ofReal`: `(ENNReal.ofReal r).toNNReal = r.toNNReal`.
* `ENNReal.preimage_ofReal_Ioc`: for finite `a` and `b`, the preimage of `(a, b]` under
  `ENNReal.ofReal` is `(a.toReal, b.toReal]`.
* `ENNReal.ofReal_div_sub_one`:
  `ENNReal.ofReal (p / (p - 1)) = ENNReal.ofReal p / (ENNReal.ofReal p - 1)` for `1 < p`.
* `ENNReal.ne_top_of_pos_mul_toReal`: `q ≠ ∞` whenever `0 < a * q.toReal`.
* `ENNReal.toReal_min_one_pos`: `0 < (min 1 p).toReal` for `p ≠ 0`.
* `ENNReal.toReal_min_one_inv_sub_one`: `(min 1 p).toReal⁻¹ - 1 = (p⁻¹ - 1).toReal` for `p ≠ 0`.
* `ENNReal.toReal_sub_add_sub_eq_abs`: `(x - y + (y - x)).toReal = |x.toReal - y.toReal|` for
  finite `x` and `y`.
* `ENNReal.ofReal_iSup`: `ENNReal.ofReal (⨆ i, f i) = ⨆ i, ENNReal.ofReal (f i)` for a family `f`
  bounded above.
* `ENNReal.iSup_ofReal_min_natCast`:
  `⨆ n : ℕ, ENNReal.ofReal (min x n) = ENNReal.ofReal x`.
* `ENNReal.cases_top_zero_ofReal`: a statement about every `y : ℝ≥0∞` follows from the cases
  `y = ∞`, `y = 0` and `y = ENNReal.ofReal b` with `b > 0`.
* `TauCeti.ofReal_sub_add_ofReal`: `ENNReal.ofReal (p - q) + ENNReal.ofReal q = ENNReal.ofReal p`
  for `0 ≤ q ≤ p`.
* `TauCeti.le_ofReal_inv_add_mul_of_add_le`: if `a + b ≤ V` and `b ≥ ω V`, with `0 ≤ V` and `0 ≤ ω`,
  then `a ≤ (1 + ω)⁻¹ V`.
* `TauCeti.ofReal_mul_ofReal_add_ofReal_mul_ofReal`: `ENNReal.ofReal` folds
  `D * (s + r * F)` for `0 ≤ s, r, F`.
* `TauCeti.le_ofReal_mul_add_ofReal_mul_top`: `D * (s + r * ∞)` is `∞` for `D, r > 0`.
* `TauCeti.iSup₂_ofReal_iSup_eq_ofReal_mul`: if the class `Q` consists of the `c • F` with `F`
  in `P`, for `c > 0`, then the quantity above for `Q` is `c` times that for `P`.
* `TauCeti.iSup₂_ofReal_iSup_eq_of_comp`: the quantity above is the same for two classes related by
  composition with surjections in both directions.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- If both `c` and `c + a - b` are nonnegative, the latter plus the positive part of `b - a`
equals `c` plus the positive part of `a - b`. -/
theorem ofReal_add_sub_add_ofReal_sub {a b c : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ c + a - b) :
    ENNReal.ofReal (c + a - b) + ENNReal.ofReal (b - a) =
      ENNReal.ofReal c + ENNReal.ofReal (a - b) := by
  rcases le_total a b with h | h
  · rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr h),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero]
    rw [sub_add_sub_cancel, add_sub_cancel_right]
  · rw [← ENNReal.ofReal_add hc (sub_nonneg.mpr h),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero, add_sub_assoc]

/-- `ENNReal.ofReal` commutes with combinations of nonnegative reals with weights in `ℝ≥0`. -/
theorem smul_ofReal_add_smul_ofReal (a b : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a • ENNReal.ofReal x + b • ENNReal.ofReal y = ENNReal.ofReal (a * x + b * y) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul, NNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def,
    smul_eq_mul]

/-- The positive part of a real number, through `ℝ≥0∞`, is `Real.toNNReal`. -/
@[simp]
theorem toNNReal_ofReal (r : ℝ) : (ENNReal.ofReal r).toNNReal = r.toNNReal :=
  toNNReal_coe r.toNNReal

/-- The preimage under `ENNReal.ofReal` of an interval `(a, b]` with finite end points is the real
interval `(a.toReal, b.toReal]`. -/
theorem preimage_ofReal_Ioc {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal ⁻¹' Set.Ioc a b = Set.Ioc a.toReal b.toReal := by
  ext x
  simp [ENNReal.lt_ofReal_iff_toReal_lt ha, ENNReal.ofReal_le_iff_le_toReal hb]

/-- `ENNReal.ofReal` absorbs the positive part since it already vanishes on `(-∞, 0]`. -/
@[simp]
theorem ofReal_posPart (x : ℝ) : ENNReal.ofReal (x⁺) = ENNReal.ofReal x := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_eq_self.2 hx]
  · rw [posPart_eq_zero.2 hx, ofReal_zero, ofReal_eq_zero.2 hx]

/-- For `1 < p`, `ENNReal.ofReal` commutes with the Hölder conjugate ratio `p / (p - 1)`. -/
theorem ofReal_div_sub_one {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (p / (p - 1)) = ENNReal.ofReal p / (ENNReal.ofReal p - 1) := by
  rw [ofReal_div_of_pos (sub_pos.2 hp), ofReal_sub _ zero_le_one, ofReal_one]

/-- An extended nonnegative real `q` with `0 < a * q.toReal` is finite, since `∞.toReal = 0`. -/
theorem ne_top_of_pos_mul_toReal {a : ℝ} {q : ℝ≥0∞} (h : 0 < a * q.toReal) : q ≠ ∞ := by
  rintro rfl
  rw [toReal_top, mul_zero] at h
  exact h.false

/-- The exponent `min 1 p` of the `ρ`-triangle inequality for the `Lᵖ` seminorm is positive in `ℝ`
when `p ≠ 0`. -/
theorem toReal_min_one_pos {p : ℝ≥0∞} (hp : p ≠ 0) : 0 < (min 1 p).toReal :=
  toReal_pos (lt_min one_pos (pos_iff_ne_zero.2 hp)).ne'
    ((min_le_left 1 p).trans_lt one_lt_top).ne

/-- For `p ≠ 0` and `ρ = min 1 p`, the exponent `1 / ρ - 1` is `(1 / p - 1)₊`, written with the
truncated subtraction of `ℝ≥0∞`. It is `0` for `1 ≤ p`. -/
theorem toReal_min_one_inv_sub_one {p : ℝ≥0∞} (hp : p ≠ 0) :
    (min 1 p).toReal⁻¹ - 1 = (p⁻¹ - 1).toReal := by
  rcases le_or_gt 1 p with h1 | h1
  · rw [min_eq_left h1, tsub_eq_zero_of_le (ENNReal.inv_le_one.2 h1)]
    simp
  · rw [min_eq_right h1.le, toReal_sub_of_le (ENNReal.one_le_inv.2 h1.le) (inv_ne_top.2 hp),
      toReal_inv, toReal_one]

/-- For finite `x` and `y`, the sum of the two truncated differences `x - y` and `y - x` is
`|x.toReal - y.toReal|` in `ℝ`. -/
theorem toReal_sub_add_sub_eq_abs {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    (x - y + (y - x)).toReal = |x.toReal - y.toReal| := by
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, toReal_sub_of_le h hy, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (toReal_mono hy h))]
  · rw [tsub_eq_zero_of_le h, add_zero, toReal_sub_of_le h hx,
      abs_of_nonneg (sub_nonneg.2 (toReal_mono hx h))]

/-- `ENNReal.ofReal` commutes with the supremum of a family of real numbers bounded above. The index
type may be empty, both sides then being `0`. -/
theorem ofReal_iSup {ι : Sort*} {f : ι → ℝ} (hf : BddAbove (Set.range f)) :
    ENNReal.ofReal (⨆ i, f i) = ⨆ i, ENNReal.ofReal (f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ofReal_le_ofReal (le_ciSup hf i))
  rcases eq_or_ne (⨆ i, ENNReal.ofReal (f i)) ∞ with h | h
  · exact h ▸ le_top
  · exact (ofReal_le_iff_le_toReal h).2 (Real.iSup_le
      (fun i ↦ (ofReal_le_iff_le_toReal h).1 (le_iSup (fun i ↦ ENNReal.ofReal (f i)) i))
      toReal_nonneg)

/-- Truncating a real number `x` at `n : ℕ` and taking the supremum in `ℝ≥0∞` recovers
`ENNReal.ofReal x`. -/
theorem iSup_ofReal_min_natCast (x : ℝ) :
    (⨆ n : ℕ, ENNReal.ofReal (min x n)) = ENNReal.ofReal x := by
  refine le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact le_iSup_of_le n (by rw [min_eq_left hn])

/-- A statement about every `y ∈ [0, ∞]` follows from the cases `y = ∞`, `y = 0` and
`y = ENNReal.ofReal b` with `b > 0`. This is the case split of integrals in a real height
variable whose integrand changes form at `y`. -/
@[elab_as_elim]
theorem cases_top_zero_ofReal {P : ℝ≥0∞ → Prop} (top : P ∞) (zero : P 0)
    (ofReal : ∀ b : ℝ, 0 < b → P (ENNReal.ofReal b)) (y : ℝ≥0∞) : P y := by
  rcases eq_or_ne y ∞ with rfl | hy
  · exact top
  rw [← ofReal_toReal hy]
  rcases toReal_nonneg.eq_or_lt with h | h
  · rwa [← h, ofReal_zero]
  · exact ofReal _ h

/-- If the supremum of `ENNReal.ofReal (f a)` over `a ∈ C` is finite, then `f a` is at most the real
number that it represents, for every `a ∈ C`. -/
theorem le_toReal_iSup₂ {α : Type*} {C : Set α} {f : α → ℝ}
    (hS : (⨆ a ∈ C, ENNReal.ofReal (f a)) ≠ ∞) {a : α} (ha : a ∈ C) :
    f a ≤ (⨆ a ∈ C, ENNReal.ofReal (f a)).toReal :=
  (ofReal_le_iff_le_toReal hS).1 (le_iSup₂ (f := fun a _ ↦ ENNReal.ofReal (f a)) a ha)

/-- If a nonnegative real number is strictly below the real value of a supremum of
`ENNReal.ofReal (u i)`, then it is strictly below some `u i`. -/
theorem exists_lt_of_lt_toReal_iSup {ι : Sort*} {u : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : c < (⨆ i, ENNReal.ofReal (u i)).toReal) : ∃ i, c < u i := by
  have hpos : 0 < (⨆ i, ENNReal.ofReal (u i)).toReal := hc.trans_lt h
  have hfin : (⨆ i, ENNReal.ofReal (u i)) ≠ ∞ := by
    intro ht
    simp [ht] at hpos
  have hlt : ENNReal.ofReal c < ⨆ i, ENNReal.ofReal (u i) := by
    calc ENNReal.ofReal c < ENNReal.ofReal (⨆ i, ENNReal.ofReal (u i)).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hpos).2 h
      _ = _ := ENNReal.ofReal_toReal hfin
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup' hlt
  exact ⟨i, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).1 hi⟩

end ENNReal

namespace TauCeti

variable {α β : Type*}

/-- For `0 ≤ q ≤ p`, `ENNReal.ofReal` adds `p - q` and `q` back up to `p`. -/
@[simp]
theorem ofReal_sub_add_ofReal {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    ENNReal.ofReal (p - q) + ENNReal.ofReal q = ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_add (sub_nonneg.2 hqp) hq, sub_add_cancel]

/-- Let `V` and `ω` be nonnegative real numbers. If `a + b ≤ V` and `b ≥ ω V`, then
`a ≤ (1 + ω)⁻¹ V`: the complement of a set filling an `ω` fraction of a set of measure `V` fills at
most a `(1 + ω)⁻¹` fraction of it. -/
theorem le_ofReal_inv_add_mul_of_add_le {a b : ℝ≥0∞} {V ω : ℝ} (hV : 0 ≤ V) (hω : 0 ≤ ω)
    (hb : ENNReal.ofReal (ω * V) ≤ b) (hab : a + b ≤ ENNReal.ofReal V) :
    a ≤ ENNReal.ofReal (1 + ω)⁻¹ * ENNReal.ofReal V := by
  have hδV : V - ω * V ≤ (1 + ω)⁻¹ * V := by
    have h : (1 + ω)⁻¹ * V - (V - ω * V) = ω ^ 2 / (1 + ω) * V := by
      field_simp
      ring
    nlinarith [mul_nonneg (div_nonneg (sq_nonneg ω) (by positivity : (0 : ℝ) ≤ 1 + ω)) hV]
  calc a ≤ ENNReal.ofReal V - b :=
        ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (le_add_self.trans hab)) hab
    _ ≤ ENNReal.ofReal V - ENNReal.ofReal (ω * V) := tsub_le_tsub_left hb _
    _ = ENNReal.ofReal (V - ω * V) := (ENNReal.ofReal_sub _ (by positivity)).symm
    _ ≤ ENNReal.ofReal ((1 + ω)⁻¹ * V) := ENNReal.ofReal_le_ofReal hδV
    _ = ENNReal.ofReal (1 + ω)⁻¹ * ENNReal.ofReal V := ENNReal.ofReal_mul (by positivity)

/-- `ENNReal.ofReal` folds `D * (s + r * F)` for `0 ≤ s, r, F`; the outer factor `D` may have
either sign, since `ENNReal.ofReal` sends negative reals to `0`. -/
theorem ofReal_mul_ofReal_add_ofReal_mul_ofReal (D : ℝ) {s r F : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hF : 0 ≤ F) :
    ENNReal.ofReal D * (ENNReal.ofReal s + ENNReal.ofReal r * ENNReal.ofReal F) =
      ENNReal.ofReal (D * (s + r * F)) := by
  rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add hs (mul_nonneg hr hF),
    ← ENNReal.ofReal_mul' (add_nonneg hs (mul_nonneg hr hF))]

/-- If `D, r > 0`, then `ENNReal.ofReal D * (ENNReal.ofReal s + ENNReal.ofReal r * ∞)` is `∞`,
so it bounds everything. -/
theorem le_ofReal_mul_add_ofReal_mul_top {X : ℝ≥0∞} {D r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (s : ℝ) : X ≤ ENNReal.ofReal D * (ENNReal.ofReal s + ENNReal.ofReal r * ∞) := by
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne', add_top,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 hD).ne']
  exact le_top

/-- **Rescaling a class of functions.** If, for `c > 0`, the functions satisfying `Q` are exactly
the `c • F` with `F` satisfying `P`, then the supremum over `Q` of `ENNReal.ofReal (⨆ x, F x)` is
`c` times that over `P`. The functions need not be bounded above or attain their suprema. -/
theorem iSup₂_ofReal_iSup_eq_ofReal_mul {P Q : (α → ℝ) → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ F, Q (c • F) ↔ P F) :
    ⨆ (F : α → ℝ) (_ : Q F), ENNReal.ofReal (⨆ x, F x) =
      ENNReal.ofReal c * ⨆ (F : α → ℝ) (_ : P F), ENNReal.ofReal (⨆ x, F x) := by
  -- The maximum of `c • F` is `c` times the maximum of `F`.
  have hmax (F : α → ℝ) :
      ENNReal.ofReal (⨆ x, (c • F) x) = ENNReal.ofReal c * ENNReal.ofReal (⨆ x, F x) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Real.mul_iSup_of_nonneg hc.le,
      ENNReal.ofReal_mul hc.le]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) ?_
  · have hF' : F = c • (c⁻¹ • F) := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [hF'] at hF ⊢
    rw [hmax]
    gcongr
    exact le_iSup₂ (f := fun F (_ : P F) ↦ ENNReal.ofReal (⨆ x, F x)) _ ((h _).1 hF)
  · simp only [ENNReal.mul_iSup]
    refine iSup₂_le fun F hF ↦ ?_
    rw [← hmax]
    exact le_iSup₂ (f := fun F (_ : Q F) ↦ ENNReal.ofReal (⨆ x, F x)) _ ((h F).2 hF)

/-- **Reparametrizing a class of functions.** If surjections `f : α → β` and `g : β → α` carry
the functions satisfying `P` to functions satisfying `Q` by `F ↦ F ∘ g`, and back by
`G ↦ G ∘ f`, then the suprema of `ENNReal.ofReal (⨆ x, F x)` over the two classes agree. The
functions need not be bounded above or attain their suprema. -/
theorem iSup₂_ofReal_iSup_eq_of_comp {P : (α → ℝ) → Prop} {Q : (β → ℝ) → Prop} {f : α → β}
    {g : β → α} (hf : f.Surjective) (hg : g.Surjective) (hPQ : ∀ F, P F → Q (F ∘ g))
    (hQP : ∀ G, Q G → P (G ∘ f)) :
    ⨆ (G : β → ℝ) (_ : Q G), ENNReal.ofReal (⨆ y, G y) =
      ⨆ (F : α → ℝ) (_ : P F), ENNReal.ofReal (⨆ x, F x) := by
  refine le_antisymm (iSup₂_le fun G hG ↦ ?_) (iSup₂_le fun F hF ↦ ?_)
  · rw [← hf.iSup_comp G]
    exact le_iSup₂ (f := fun F (_ : P F) ↦ ENNReal.ofReal (⨆ x, F x)) (G ∘ f) (hQP G hG)
  · rw [← hg.iSup_comp F]
    exact le_iSup₂ (f := fun G (_ : Q G) ↦ ENNReal.ofReal (⨆ y, G y)) (F ∘ g) (hPQ F hF)

end TauCeti
