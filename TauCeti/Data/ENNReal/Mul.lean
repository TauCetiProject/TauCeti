/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import TauCeti.Algebra.Order.Ring.Basic

/-!
# Bounds by products in `ℝ≥0∞`

A bound `L ≤ a * b` in `ℝ≥0∞` holds trivially when one factor is infinite and none vanishes.
So when `L` vanishes whenever a factor does, it suffices to prove the bound for finite factors.
This is the shape of estimates such as `‖B(f, g)‖ ≤ C ‖B‖ ‖f‖ ‖g‖` with extended norms.
The file also records how real linear combinations convert to `ℝ≥0∞` via `ENNReal.ofReal`, and
how a strict inequality between two ratios is separated by a rational number.

## Main declarations

* `ENNReal.exists_rat_mul_lt_of_mul_lt_mul`: a strict inequality `a * d < c * b` with finite `a`
  and `d` is witnessed by a rational `q` with `a < q * b` and `q * d < c`.
* `ENNReal.lt_two_mul_of_le`: `a < 2 p` whenever `a ≤ p` with `p` finite and nonzero.
* `ENNReal.fact_one_le_coe_two_mul`: the instance `Fact (1 ≤ 2 p)` from `Fact (1 ≤ p)`, for
  exponents `p ∈ ℝ≥0`, so that `L^{2p}` and `W^{1,2p}` are normed spaces.
* `ENNReal.le_mul_of_ne_top_imp_le`: the reduction of `L ≤ a * b` to finite `a` and `b`.
* `ENNReal.le_mul_mul_of_ne_top_imp_le`: the reduction of `L ≤ c * a * b` to finite `c`, `a`
  and `b`.
* `ENNReal.mul_mul_pow_le_mul_div_pow_mul`: a coefficient bound absorbs division by a finite
  positive factor in a natural power.
* `ENNReal.one_le_of_le_mul_left`: a factor `a` with `b ≤ a * b` for a finite nonzero `b` is at
  least `1`.
* `ENNReal.eq_zero_of_forall_le_mul`: a quantity bounded by a fixed finite multiple of every
  positive `ε` vanishes.
* `ENNReal.coe_inv_mul_mul_coe_mul`: cancels a nonzero `ℝ≥0` scale across an extended-real
  factor, including when that factor is infinite.
* `ENNReal.mul_le_mul_sq_add_inv_mul_sq`: Young's inequality `x y ≤ k x² + k⁻¹ y²` for every
  `k`.
* `ENNReal.mul_two_sub_le_one`: `x (2 - x) ≤ 1` for every `x`, with truncated subtraction.
* `ENNReal.add_le_coe_mul`, `ENNReal.coe_mul_le_coe_mul`, `ENNReal.le_coe_mul_of_le_mul_mul`,
  `ENNReal.le_coe_mul_add_of_le_mul_add_mul`,
  `ENNReal.le_coe_mul_add_add_of_le_mul_add_mul_add_mul`,
  `ENNReal.coe_mul_le_coe_add_mul_add_mul`, `ENNReal.sum_natCast_mul_le_coe_mul`:
  bookkeeping for linear bounds `x ≤ c A` with coefficients in `ℝ≥0`.
* `ENNReal.sum_le_ofReal_card_mul`: a sum of `#s` terms, each at most `ofReal c`, is at most
  `ofReal (#s * c)`.
* `ENNReal.le_mul_add_mul_of_le`: combines a chain of `ℝ≥0∞` bounds `X ≤ L Y`,
  `Y ≤ C₀ (g' + W w')`, `g' ≤ L g`, `W ≤ c V`, and `w' ≤ L w` (with `1 ≤ c`) into
  `X ≤ L² C₀ c (g + V w)`.
* `ENNReal.le_ofReal_mul_add_ofReal_mul_of_toReal_le`: a real linear bound between finite
  extended reals, read in `ℝ≥0∞` with coefficients `ENNReal.ofReal c`.
* `ENNReal.mul_ofReal_mul_add_ofReal_mul_le_ofReal`: conversely, a real upper bound for a finite
  multiple of such a linear combination, read in `ℝ≥0∞`.
* `ENNReal.add_le_add_one_mul`: if `k ≠ 0`, `A` is at most the share `1 / (k + 1)` of a finite
  `A + B`, and `B ≤ k P`, then `A + B ≤ (k + 1) P`.
* `ENNReal.add_le_add_of_mul_le_mul`: if `a` and `b` are at most `c`, and `a * b ≤ c * d`, then
  `a + b ≤ c + d`.
* `ENNReal.ofReal_mul_div_le_of_le`: a comparison of real scaled ratios transfers to `ℝ≥0∞`.
* `ENNReal.ofReal_mul_add_mul`: `ENNReal.ofReal` distributes over `c * (x + y * z)` for
  nonnegative `x`, `y` and `z`.
* `ENNReal.ofReal_le_coe_mul_ofReal_iff`: a real bound `a ≤ C b` with `C : ℝ≥0` and `0 ≤ b`,
  read in `ℝ≥0∞`.
* `ENNReal.mul_sum_choose_mul_mul_ne_top`: a Leibniz-type bound
  `c ∑_{i ≤ k} (k choose i) s_i t_(k-i)` with finite factors is finite.
* `ENNReal.iSup_mul_iSup_of_monotone`: `(⨆ i, f i) * ⨆ i, g i = ⨆ i, f i * g i` for families
  `f` and `g` monotone on a common directed preorder.
* `ENNReal.exists_ge_one_forall_mem_Icc_of_le_mul_of_le`: combining a lower bound
  `ofReal (g i) ≤ ofReal C₁ * Z i` with an upper bound `Z i ≤ ofReal (C₂ * g i)` for nonnegative `g`
  into a two-sided bound with constant `C ≥ 1`.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- A strict inequality `a * d < c * b` in `ℝ≥0∞`, with `a` and `d` finite, is witnessed by a
rational `q` separating the ratios `a / b` and `c / d`, in the cross-multiplied form
`a < q * b` and `q * d < c`. -/
theorem exists_rat_mul_lt_of_mul_lt_mul {a b c d : ℝ≥0∞} (ha : a ≠ ∞) (hd : d ≠ ∞)
    (h : a * d < c * b) : ∃ q : ℚ, a < ENNReal.ofReal q * b ∧ ENNReal.ofReal q * d < c := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at h
  have hc0 : c ≠ 0 := by rintro rfl; simp at h
  have hlt : a / b < c / d := by
    rcases eq_or_ne b ∞ with rfl | hb
    · simpa using ENNReal.div_pos hc0 hd
    rw [ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb)]
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa [ENNReal.div_zero hc0, ENNReal.top_mul hb0] using ha.lt_top
    · rwa [← ENNReal.mul_div_right_comm, ENNReal.lt_div_iff_mul_lt (Or.inl hd0) (Or.inl hd)]
  obtain ⟨q, -, hq₁, hq₂⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
  rw [ENNReal.ofNNReal_toNNReal] at hq₁ hq₂
  refine ⟨q, ?_, ENNReal.mul_lt_of_lt_div hq₂⟩
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [ENNReal.mul_top (pos_of_gt hq₁).ne']
    exact ha.lt_top
  · exact (ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb)).1 hq₁

/-- A finite nonzero `p` is less than `2 p`, and so is everything up to `p`. -/
theorem lt_two_mul_of_le {a p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (h : a ≤ p) : a < 2 * p :=
  h.trans_lt (by
    rw [two_mul]
    exact lt_add_right hp_top hp0)

/-- The exponent `2 p` is at least `1` whenever `p` is: the instance that makes `L^{2p}` and
`W^{1,2p}` normed spaces, for instance in the Sobolev embedding `W^{2,p} → W^{1,2p}`. -/
instance fact_one_le_coe_two_mul {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] :
    Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞)) :=
  ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans (by
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
    exact le_mul_of_one_le_left zero_le one_le_two)⟩

/-- To bound `L` by `a * b`, it suffices to treat finite `a` and `b`, provided `L` vanishes when
`a` or `b` does: otherwise the right side is infinite. -/
theorem le_mul_of_ne_top_imp_le {L a b : ℝ≥0∞} (ha : a = 0 → L = 0) (hb : b = 0 → L = 0)
    (hfin : a ≠ ∞ → b ≠ ∞ → L ≤ a * b) : L ≤ a * b := by
  by_cases ha0 : a = 0
  · exact (ha ha0).le.trans zero_le
  by_cases hb0 : b = 0
  · exact (hb hb0).le.trans zero_le
  by_cases hat : a = ∞
  · rw [hat, top_mul hb0]
    exact le_top
  by_cases hbt : b = ∞
  · rw [hbt, mul_top ha0]
    exact le_top
  exact hfin hat hbt

/-- To bound `L` by `c * a * b`, it suffices to treat finite `c`, `a` and `b`, provided `L`
vanishes when `c`, `a` or `b` does: otherwise the right side is infinite. -/
theorem le_mul_mul_of_ne_top_imp_le {L c a b : ℝ≥0∞} (hc : c = 0 → L = 0) (ha : a = 0 → L = 0)
    (hb : b = 0 → L = 0) (hfin : c ≠ ∞ → a ≠ ∞ → b ≠ ∞ → L ≤ c * a * b) : L ≤ c * a * b := by
  refine le_mul_of_ne_top_imp_le (fun h => (mul_eq_zero.1 h).elim hc ha) hb fun hca hbt => ?_
  by_cases ha0 : a = 0
  · exact (ha ha0).le.trans zero_le
  by_cases hc0 : c = 0
  · exact (hc hc0).le.trans zero_le
  exact hfin (fun h => hca (by rw [h, top_mul ha0])) (fun h => hca (by rw [h, mul_top hc0])) hbt

/-- If `c * C ^ n ≤ a`, dividing the power's base by a finite positive `C` absorbs the
coefficient `c` into `a`, even when the base or an additional factor is infinite. -/
theorem mul_mul_pow_le_mul_div_pow_mul (V : ℝ≥0∞) {c a r : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}
    (hC : C ≠ 0) (hca : c * (C : ℝ≥0∞) ^ n ≤ a) :
    c * V * r ^ n ≤ a * ((r / (C : ℝ≥0∞)) ^ n * V) := by
  have hcancel : (C : ℝ≥0∞) ^ n * (r / (C : ℝ≥0∞)) ^ n = r ^ n := by
    rw [← mul_pow, ENNReal.mul_div_cancel (coe_ne_zero.2 hC) coe_ne_top]
  calc
    c * V * r ^ n = c * ((C : ℝ≥0∞) ^ n * (r / (C : ℝ≥0∞)) ^ n) * V := by
      rw [hcancel]
      ac_rfl
    _ = (c * (C : ℝ≥0∞) ^ n) * ((r / (C : ℝ≥0∞)) ^ n * V) := by ac_rfl
    _ ≤ _ := mul_le_mul_left hca _

/-- A factor `a` with `b ≤ a * b` for some finite nonzero `b` is at least `1`. -/
theorem one_le_of_le_mul_left {a b : ℝ≥0∞} (hb₀ : b ≠ 0) (hb : b ≠ ∞) (h : b ≤ a * b) :
    1 ≤ a :=
  (ENNReal.mul_le_mul_iff_left hb₀ hb).1 (by rwa [one_mul])

/-- If `x ≤ C * ε` for every nonzero `ε` and a finite constant `C`, then `x = 0`. -/
theorem eq_zero_of_forall_le_mul {x C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ ε ≠ 0, x ≤ C * ε) :
    x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
  rw [zero_add]
  rcases eq_or_ne C 0 with rfl | hC0
  · exact (h 1 one_ne_zero).trans (by rw [zero_mul]; exact zero_le)
  · calc x ≤ C * (δ / C) := h _ (ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hδ.ne', hC⟩)
      _ = δ := ENNReal.mul_div_cancel hC0 hC

/-- **Young's inequality with a parameter**: `x y ≤ k x² + k⁻¹ y²` for every `k`. -/
theorem mul_le_mul_sq_add_inv_mul_sq (k x y : ℝ≥0∞) : x * y ≤ k * x ^ 2 + k⁻¹ * y ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simp [hy]
  rcases eq_or_ne k ∞ with rfl | hk'
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp [hx]
  rcases le_total x (k⁻¹ * y) with h | h
  · calc x * y ≤ k⁻¹ * y * y := mul_le_mul_left h y
      _ = k⁻¹ * y ^ 2 := by rw [mul_assoc, sq]
      _ ≤ _ := le_add_self
  · have hy : y ≤ k * x := by
      calc y = k * (k⁻¹ * y) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hk hk', one_mul]
        _ ≤ k * x := mul_le_mul_right h k
    calc x * y ≤ x * (k * x) := mul_le_mul_right hy x
      _ = k * x ^ 2 := by ring
      _ ≤ _ := le_self_add

/-- For every `x` in `ℝ≥0∞`, `x * (2 - x) ≤ 1`, with equality at `x = 1`. The subtraction is
truncated, so the product vanishes for `2 ≤ x`. -/
theorem mul_two_sub_le_one (x : ℝ≥0∞) : x * (2 - x) ≤ 1 := by
  obtain h | h := le_total 2 x
  · simp [tsub_eq_zero_of_le h]
  lift x to ℝ≥0 using (h.trans_lt ofNat_lt_top).ne
  have hx : x ≤ 2 := by exact_mod_cast h
  have key : x * (2 - x) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hx]
    exact TauCeti.mul_two_sub_le_one (x : ℝ)
  exact_mod_cast key

/-- Cancel a nonzero `ℝ≥0` scale across an arbitrary extended-real factor. -/
theorem coe_inv_mul_mul_coe_mul {b : ℝ≥0} (hb : b ≠ 0) (D : ℝ≥0) (X : ℝ≥0∞) :
    (b⁻¹ : ℝ≥0) * X * (D * b : ℝ≥0) = D * X := by
  rw [mul_right_comm, ← ENNReal.coe_mul, mul_comm D b, inv_mul_cancel_left₀ hb]

/-- Adding two linear bounds `x ≤ c A` and `y ≤ d A`, with coefficients in `ℝ≥0`. -/
theorem add_le_coe_mul {x y A : ℝ≥0∞} {c d : ℝ≥0} (hx : x ≤ c * A) (hy : y ≤ d * A) :
    x + y ≤ ↑(c + d) * A := by
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add hx hy

/-- Scaling a linear bound `x ≤ c A` by `d ∈ ℝ≥0`. -/
theorem coe_mul_le_coe_mul {x A : ℝ≥0∞} {c d : ℝ≥0} (hx : x ≤ c * A) :
    ↑d * x ≤ ↑(d * c) * A := by
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right hx _

/-- Combining a product bound `x ≤ C a b` with `a ≤ M` and `b ≤ c A` into a linear bound
`x ≤ (C M c) A`, with coefficients in `ℝ≥0`. -/
theorem le_coe_mul_of_le_mul_mul {x a b A : ℝ≥0∞} {C M c : ℝ≥0} (h : x ≤ C * a * b)
    (ha : a ≤ M) (hb : b ≤ c * A) : x ≤ ↑(C * M * c) * A := by
  refine h.trans ?_
  rw [show (↑(C * M * c) : ℝ≥0∞) * A = C * M * (c * A) by push_cast; ring]
  gcongr

/-- Combining `X ≤ L * Y`, `Y ≤ C₀ * (g' + W * w')`, `g' ≤ L * g`, `W ≤ c * V` and `w' ≤ L * w`
with `1 ≤ c` into `X ≤ L ^ 2 * C₀ * c * (g + V * w)`. -/
theorem le_mul_add_mul_of_le {X Y g g' W V w w' L C₀ c : ℝ≥0∞} (hc : 1 ≤ c)
    (hX : X ≤ L * Y) (hY : Y ≤ C₀ * (g' + W * w')) (hg : g' ≤ L * g) (hW : W ≤ c * V)
    (hw : w' ≤ L * w) :
    X ≤ L ^ 2 * C₀ * c * (g + V * w) := by
  have hsum : L * g + c * V * (L * w) ≤ L * c * (g + V * w) := by
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq (by ring))
    calc L * g = L * 1 * g := by rw [mul_one]
      _ ≤ L * c * g := by gcongr
  calc X ≤ L * (C₀ * (L * g + c * V * (L * w))) :=
        hX.trans (mul_le_mul_right (hY.trans (mul_le_mul_right
          (add_le_add hg (mul_le_mul' hW hw)) _)) _)
    _ ≤ L * (C₀ * (L * c * (g + V * w))) := by gcongr
    _ = L ^ 2 * C₀ * c * (g + V * w) := by ring

/-- Absorbing a finite weight `W` into a linear bound: `x ≤ C (a' + W b')` with `a' ≤ a` and
`b' ≤ b` gives `x ≤ (C max 1 W) (a + b)`, with coefficient in `ℝ≥0`. -/
theorem le_coe_mul_add_of_le_mul_add_mul {x a a' b b' W : ℝ≥0∞} {C : ℝ≥0} (hW : W ≠ ∞)
    (hx : x ≤ C * (a' + W * b')) (ha : a' ≤ a) (hb : b' ≤ b) :
    x ≤ ↑(C * (max 1 W).toNNReal) * (a + b) := by
  rw [ENNReal.coe_mul, coe_toNNReal (max_ne_top one_ne_top hW)]
  calc x ≤ C * (a' + W * b') := hx
    _ ≤ C * (max 1 W * a + max 1 W * b) := by
        gcongr
        · exact ha.trans (le_mul_of_one_le_left' (le_max_left _ _))
        · exact le_max_right _ _
    _ = C * max 1 W * (a + b) := by ring

/-- Absorbing two finite weights `V` and `W` into a linear bound: `x ≤ C (a' + V b' + W c')` with
`a' ≤ a`, `b' ≤ b` and `c' ≤ c` gives `x ≤ (C max 1 (max V W)) (a + b + c)`, with coefficient in
`ℝ≥0`. -/
theorem le_coe_mul_add_add_of_le_mul_add_mul_add_mul {x a a' b b' c c' V W : ℝ≥0∞} {C : ℝ≥0}
    (hV : V ≠ ∞) (hW : W ≠ ∞) (hx : x ≤ C * (a' + V * b' + W * c')) (ha : a' ≤ a) (hb : b' ≤ b)
    (hc : c' ≤ c) : x ≤ ↑(C * (max 1 (max V W)).toNNReal) * (a + b + c) := by
  rw [ENNReal.coe_mul, coe_toNNReal (max_ne_top one_ne_top (max_ne_top hV hW))]
  calc x ≤ C * (a' + V * b' + W * c') := hx
    _ ≤ C * (max 1 (max V W) * a + max 1 (max V W) * b + max 1 (max V W) * c) := by
        gcongr
        · exact ha.trans (le_mul_of_one_le_left' (le_max_left _ _))
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
    _ = C * max 1 (max V W) * (a + b + c) := by ring

/-- A coefficient `C = A x + B y z` is at most `(A + B) (x + y z)`, so
`C N ≤ (A + B) (x + y z) N`, with coefficients in `ℝ≥0`. -/
theorem coe_mul_le_coe_add_mul_add_mul {A B C x y z : ℝ≥0} (h : C = A * x + B * (y * z))
    (N : ℝ≥0∞) : (C : ℝ≥0∞) * N ≤ ((A + B : ℝ≥0) : ℝ≥0∞) * (x + y * z) * N := by
  gcongr
  norm_cast
  rw [h, add_mul, mul_add, mul_add]
  exact add_le_add (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le)

/-- Adding up termwise bounds `xᵢ ≤ (Aᵢ Mᵃⁱ Bᵢ Mᵇⁱ) A₀` whose exponents satisfy `aᵢ + bᵢ = N`,
with multiplicities `Cᵢ ∈ ℕ`, into the linear bound `∑ᵢ Cᵢ xᵢ ≤ ((∑ᵢ Cᵢ Aᵢ Bᵢ) Mᴺ) A₀` with
coefficients in `ℝ≥0`. -/
theorem sum_natCast_mul_le_coe_mul {ι : Type*} {s : Finset ι} (C : ι → ℕ) {x : ι → ℝ≥0∞}
    {A B : ι → ℝ≥0} {M : ℝ≥0} {N : ℕ} (a b : ι → ℕ) {A₀ : ℝ≥0∞}
    (hab : ∀ i ∈ s, a i + b i = N)
    (h : ∀ i ∈ s, x i ≤ ↑(A i * M ^ a i * (B i * M ^ b i)) * A₀) :
    ∑ i ∈ s, (C i : ℝ≥0∞) * x i ≤ ↑((∑ i ∈ s, C i * (A i * B i)) * M ^ N) * A₀ := by
  rw [Finset.sum_mul, ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  calc (C i : ℝ≥0∞) * x i ≤ C i * (↑(A i * M ^ a i * (B i * M ^ b i)) * A₀) := by
        gcongr
        exact h i hi
    _ = _ := by
        rw [← hab i hi, pow_add]
        push_cast
        ring

/-- A sum of terms each at most `ofReal c` is at most `ofReal (#s * c)`. -/
theorem sum_le_ofReal_card_mul {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} {c : ℝ}
    (h : ∀ i ∈ s, f i ≤ ENNReal.ofReal c) : ∑ i ∈ s, f i ≤ ENNReal.ofReal (s.card * c) := by
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The real value of `ofReal c₁ * A + ofReal c₂ * B`, for finite `A`, `B` and `c₁, c₂ ≥ 0`. -/
theorem toReal_ofReal_mul_add_ofReal_mul {A B : ℝ≥0∞} {c₁ c₂ : ℝ} (hA : A ≠ ∞) (hB : B ≠ ∞)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B).toReal = c₁ * A.toReal + c₂ * B.toReal := by
  rw [toReal_add (mul_ne_top ofReal_ne_top hA) (mul_ne_top ofReal_ne_top hB),
    toReal_ofReal_mul _ _ hc₁, toReal_ofReal_mul _ _ hc₂]

/-- A real bound `x ≤ c₁ A + c₂ B` between finite extended reals, with `c₁, c₂ ≥ 0`, as the
linear bound `x ≤ ofReal c₁ * A + ofReal c₂ * B` in `ℝ≥0∞`. -/
theorem le_ofReal_mul_add_ofReal_mul_of_toReal_le {x A B : ℝ≥0∞} {c₁ c₂ : ℝ} (hx : x ≠ ∞)
    (hA : A ≠ ∞) (hB : B ≠ ∞) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : x.toReal ≤ c₁ * A.toReal + c₂ * B.toReal) :
    x ≤ ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B :=
  ofReal_toReal hx ▸ ofReal_le_of_le_toReal
    (h.trans_eq (toReal_ofReal_mul_add_ofReal_mul hA hB hc₁ hc₂).symm)

/-- A real bound `k (c₁ A + c₂ B) ≤ X`, with `k`, `A`, `B` finite and `c₁, c₂ ≥ 0`, as the bound
`k * (ofReal c₁ * A + ofReal c₂ * B) ≤ ofReal X` in `ℝ≥0∞`. -/
theorem mul_ofReal_mul_add_ofReal_mul_le_ofReal {k A B : ℝ≥0∞} {c₁ c₂ X : ℝ} (hk : k ≠ ∞)
    (hA : A ≠ ∞) (hB : B ≠ ∞) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : k.toReal * (c₁ * A.toReal + c₂ * B.toReal) ≤ X) :
    k * (ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B) ≤ ENNReal.ofReal X := by
  rw [← toReal_ofReal_mul_add_ofReal_mul hA hB hc₁ hc₂, ← toReal_mul] at h
  exact (le_ofReal_iff_toReal_le (mul_ne_top hk (add_ne_top.2
    ⟨mul_ne_top ofReal_ne_top hA, mul_ne_top ofReal_ne_top hB⟩)) (toReal_nonneg.trans h)).2 h

/-- A real inequality between two scaled ratios gives the extended nonnegative real inequality
when the scales are nonnegative and the denominators are positive. -/
theorem ofReal_mul_div_le_of_le {a b c d p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : 0 < c) (hd : 0 < d) (h : p * a / c ≤ q * b / d) :
    ENNReal.ofReal p * ENNReal.ofReal a / ENNReal.ofReal c ≤
      ENNReal.ofReal q * ENNReal.ofReal b / ENNReal.ofReal d := by
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_div_of_pos hc,
    ← ENNReal.ofReal_div_of_pos hd]
  exact ENNReal.ofReal_le_ofReal h

/-- Distribute `ENNReal.ofReal` over a scaled nonnegative affine combination `c * (x + y * z)`. -/
theorem ofReal_mul_add_mul {c x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (c * (x + y * z)) =
      ENNReal.ofReal c * (ENNReal.ofReal x + ENNReal.ofReal y * ENNReal.ofReal z) := by
  by_cases hc : 0 ≤ c
  · rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add hx (mul_nonneg hy hz), ENNReal.ofReal_mul hy]
  · have hle : c * (x + y * z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc)
      (add_nonneg hx (mul_nonneg hy hz))
    rw [ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_of_nonpos (le_of_not_ge hc), zero_mul]

/-- A real bound `a ≤ C * b` with a coefficient `C : ℝ≥0` and nonnegative `b`, read in `ℝ≥0∞`. -/
theorem ofReal_le_coe_mul_ofReal_iff {a b : ℝ} {C : ℝ≥0} (hb : 0 ≤ b) :
    ENNReal.ofReal a ≤ C * ENNReal.ofReal b ↔ a ≤ C * b := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hb)]

/-- A Leibniz-type bound `c ∑_{i ≤ k} (k choose i) s_i t_(k-i)` is finite when `c` and every `s_i`
and `t_i` are. -/
theorem mul_sum_choose_mul_mul_ne_top {c : ℝ≥0∞} {s t : ℕ → ℝ≥0∞} (hc : c ≠ ∞)
    (hs : ∀ i, s i ≠ ∞) (ht : ∀ i, t i ≠ ∞) (k : ℕ) :
    c * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ≥0∞) * s i * t (k - i) ≠ ∞ :=
  mul_ne_top hc (sum_ne_top.2 fun i _ ↦ mul_ne_top (mul_ne_top (natCast_ne_top _) (hs i)) (ht _))

/-- If `(k + 1) A ≤ A + B` with `A + B` finite, and `B ≤ k P` with `k` nonzero, then
`A + B ≤ (k + 1) P`: for finite `k` the first bound says `k A ≤ B`, so that `A ≤ P`. -/
theorem add_le_add_one_mul {k A B P : ℝ≥0∞} (hk : k ≠ 0) (hAB : A + B ≠ ∞)
    (hA : (k + 1) * A ≤ A + B) (hB : B ≤ k * P) : A + B ≤ (k + 1) * P := by
  obtain ⟨hA', hB'⟩ := ENNReal.add_ne_top.1 hAB
  have hkA : k * A ≤ B := by
    rw [add_one_mul, add_comm] at hA
    exact ENNReal.le_of_add_le_add_left hA' hA
  have hAP : A ≤ P :=
    ((ENNReal.le_div_iff_mul_le (Or.inl hk) (Or.inr hB')).2
      (by rw [mul_comm]; exact hkA)).trans (ENNReal.div_le_of_le_mul' hB)
  rw [add_one_mul, add_comm]
  exact add_le_add hB hAP

/-- If `a` and `b` are at most `c`, and `a * b ≤ c * d`, then `a + b ≤ c + d`. -/
theorem add_le_add_of_mul_le_mul {a b c d : ℝ≥0∞} (ha : a ≤ c) (hb : b ≤ c)
    (h : a * b ≤ c * d) : a + b ≤ c + d := by
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  rcases eq_or_ne d ∞ with rfl | hd
  · simp
  lift c to NNReal using hc
  lift d to NNReal using hd
  lift a to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top ha
  lift b to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top hb
  norm_cast at *
  rcases eq_or_ne c 0 with rfl | hc
  · simp_all
  refine le_of_mul_le_mul_left ?_ (pos_iff_ne_zero.mpr hc)
  rw [← NNReal.coe_le_coe] at *
  push_cast at *
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- For two families that are monotone on a common directed preorder, the product of the suprema is
the supremum of the products. This is the multiplicative analogue of
`ENNReal.iSup_add_iSup_of_monotone`. -/
theorem iSup_mul_iSup_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {f g : ι → ℝ≥0∞}
    (hf : Monotone f) (hg : Monotone g) : (⨆ i, f i) * ⨆ i, g i = ⨆ i, f i * g i := by
  refine le_antisymm ?_ ENNReal.iSup_mul_le
  simp only [iSup_mul, mul_iSup]
  refine iSup₂_le fun j i ↦ ?_
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact le_iSup_of_le k (mul_le_mul' (hf hik) (hg hjk))

/-- Combine a lower bound `ofReal (g i) ≤ ofReal C₁ * Z i` and an upper bound
`Z i ≤ ofReal (C₂ * g i)` for nonnegative `g` into a two-sided bound with constant `C ≥ 1`. -/
theorem exists_ge_one_forall_mem_Icc_of_le_mul_of_le {ι : Type*} {Z : ι → ℝ≥0∞} {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {C₁ C₂ : ℝ}
    (hlow : ∀ i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal C₁ * Z i)
    (hup : ∀ i, Z i ≤ ENNReal.ofReal (C₂ * g i)) :
    ∃ C ≥ 1, ∀ i,
      Z i ∈ Set.Icc (ENNReal.ofReal (C⁻¹ * g i)) (ENNReal.ofReal (C * g i)) := by
  let C := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := one_pos.trans_le hC
  refine ⟨C, hC, fun i ↦ ⟨?_, (hup i).trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  · rw [ENNReal.ofReal_mul (inv_pos.2 hC₀).le, ENNReal.ofReal_inv_of_pos hC₀,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hC₀).ne' ENNReal.ofReal_ne_top]
    refine (hlow i).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact (le_max_left _ _).trans (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hg i)

end ENNReal
