/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Basic
public import TauCeti.Probability.Martingale.Difference.Hilbert
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.Basic

/-!
# Martingale type and cotype

For a sequence `f : ℕ → Ω → E` the *jump norm* `jumpNorm f N s` is the pointwise `ℓˢ` norm of
the initial value `f 0` and the differences `f (j + 1) - f j`, `j < N`. A Banach space `X` has
*martingale type* `t` with outer exponent `r` and constant `C` if the terminal value of every
`X`-valued martingale is controlled in `Lʳ` by `C` times its jump norm with exponent `t`, and
*martingale cotype* `q` if the reverse inequality holds for the jump norm with exponent `q`.

By design, the predicates `TauCeti.MartingaleTypeBound` and `TauCeti.MartingaleCotypeBound` test
only martingales on finite probability spaces. Hytönen–van Neerven–Veraar–Weis define martingale
type and cotype `p` through general `Lᵖ` martingale difference sequences, with a single exponent.
For exponents at least `1`, `TauCeti.Probability.Martingale.TypeCotype.OnCover` shows by
approximation that the finite tests admit the same constants as all martingales on a cover, on
filtrations whose initial level is σ-finite; for equal inner and outer exponents (`r = t` for type,
`r = q` for cotype) this is their notion. For `r` different from the inner exponent, comparing with
their notion also needs the change-of-exponent theorem.

The exponents are meant to be positive (the type and cotype theory uses exponents at least `1`),
and the space is meant to be complete. As usual, the definitions accept every real exponent and
every normed space, and the theorems carry the hypotheses they need. On an incomplete space,
Mathlib's conditional expectation of a function that is not measurable for the smaller σ-algebra
is `0`, so `MeasureTheory.Martingale` tests a different class of sequences, including some that
are not genuine martingales and excluding some that are; the predicates are only junk values
there.

We prove the elementary facts about these notions:

* every normed space has martingale type `1` with constant `1`, for every outer exponent, by the
  triangle inequality;
* a martingale type bound passes to every smaller positive exponent, and a cotype bound to every
  larger exponent, because the `ℓˢ` norm is antitone in `s`; in particular a cotype bound gives the
  same bound for the maximal jump `TauCeti.jumpMax`, the `ℓ^∞` norm of the jumps;
* martingale type and cotype bounds pass to every Banach space that embeds by a linear isometry,
  since a continuous linear map sends martingales to martingales; in particular they are
  invariant under linear isometric equivalences. For positive inner exponents they pass to every
  Banach space `X` with a continuous linear map `L` into the given space satisfying
  `‖x‖ ≤ c ‖L x‖`, with the constant multiplied by `c ‖L‖`;
* for positive inner and outer exponents, no type or cotype bound of a nontrivial space has a
  constant below `1`, as the constant martingales show;
* a Hilbert space has martingale type `2` and cotype `2` with outer exponent `2` and
  constant `1`, by the orthogonality of martingale differences
  (`MeasureTheory.Martingale.eLpNorm_sq_eq_add_sum`). By the previous item, in a nontrivial
  Hilbert space `1` is the best constant in both.

## Main definitions

* `TauCeti.jumpNorm f N s`: the `ℓˢ` norm of `(f 0, f 1 - f 0, …, f N - f (N - 1))`.
* `TauCeti.jumpTerm f ω`: the family `(‖f 0 ω‖, ‖f 1 ω - f 0 ω‖, …)` of jump terms, whose first
  `N + 1` entries have `ℓˢ` norm `jumpNorm f N s ω` (`TauCeti.jumpNorm_eq_sum_jumpTerm`).
* `TauCeti.jumpMax f N`: the largest of the first `N + 1` jump terms, the `ℓ^∞` norm of
  `(f 0, f 1 - f 0, …, f N - f (N - 1))`.
* `TauCeti.MartingaleTypeBound X t r C`, `TauCeti.MartingaleCotypeBound X q r C`: martingale type
  and cotype bounds tested on finite probability spaces.

## Main results

* `TauCeti.jumpTerm_eq_enorm_jumpDiff`: the jump terms are the norms of the differences
  imported from `TauCeti.Probability.Martingale.Difference.Basic`.
* `TauCeti.martingaleTypeBound_one`: every normed space has martingale type `1` with constant `1`.
* `TauCeti.eLpNorm_jumpNorm_le_of_exponent_le`: the `Lᵖ` norm of the jump norm is antitone in the
  positive exponent.
* `TauCeti.eLpNorm_jumpNorm_rpow_of_finite`: on a finite space, the `p`-th power of the `Lᵖ` norm
  of the jump norm with exponent `p` is the sum of the `p`-th moments of the initial value and of
  the differences.
* `TauCeti.jumpNorm_two_eq_ofReal_sqrt`: the jump norm with exponent `2` is the Euclidean norm of
  the initial value and the differences.
* `TauCeti.jumpNorm_add_le`: Minkowski's inequality for the jump norm with exponent `s ≥ 1`.
* `TauCeti.jumpNorm_restart_le`: restarting a path at a later time from its previous value can
  only decrease its jump norm with any exponent `s ≥ 0`.
* `TauCeti.eLpNorm_jumpNorm_le_add`: processes within `δ` of each other in `Lᵖ` up to time `N`
  have jump norms within `(2N + 1) δ` of each other in `Lᵖ`.
* `TauCeti.martingaleTypeBound_iff`, `TauCeti.martingaleCotypeBound_iff`,
  `TauCeti.MartingaleTypeBound.eLpNorm_le`, `TauCeti.MartingaleCotypeBound.eLpNorm_jumpNorm_le`:
  the defining inequalities.
* `TauCeti.MartingaleTypeBound.mono`, `TauCeti.MartingaleCotypeBound.mono`: monotonicity in the
  exponent and the constant.
* `TauCeti.MartingaleTypeBound.of_linearIsometry`,
  `TauCeti.MartingaleCotypeBound.of_linearIsometry`, `LinearIsometryEquiv.martingaleTypeBound_iff`,
  `LinearIsometryEquiv.martingaleCotypeBound_iff`: bounds pass to subspaces and are invariant under
  linear isometric equivalences.
* `LipschitzWith.jumpNorm_comp_le`, `AntilipschitzWith.jumpNorm_le_mul_jumpNorm_comp`:
  composing with a map `L` fixing `0` multiplies the jump norm by at most `c` when `L` is
  `c`-Lipschitz, and by at least `1 / c` when `‖x - y‖ ≤ c ‖L x - L y‖`.
* `TauCeti.MartingaleTypeBound.of_antilipschitz`,
  `TauCeti.MartingaleCotypeBound.of_antilipschitz`: bounds pass to isomorphic copies of subspaces,
  with the constant multiplied by `c ‖L‖`.
* `TauCeti.jumpMax_le_jumpNorm`, `TauCeti.MartingaleCotypeBound.eLpNorm_jumpMax_le`: the maximal
  jump is at most every jump norm, so a cotype bound also bounds the maximal jump.
* `TauCeti.eLpNorm_jumpMax_le_two_mul_eLpNorm_biSup_eNorm`: the `Lᵖ` norm of the maximal jump is
  at most twice that of the running maximum of the norms.
* `TauCeti.MartingaleTypeBound.one_le`, `TauCeti.MartingaleCotypeBound.one_le`: for positive inner
  and outer exponents, the constants of a nontrivial space are at least `1`.
* `MeasureTheory.Martingale.eLpNorm_jumpNorm_two`: for a Hilbert-valued martingale, the
  `L²` norm of the jump norm with exponent `2` equals the `L²` norm of the terminal value.
* `TauCeti.martingaleTypeBound_two`, `TauCeti.martingaleCotypeBound_two`: a Hilbert space has
  martingale type and cotype `2` with constant `1`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5, pp. 238–244.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} [SeminormedAddCommGroup E]

/-- The jump norm of `f : ℕ → Ω → E` up to time `N` with exponent `s`: the pointwise `ℓˢ` norm
`(‖f 0‖ˢ + ∑_{j < N} ‖f (j + 1) - f j‖ˢ) ^ (1 / s)` of the initial value and the first `N`
differences. It is an `ℓˢ` norm for `s > 0`, the intended range; for `s ≤ 0` the formula is only a
junk value (at `s = 0` it is identically `1`). -/
noncomputable def jumpNorm (f : ℕ → Ω → E) (N : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (‖f 0 ω‖ₑ ^ s + ∑ j ∈ range N, ‖f (j + 1) ω - f j ω‖ₑ ^ s) ^ (1 / s)

/-- Unfolding lemma for `TauCeti.jumpNorm`. -/
theorem jumpNorm_def (f : ℕ → Ω → E) (N : ℕ) (s : ℝ) (ω : Ω) :
    jumpNorm f N s ω = (‖f 0 ω‖ₑ ^ s + ∑ j ∈ range N, ‖f (j + 1) ω - f j ω‖ₑ ^ s) ^ (1 / s) :=
  (rfl)

/-- The terms of the jump norm at `ω`: `jumpTerm f ω 0 = ‖f 0 ω‖ₑ` is the norm of the initial
value and `jumpTerm f ω (j + 1) = ‖f (j + 1) ω - f j ω‖ₑ` the norm of the `j`-th difference, so
that `TauCeti.jumpNorm f N s ω` is the `ℓˢ` norm of the first `N + 1` terms
(`TauCeti.jumpNorm_eq_sum_jumpTerm`). -/
noncomputable def jumpTerm (f : ℕ → Ω → E) (ω : Ω) : ℕ → ℝ≥0∞
  | 0 => ‖f 0 ω‖ₑ
  | j + 1 => ‖f (j + 1) ω - f j ω‖ₑ

/-- The initial jump term is the norm of the initial value. -/
@[simp]
theorem jumpTerm_zero (f : ℕ → Ω → E) (ω : Ω) : jumpTerm f ω 0 = ‖f 0 ω‖ₑ :=
  (rfl)

/-- The jump term of index `j + 1` is the norm of the difference `f (j + 1) - f j`. -/
@[simp]
theorem jumpTerm_succ (f : ℕ → Ω → E) (ω : Ω) (j : ℕ) :
    jumpTerm f ω (j + 1) = ‖f (j + 1) ω - f j ω‖ₑ :=
  (rfl)

/-- The jump terms are the norms of the differences. -/
theorem jumpTerm_eq_enorm_jumpDiff (f : ℕ → Ω → E) (ω : Ω) (j : ℕ) :
    jumpTerm f ω j = ‖jumpDiff f j ω‖ₑ := by
  cases j <;> simp

/-- The jump norm up to time `N` is the `ℓˢ` norm of the first `N + 1` jump terms. -/
theorem jumpNorm_eq_sum_jumpTerm (f : ℕ → Ω → E) (N : ℕ) (s : ℝ) (ω : Ω) :
    jumpNorm f N s ω = (∑ i ∈ range (N + 1), jumpTerm f ω i ^ s) ^ (1 / s) := by
  rw [sum_range_succ', jumpTerm_zero, jumpNorm_def, add_comm]
  simp only [jumpTerm_succ]

/-- The pointwise jump norm is the finite `ℓˢ` norm of the initial value and all
succeeding differences. No measurability or martingale assumption is needed. -/
theorem ofReal_norm_toLp_jumpDiff (f : ℕ → Ω → E) (N : ℕ) {s : ℝ} (hs : 0 < s)
    (ω : Ω) :
    ENNReal.ofReal ‖WithLp.toLp (.ofReal s) (fun i : Fin (N + 1) ↦ jumpDiff f i ω)‖ =
      jumpNorm f N s ω := by
  rw [PiLp.ofReal_norm_eq_sum (by rwa [ENNReal.toReal_ofReal hs.le]), ENNReal.toReal_ofReal hs.le,
    jumpNorm_eq_sum_jumpTerm, ← Fin.sum_univ_eq_sum_range]
  simp only [jumpTerm_eq_enorm_jumpDiff]

/-- The `s`-th power of the jump norm is the sum of the `s`-th powers of the norms of the initial
value and of the differences. -/
theorem jumpNorm_rpow (f : ℕ → Ω → E) (N : ℕ) {s : ℝ} (hs : s ≠ 0) (ω : Ω) :
    jumpNorm f N s ω ^ s = ‖f 0 ω‖ₑ ^ s + ∑ j ∈ range N, ‖f (j + 1) ω - f j ω‖ₑ ^ s := by
  rw [jumpNorm_def, one_div, ENNReal.rpow_inv_rpow hs]

/-- The square function of a path is the Euclidean norm of its initial value and its first `n`
increments. -/
theorem jumpNorm_two_eq_ofReal_sqrt (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    jumpNorm f n 2 ω =
      ENNReal.ofReal √(‖f 0 ω‖ ^ 2 + ∑ i : Fin n, ‖f (i + 1) ω - f i ω‖ ^ 2) := by
  rw [← ofReal_norm_toLp_jumpDiff f n two_pos ω, ENNReal.ofReal_ofNat, PiLp.norm_eq_of_L2,
    Fin.sum_univ_succ]
  simp [jumpDiff_zero, jumpDiff_succ]

/-- If every succeeding jump has norm at least `δ`, the jump norm is at least
`(N * δ ^ s) ^ (1 / s)`. The initial value can only increase this lower bound. -/
theorem rpow_le_jumpNorm_of_le_jumps (f : ℕ → Ω → E) (N : ℕ) {s : ℝ} (hs : 0 < s)
    {δ : ℝ≥0∞} (ω : Ω) (hδ : ∀ j < N, δ ≤ ‖f (j + 1) ω - f j ω‖ₑ) :
    ((N : ℝ≥0∞) * δ ^ s) ^ (1 / s) ≤ jumpNorm f N s ω := by
  rw [jumpNorm_def]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have hsum := (range N).card_nsmul_le_sum
    (fun j ↦ ‖f (j + 1) ω - f j ω‖ₑ ^ s) (δ ^ s)
    (fun j hj ↦ ENNReal.rpow_le_rpow (hδ j (mem_range.mp hj)) hs.le)
  refine le_trans ?_ le_add_self
  simpa only [card_range, nsmul_eq_mul] using hsum

/-- With exponent `1` the jump norm is the sum of the norms of the initial value and of the
differences. -/
@[simp]
theorem jumpNorm_one (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    jumpNorm f N 1 ω = ‖f 0 ω‖ₑ + ∑ j ∈ range N, ‖f (j + 1) ω - f j ω‖ₑ := by
  simp [jumpNorm_def]

/-- The jump norm of a sequence that does not move is the norm of its value. -/
@[simp]
theorem jumpNorm_const (g : Ω → E) (N : ℕ) {s : ℝ} (hs : 0 < s) (ω : Ω) :
    jumpNorm (fun _ ↦ g) N s ω = ‖g ω‖ₑ := by
  simp [jumpNorm_def, ENNReal.zero_rpow_of_pos hs, ← ENNReal.rpow_mul, hs.ne']

/-- By the triangle inequality, the norm of `f N` is at most the jump norm with exponent `1`. -/
theorem eNorm_le_jumpNorm_one (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    ‖f N ω‖ₑ ≤ jumpNorm f N 1 ω := by
  rw [jumpNorm_one]
  calc ‖f N ω‖ₑ = ‖f 0 ω + ∑ j ∈ range N, (f (j + 1) ω - f j ω)‖ₑ := by
        rw [sum_range_sub (fun j ↦ f j ω), add_sub_cancel]
    _ ≤ ‖f 0 ω‖ₑ + ∑ j ∈ range N, ‖f (j + 1) ω - f j ω‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))

/-- The jump norm is antitone in the exponent `s > 0`, like every `ℓˢ` norm. -/
theorem jumpNorm_le_jumpNorm_of_exponent_le (f : ℕ → Ω → E) (N : ℕ) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (ω : Ω) : jumpNorm f N t ω ≤ jumpNorm f N s ω := by
  simpa only [jumpNorm_eq_sum_jumpTerm] using
    ENNReal.rpow_sum_rpow_le (range (N + 1)) (jumpTerm f ω) hs hst

/-- The jump norm up to time `N` at `ω` depends only on the values at `ω` up to time `N`. -/
theorem jumpNorm_congr {f g : ℕ → Ω → E} {N : ℕ} {ω : Ω} (h : ∀ j ≤ N, f j ω = g j ω)
    (s : ℝ) : jumpNorm f N s ω = jumpNorm g N s ω := by
  simp only [jumpNorm_def]
  rw [h 0 (Nat.zero_le N), sum_congr rfl fun j hj ↦ by
    rw [h j (mem_range.1 hj).le, h (j + 1) (mem_range.1 hj)]]

/-- The jump norm of a sequence composed with a map is the composition of its jump norm. -/
theorem jumpNorm_comp {Ω' : Type*} (f : ℕ → Ω → E) (π : Ω' → Ω) (N : ℕ) (s : ℝ) :
    jumpNorm (fun j ↦ f j ∘ π) N s = jumpNorm f N s ∘ π :=
  (rfl)

/-- For every exponent `s ≥ 0`, the jump norm of the path restarted at time `m + 1` from its value
at time `m` is at most the jump norm of the whole path. -/
theorem jumpNorm_restart_le (f : ℕ → Ω → E) {s : ℝ} (hs : 0 ≤ s) {m n : ℕ} (hmn : m + 1 ≤ n)
    (ω : Ω) :
    jumpNorm (fun t ω ↦ f (m + 1 + t) ω - f m ω) (n - (m + 1)) s ω ≤ jumpNorm f n s ω := by
  rw [jumpNorm_eq_sum_jumpTerm, jumpNorm_eq_sum_jumpTerm]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hs)
  have hterm (t : ℕ) : jumpTerm (fun t ω ↦ f (m + 1 + t) ω - f m ω) ω t =
      jumpTerm f ω (m + 1 + t) := by
    cases t with
    | zero => simp only [jumpTerm_zero, add_zero, jumpTerm_succ]
    | succ t =>
      rw [jumpTerm_succ, sub_sub_sub_cancel_right, show m + 1 + (t + 1) = m + 1 + t + 1 by omega,
        jumpTerm_succ]
  simp_rw [hterm]
  have hIco := Finset.sum_Ico_eq_sum_range (fun i ↦ jumpTerm f ω i ^ s) (m + 1) (n + 1)
  rw [show n + 1 - (m + 1) = n - (m + 1) + 1 by omega] at hIco
  rw [← hIco]
  exact Finset.sum_le_sum_of_subset (fun i hi ↦ by simp at hi ⊢; omega)

/-- Composing a sequence with a linear isometry does not change its jump norm. -/
@[simp]
theorem _root_.LinearIsometry.jumpNorm_comp {R F : Type*} [Semiring R] [SeminormedAddCommGroup F]
    [Module R E] [Module R F] (e : E →ₗᵢ[R] F) (f : ℕ → Ω → E) (N : ℕ) (s : ℝ) :
    jumpNorm (fun j ω ↦ e (f j ω)) N s = jumpNorm f N s := by
  funext ω
  simp only [jumpNorm_def, ← map_sub, LinearIsometry.eNorm_map]

/-- If the first `N + 1` jump terms of `g` at `ω` are at most `c` times those of `f`, so is the
jump norm with a positive exponent: the `ℓˢ` norm is monotone and homogeneous. -/
theorem jumpNorm_le_mul_of_jumpTerm_le {F : Type*} [SeminormedAddCommGroup F] {f : ℕ → Ω → E}
    {g : ℕ → Ω → F} {N : ℕ} {s : ℝ} (hs : 0 < s) {c : ℝ≥0∞} {ω : Ω}
    (h : ∀ i ≤ N, jumpTerm g ω i ≤ c * jumpTerm f ω i) :
    jumpNorm g N s ω ≤ c * jumpNorm f N s ω := by
  simpa only [jumpNorm_eq_sum_jumpTerm, eLpNorm_count_fin_eq_sum_range _ _ hs, eNorm_eq_self]
    using eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (μ := Measure.count)
      (f := fun i : Fin (N + 1) ↦ jumpTerm g ω i) (g := fun i : Fin (N + 1) ↦ jumpTerm f ω i)
      (.ofReal s) .of_discrete (.of_forall fun i ↦ by
        simpa only [eNorm_eq_self] using h i (Nat.lt_succ_iff.1 i.isLt))

/-- Composing a sequence with a `c`-Lipschitz map `L` fixing `0` multiplies its jump norm with a
positive exponent by at most `c`. For a continuous linear map, `c` is the operator norm. -/
theorem _root_.LipschitzWith.jumpNorm_comp_le {F : Type*} [SeminormedAddCommGroup F] {L : E → F}
    {c : ℝ≥0} (hL : LipschitzWith c L) (h0 : L 0 = 0) (f : ℕ → Ω → E) (N : ℕ) {s : ℝ}
    (hs : 0 < s) (ω : Ω) :
    jumpNorm (fun j ω ↦ L (f j ω)) N s ω ≤ c * jumpNorm f N s ω :=
  jumpNorm_le_mul_of_jumpTerm_le hs fun i _ ↦ by
    cases i with
    | zero => simpa [h0, eDist_eq_eNorm_sub] using hL (f 0 ω) 0
    | succ j => simpa only [jumpTerm_succ, eDist_eq_eNorm_sub] using hL _ _

/-- If a map `L` fixing `0` is antilipschitz with constant `c`, that is,
`‖x - y‖ ≤ c ‖L x - L y‖`, then the jump norm with a positive exponent of a sequence is at most `c`
times that of its composition with `L`. -/
theorem _root_.AntilipschitzWith.jumpNorm_le_mul_jumpNorm_comp {F : Type*}
    [SeminormedAddCommGroup F] {L : E → F} {c : ℝ≥0} (hL : AntilipschitzWith c L) (h0 : L 0 = 0)
    (f : ℕ → Ω → E) (N : ℕ) {s : ℝ} (hs : 0 < s) (ω : Ω) :
    jumpNorm f N s ω ≤ c * jumpNorm (fun j ω ↦ L (f j ω)) N s ω :=
  jumpNorm_le_mul_of_jumpTerm_le hs fun i _ ↦ by
    cases i with
    | zero => simpa [h0, eDist_eq_eNorm_sub] using hL (f 0 ω) 0
    | succ j => simpa only [jumpTerm_succ, eDist_eq_eNorm_sub] using hL _ _

/-- **Minkowski's inequality** for the jump norm with exponent `s ≥ 1`. -/
theorem jumpNorm_add_le (f g : ℕ → Ω → E) (N : ℕ) {s : ℝ} (hs : 1 ≤ s) (ω : Ω) :
    jumpNorm (f + g) N s ω ≤ jumpNorm f N s ω + jumpNorm g N s ω := by
  have hle (i : ℕ) : jumpTerm (f + g) ω i ≤ jumpTerm f ω i + jumpTerm g ω i := by
    cases i with
    | zero =>
      simp only [jumpTerm_zero, Pi.add_apply]
      exact eNorm_add_le (f 0 ω) (g 0 ω)
    | succ j =>
      simp only [jumpTerm_succ, Pi.add_apply, add_sub_add_comm]
      exact eNorm_add_le _ _
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  simp only [jumpNorm_eq_sum_jumpTerm]
  calc (∑ i ∈ range (N + 1), jumpTerm (f + g) ω i ^ s) ^ (1 / s)
      ≤ (∑ i ∈ range (N + 1), (jumpTerm f ω i + jumpTerm g ω i) ^ s) ^ (1 / s) :=
        ENNReal.rpow_le_rpow (sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (hle i) hs0)
          (one_div_nonneg.2 hs0)
    _ ≤ _ := ENNReal.Lp_add_le _ _ _ hs

/-- The jump terms of a.e. strongly measurable functions are a.e. measurable. -/
theorem aemeasurable_jumpTerm [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → E}
    {i : ℕ} (hf : ∀ k ≤ i, AEStronglyMeasurable (f k) μ) : AEMeasurable (jumpTerm f · i) μ := by
  cases i with
  | zero => exact (hf 0 le_rfl).eNorm
  | succ j => exact ((hf (j + 1) le_rfl).sub (hf j (Nat.le_succ j))).eNorm

/-- The jump norm of a.e. strongly measurable functions is a.e. measurable. -/
theorem aemeasurable_jumpNorm [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → E} {N : ℕ}
    (hf : ∀ n ≤ N, AEStronglyMeasurable (f n) μ) (s : ℝ) : AEMeasurable (jumpNorm f N s) μ := by
  have hd (j : ℕ) (hj : j ∈ range N) :
      AEMeasurable (fun ω ↦ ‖f (j + 1) ω - f j ω‖ₑ ^ s) μ := by
    have hj := mem_range.1 hj
    exact (((hf (j + 1) hj).sub (hf j hj.le)).eNorm).pow_const s
  exact ((((hf 0 (Nat.zero_le N)).eNorm.pow_const s).add
    (Finset.aemeasurable_fun_sum _ hd))).pow_const _

/-- The `Lᵖ` norm of the jump norm is antitone in the exponent `s > 0`. -/
theorem eLpNorm_jumpNorm_le_of_exponent_le [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → E}
    {N : ℕ} (hf : ∀ n ≤ N, AEStronglyMeasurable (f n) μ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (p : ℝ≥0∞) : eLpNorm (jumpNorm f N t) p μ ≤ eLpNorm (jumpNorm f N s) p μ :=
  eLpNorm_mono_eNorm (aemeasurable_jumpNorm hf t).aestronglyMeasurable fun ω ↦
    jumpNorm_le_jumpNorm_of_exponent_le f N hs hst ω

/-- The maximal jump of `f : ℕ → Ω → E` up to time `N`: the pointwise `ℓ^∞` norm
`max (‖f 0‖, ‖f 1 - f 0‖, …, ‖f N - f (N - 1)‖)` of the initial value and the first `N`
differences: the `ℓ^∞` counterpart of `TauCeti.jumpNorm f N s`, used for martingale
cotype `∞`. -/
noncomputable def jumpMax (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (range (N + 1)).sup (jumpTerm f ω)

/-- Unfolding lemma for `TauCeti.jumpMax`. -/
theorem jumpMax_def (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    jumpMax f N ω = (range (N + 1)).sup (jumpTerm f ω) :=
  (rfl)

/-- The maximal jump up to time `N` is at most `c` if and only if each of the first `N + 1` jump
terms is. -/
theorem jumpMax_le_iff {f : ℕ → Ω → E} {N : ℕ} {ω : Ω} {c : ℝ≥0∞} :
    jumpMax f N ω ≤ c ↔ ∀ j ≤ N, jumpTerm f ω j ≤ c := by
  simp [jumpMax_def]

/-- Each jump term up to time `N` is at most the maximal jump up to time `N`. -/
theorem jumpTerm_le_jumpMax (f : ℕ → Ω → E) {j N : ℕ} (hj : j ≤ N) (ω : Ω) :
    jumpTerm f ω j ≤ jumpMax f N ω :=
  le_sup (f := jumpTerm f ω) (mem_range.2 (Nat.lt_succ_of_le hj))

/-- The maximal jump of a sequence that does not move is the norm of its value. -/
@[simp]
theorem jumpMax_const (g : Ω → E) (N : ℕ) (ω : Ω) : jumpMax (fun _ ↦ g) N ω = ‖g ω‖ₑ := by
  refine le_antisymm (jumpMax_le_iff.2 fun j _ ↦ ?_) ?_
  · cases j <;> simp
  · simpa using jumpTerm_le_jumpMax (fun _ ↦ g) (Nat.zero_le N) ω

/-- If the first `N + 1` values have norm at most `c` at `ω`, then the maximal jump up to time `N`
is at most `2 c`. -/
theorem jumpMax_le_two_mul {f : ℕ → Ω → E} {N : ℕ} {ω : Ω} {c : ℝ≥0∞}
    (h : ∀ j ≤ N, ‖f j ω‖ₑ ≤ c) : jumpMax f N ω ≤ 2 * c := by
  refine jumpMax_le_iff.2 fun j hj ↦ ?_
  cases j with
  | zero => simpa [two_mul] using (h 0 hj).trans le_add_self
  | succ j =>
    rw [jumpTerm_succ, two_mul]
    exact eNorm_sub_le.trans (add_le_add (h _ hj) (h _ (Nat.le_of_succ_le hj)))

/-- The maximal jump is at most the jump norm with any exponent `s > 0`, as the `ℓ^∞` norm is at
most every `ℓˢ` norm. -/
theorem jumpMax_le_jumpNorm (f : ℕ → Ω → E) (N : ℕ) {s : ℝ} (hs : 0 < s) (ω : Ω) :
    jumpMax f N ω ≤ jumpNorm f N s ω := by
  rw [jumpNorm_eq_sum_jumpTerm]
  refine Finset.sup_le fun j hj ↦ ?_
  calc jumpTerm f ω j = (jumpTerm f ω j ^ s) ^ (1 / s) := by
        rw [one_div, ENNReal.rpow_rpow_inv hs.ne']
    _ ≤ (∑ i ∈ range (N + 1), jumpTerm f ω i ^ s) ^ (1 / s) :=
        ENNReal.rpow_le_rpow
          (single_le_sum (f := fun i ↦ jumpTerm f ω i ^ s) (fun _ _ ↦ zero_le) hj) (by positivity)

/-- Integrability of a positive-exponent jump norm implies integrability of every earlier
level of an a.e. strongly measurable process. No martingale or filtration is needed. -/
theorem _root_.MeasureTheory.MemLp.of_jumpNorm [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → E} {N j : ℕ} {s : ℝ} {p : ℝ≥0∞}
    (hf : MemLp (jumpNorm f N s) p μ) (hs : 0 < s)
    (hm : ∀ k ≤ N, AEStronglyMeasurable (f k) μ) (hj : j ≤ N) : MemLp (f j) p μ := by
  induction j with
  | zero =>
    exact hf.mono'_eNorm (hm 0 (Nat.zero_le N)) (.of_forall fun ω ↦ by
      simpa only [jumpTerm_zero] using
        (jumpTerm_le_jumpMax f (Nat.zero_le N) ω).trans (jumpMax_le_jumpNorm f N hs ω))
  | succ j ih =>
    have hd : MemLp (f (j + 1) - f j) p μ :=
      hf.mono'_eNorm ((hm _ hj).sub (hm _ (Nat.le_of_succ_le hj))) (.of_forall fun ω ↦ by
        simpa only [jumpTerm_succ, Pi.sub_apply] using
          (jumpTerm_le_jumpMax f hj ω).trans (jumpMax_le_jumpNorm f N hs ω))
    simpa only [add_sub_cancel] using (ih (Nat.le_of_succ_le hj)).add hd

/-- The maximal jump of a.e. strongly measurable functions is a.e. measurable. -/
theorem aemeasurable_jumpMax [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → E} {N : ℕ}
    (hf : ∀ n ≤ N, AEStronglyMeasurable (f n) μ) : AEMeasurable (jumpMax f N) μ := by
  have h : jumpMax f N = (range (N + 1)).sup fun j ω ↦ jumpTerm f ω j := by
    funext ω
    rw [jumpMax_def, Finset.sup_apply]
  rw [h]
  refine Finset.sup_induction (p := fun g : Ω → ℝ≥0∞ ↦ AEMeasurable g μ) aemeasurable_const
    (fun _ ha _ hb ↦ ha.sup hb) fun j hj ↦ ?_
  have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
  cases j with
  | zero => exact (hf 0 hj).eNorm
  | succ j => exact ((hf _ hj).sub (hf _ (Nat.le_of_succ_le hj))).eNorm

/-- The `Lᵖ` norm of the maximal jump is at most that of the jump norm with any exponent
`s > 0`. -/
theorem eLpNorm_jumpMax_le_eLpNorm_jumpNorm [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → E} {N : ℕ} (hf : ∀ n ≤ N, AEStronglyMeasurable (f n) μ) {s : ℝ} (hs : 0 < s)
    (p : ℝ≥0∞) : eLpNorm (jumpMax f N) p μ ≤ eLpNorm (jumpNorm f N s) p μ :=
  eLpNorm_mono_eNorm (aemeasurable_jumpMax hf).aestronglyMeasurable fun ω ↦ by
    simpa only [eNorm_eq_self] using jumpMax_le_jumpNorm f N hs ω

/-- The `Lᵖ` norm of the maximal jump up to time `N` is at most twice that of the running maximum
of the norms up to time `N`. -/
theorem eLpNorm_jumpMax_le_two_mul_eLpNorm_biSup_eNorm [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → E} {N : ℕ} (hf : ∀ n ≤ N, AEStronglyMeasurable (f n) μ) (p : ℝ≥0∞) :
    eLpNorm (jumpMax f N) p μ ≤ 2 * eLpNorm (fun ω ↦ ⨆ j ≤ N, ‖f j ω‖ₑ) p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (aemeasurable_jumpMax hf).aestronglyMeasurable <|
    .of_forall fun ω ↦ by
      simpa only [eNorm_eq_self] using jumpMax_le_two_mul fun j hj ↦
        le_iSup₂ (f := fun j (_ : j ≤ N) ↦ ‖f j ω‖ₑ) j hj
/-- On a finite space with a finite measure, the `p`-th power of the `Lᵖ` norm of the jump norm
with exponent `p > 0` is the sum of the `p`-th moments of the initial value and of the
differences. -/
theorem eLpNorm_jumpNorm_rpow_of_finite {S : Type*} [Finite S] [MeasurableSpace S]
    {ν : Measure S} [IsFiniteMeasure ν] {G : ℕ → S → E}
    (hG : ∀ k, AEStronglyMeasurable (G k) ν) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    eLpNorm (jumpNorm G n p) (.ofReal p) ν ^ p = ENNReal.ofReal (∫ ω, ‖G 0 ω‖ ^ p ∂ν +
      ∑ s ∈ range n, ∫ ω, ‖G (s + 1) ω - G s ω‖ ^ p ∂ν) := by
  have hint {g : S → E} (hg : AEStronglyMeasurable g ν) :
      ENNReal.ofReal (∫ ω, ‖g ω‖ ^ p ∂ν) = ∫⁻ ω, ‖g ω‖ₑ ^ p ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal ⟨by fun_prop, .of_finite⟩
      (.of_forall fun ω ↦ by positivity)]
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  have hm {g : S → E} (hg : AEStronglyMeasurable g ν) : AEMeasurable (fun ω ↦ ‖g ω‖ₑ ^ p) ν :=
    by fun_prop
  rw [ENNReal.ofReal_add (integral_nonneg fun ω ↦ by positivity)
      (sum_nonneg fun s _ ↦ integral_nonneg fun ω ↦ by positivity),
    ENNReal.ofReal_sum_of_nonneg fun s _ ↦ integral_nonneg fun ω ↦ by positivity, hint (hG 0),
    sum_congr rfl fun s _ ↦ hint (g := fun ω ↦ G (s + 1) ω - G s ω) ((hG _).sub (hG _))]
  rw [← lintegral_finsetSum' _ fun s _ ↦
      hm (g := fun ω ↦ G (s + 1) ω - G s ω) ((hG _).sub (hG _)),
    ← lintegral_add_left' (hm (hG 0))]
  have hJ := eLpNorm_rpow_eq_lintegral (p := .ofReal p) (by simpa using hp) ENNReal.ofReal_ne_top
    (aemeasurable_jumpNorm (N := n) (fun k _ ↦ hG k) p) (μ := ν)
  rw [ENNReal.toReal_ofReal hp.le] at hJ
  rw [hJ]
  simp_rw [jumpNorm_rpow G n hp.ne']

/-- `X` has *martingale type* `t` with outer exponent `r` and constant `C`: for every martingale
`f` on a finite probability space and every `n`, `‖f n‖_{Lʳ} ≤ C ‖jumpNorm f n t‖_{Lʳ}`.

The exponents are meant to be positive and `X` complete. For `r ≤ 0` both sides are
`eLpNorm _ 0 _ = 0`, so the predicate holds trivially. For an incomplete `X`, `Martingale` uses
Mathlib's conditional expectation, which is `0` there off the measurable case, so the predicate
tests a different class of sequences, including some that are not genuine martingales and
excluding some that are, and is only a junk value. Theorems about it assume what they need. -/
def MartingaleTypeBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (t r : ℝ)
    (C : ℝ≥0) : Prop :=
  ∀ (S : Type) [Fintype S] [a : MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Filtration ℕ a) (f : ℕ → S → X), Martingale f F ν → ∀ n : ℕ,
    eLpNorm (f n) (.ofReal r) ν ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) ν

/-- `X` has *martingale cotype* `q` with outer exponent `r` and constant `C`: for every martingale
`f` on a finite probability space and every `n`, `‖jumpNorm f n q‖_{Lʳ} ≤ C ‖f n‖_{Lʳ}`.

The exponents are meant to be positive and `X` complete. For `r ≤ 0` both sides are
`eLpNorm _ 0 _ = 0`, so the predicate holds trivially. For an incomplete `X`, `Martingale` uses
Mathlib's conditional expectation, which is `0` there off the measurable case, so the predicate
tests a different class of sequences, including some that are not genuine martingales and
excluding some that are, and is only a junk value. Theorems about it assume what they need. -/
def MartingaleCotypeBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (q r : ℝ)
    (C : ℝ≥0) : Prop :=
  ∀ (S : Type) [Fintype S] [a : MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Filtration ℕ a) (f : ℕ → S → X), Martingale f F ν → ∀ n : ℕ,
    eLpNorm (jumpNorm f n q) (.ofReal r) ν ≤ C * eLpNorm (f n) (.ofReal r) ν

/-- Characterization of `TauCeti.MartingaleTypeBound` by its defining inequality. -/
theorem martingaleTypeBound_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {t r : ℝ}
    {C : ℝ≥0} : MartingaleTypeBound X t r C ↔
      ∀ (S : Type) [Fintype S] [a : MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
        (F : Filtration ℕ a) (f : ℕ → S → X), Martingale f F ν → ∀ n : ℕ,
        eLpNorm (f n) (.ofReal r) ν ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) ν :=
  Iff.rfl

/-- Characterization of `TauCeti.MartingaleCotypeBound` by its defining inequality. -/
theorem martingaleCotypeBound_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q r : ℝ}
    {C : ℝ≥0} : MartingaleCotypeBound X q r C ↔
      ∀ (S : Type) [Fintype S] [a : MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
        (F : Filtration ℕ a) (f : ℕ → S → X), Martingale f F ν → ∀ n : ℕ,
        eLpNorm (jumpNorm f n q) (.ofReal r) ν ≤ C * eLpNorm (f n) (.ofReal r) ν :=
  Iff.rfl

/-- A martingale type bound applied to a martingale on a finite probability space. -/
theorem MartingaleTypeBound.eLpNorm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t r : ℝ} {C : ℝ≥0} (h : MartingaleTypeBound X t r C) {S : Type} [Finite S]
    [a : MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {F : Filtration ℕ a}
    {f : ℕ → S → X} (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (f n) (.ofReal r) ν ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) ν :=
  have := Fintype.ofFinite S
  h S ν F f hf n

/-- A martingale cotype bound applied to a martingale on a finite probability space. -/
theorem MartingaleCotypeBound.eLpNorm_jumpNorm_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {q r : ℝ} {C : ℝ≥0} (h : MartingaleCotypeBound X q r C) {S : Type}
    [Finite S] [a : MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    {F : Filtration ℕ a} {f : ℕ → S → X} (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (jumpNorm f n q) (.ofReal r) ν ≤ C * eLpNorm (f n) (.ofReal r) ν :=
  have := Fintype.ofFinite S
  h S ν F f hf n

/-- Every normed space has martingale type `1` with constant `1`, for every outer exponent (for
`r ≤ 0` trivially). -/
theorem martingaleTypeBound_one (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℝ) :
    MartingaleTypeBound X 1 r 1 := by
  intro S _ _ ν _ F f hf n
  rw [ENNReal.coe_one, one_mul]
  exact eLpNorm_mono_eNorm (((hf.stronglyMeasurable n).mono (F.le n)).aestronglyMeasurable) fun ω ↦
    (eNorm_le_jumpNorm_one f n ω).trans_eq (eNorm_eq_self _).symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- If two processes are within `δ` of each other in `Lᵖ` up to time `N`, `1 ≤ p`, then their
jump norms with exponent `s ≥ 1` are within `(2N + 1) δ` of each other in `Lᵖ`. -/
theorem eLpNorm_jumpNorm_le_add [MeasurableSpace Ω] {μ : Measure Ω} {f g : ℕ → Ω → X} {N : ℕ}
    {s : ℝ} (hs : 1 ≤ s) {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ)
    (hg : ∀ j ≤ N, AEStronglyMeasurable (g j) μ) {δ : ℝ≥0∞}
    (hfg : ∀ j ≤ N, eLpNorm (f j - g j) p μ ≤ δ) :
    eLpNorm (jumpNorm f N s) p μ ≤ eLpNorm (jumpNorm g N s) p μ + (2 * N + 1) * δ := by
  set d := f - g
  have hd (j : ℕ) (hj : j ≤ N) : AEStronglyMeasurable (d j) μ := (hf j hj).sub (hg j hj)
  -- The jump norm of the difference is controlled through its jump norm with exponent `1`.
  have hd1 : eLpNorm (jumpNorm d N 1) p μ ≤ (2 * N + 1) * δ := by
    have hsum : jumpNorm d N 1 =
        (fun ω ↦ ‖d 0 ω‖ₑ) + ∑ j ∈ range N, fun ω ↦ ‖d (j + 1) ω - d j ω‖ₑ := by
      funext ω
      simp [Finset.sum_apply]
    have hstep (j : ℕ) (hj : j ∈ range N) :
        eLpNorm (fun ω ↦ ‖d (j + 1) ω - d j ω‖ₑ) p μ ≤ 2 * δ := by
      have hj := mem_range.1 hj
      rw [eLpNorm_eNorm (fun ω ↦ d (j + 1) ω - d j ω) ((hd _ hj).sub (hd _ hj.le)), two_mul]
      exact (eLpNorm_sub_le (f := d (j + 1)) (g := d j) hp).trans
        (add_le_add (hfg _ hj) (hfg _ hj.le))
    calc eLpNorm (jumpNorm d N 1) p μ
        ≤ eLpNorm (fun ω ↦ ‖d 0 ω‖ₑ) p μ +
            ∑ j ∈ range N, eLpNorm (fun ω ↦ ‖d (j + 1) ω - d j ω‖ₑ) p μ := by
          rw [hsum]
          exact (eLpNorm_add_le hp).trans (add_le_add le_rfl (eLpNorm_sum_le hp))
      _ ≤ δ + ∑ _j ∈ range N, 2 * δ := by
          rw [eLpNorm_eNorm _ (hd 0 (Nat.zero_le N))]
          exact add_le_add (hfg 0 (Nat.zero_le N)) (sum_le_sum hstep)
      _ = (2 * N + 1) * δ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          ring
  calc eLpNorm (jumpNorm f N s) p μ ≤ eLpNorm (jumpNorm g N s + jumpNorm d N s) p μ := by
        refine eLpNorm_mono_eNorm (aemeasurable_jumpNorm hf s).aestronglyMeasurable fun ω ↦ ?_
        simpa only [eNorm_eq_self, Pi.add_apply, d, add_sub_cancel] using
          jumpNorm_add_le g d N hs ω
    _ ≤ eLpNorm (jumpNorm g N s) p μ + eLpNorm (jumpNorm d N s) p μ := eLpNorm_add_le hp
    _ ≤ eLpNorm (jumpNorm g N s) p μ + (2 * N + 1) * δ := by
        gcongr
        exact (eLpNorm_jumpNorm_le_of_exponent_le hd one_pos hs p).trans hd1

/-- A martingale type bound holds for every smaller positive exponent and every larger
constant. -/
theorem MartingaleTypeBound.mono {t r : ℝ} {C : ℝ≥0} (h : MartingaleTypeBound X t r C) {s : ℝ}
    (hs : 0 < s) (hst : s ≤ t) {D : ℝ≥0} (hCD : C ≤ D) : MartingaleTypeBound X s r D := by
  intro S _ _ ν _ F f hf n
  exact (h S ν F f hf n).trans (mul_le_mul' (by exact_mod_cast hCD)
    (eLpNorm_jumpNorm_le_of_exponent_le
      (fun k _ ↦ ((hf.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable) hs hst _))

/-- A martingale cotype bound holds for every larger exponent and every larger constant. -/
theorem MartingaleCotypeBound.mono {q r : ℝ} {C : ℝ≥0} (h : MartingaleCotypeBound X q r C)
    (hq : 0 < q) {u : ℝ} (hqu : q ≤ u) {D : ℝ≥0} (hCD : C ≤ D) :
    MartingaleCotypeBound X u r D := by
  intro S _ _ ν _ F f hf n
  exact (eLpNorm_jumpNorm_le_of_exponent_le
    (fun k _ ↦ ((hf.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable) hq hqu _).trans
    ((h S ν F f hf n).trans (mul_le_mul' (by exact_mod_cast hCD) le_rfl))

section LinearIsometry

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Martingale type passes to subspaces.** If the Banach space `Y` has martingale type `t` with
outer exponent `r` and constant `C`, then so does every Banach space that embeds into `Y` by a
linear isometry. -/
theorem MartingaleTypeBound.of_linearIsometry [CompleteSpace X] [CompleteSpace Y] {t r : ℝ}
    {C : ℝ≥0} (h : MartingaleTypeBound Y t r C) (e : X →ₗᵢ[ℝ] Y) :
    MartingaleTypeBound X t r C := by
  intro S _ _ ν _ F f hf n
  have hef := h S ν F _ (e.toContinuousLinearMap.martingale_comp hf) n
  simpa only [LinearIsometry.coe_toContinuousLinearMap, e.jumpNorm_comp, e.eLpNorm_comp] using hef

/-- **Martingale cotype passes to subspaces.** If the Banach space `Y` has martingale cotype `q`
with outer exponent `r` and constant `C`, then so does every Banach space that embeds into `Y` by
a linear isometry. -/
theorem MartingaleCotypeBound.of_linearIsometry [CompleteSpace X] [CompleteSpace Y] {q r : ℝ}
    {C : ℝ≥0} (h : MartingaleCotypeBound Y q r C) (e : X →ₗᵢ[ℝ] Y) :
    MartingaleCotypeBound X q r C := by
  intro S _ _ ν _ F f hf n
  have hef := h S ν F _ (e.toContinuousLinearMap.martingale_comp hf) n
  simpa only [LinearIsometry.coe_toContinuousLinearMap, e.jumpNorm_comp, e.eLpNorm_comp] using hef

/-- Martingale type bounds are invariant under linear isometric equivalences of Banach spaces. -/
theorem _root_.LinearIsometryEquiv.martingaleTypeBound_iff [CompleteSpace X] (e : X ≃ₗᵢ[ℝ] Y)
    {t r : ℝ} {C : ℝ≥0} : MartingaleTypeBound X t r C ↔ MartingaleTypeBound Y t r C :=
  have : CompleteSpace Y :=
    (completeSpace_congr (e := e.toEquiv) e.isometry.isUniformEmbedding).1 ‹_›
  ⟨fun h ↦ h.of_linearIsometry e.symm.toLinearIsometry,
    fun h ↦ h.of_linearIsometry e.toLinearIsometry⟩

/-- Martingale cotype bounds are invariant under linear isometric equivalences of Banach
spaces. -/
theorem _root_.LinearIsometryEquiv.martingaleCotypeBound_iff [CompleteSpace X] (e : X ≃ₗᵢ[ℝ] Y)
    {q r : ℝ} {C : ℝ≥0} : MartingaleCotypeBound X q r C ↔ MartingaleCotypeBound Y q r C :=
  have : CompleteSpace Y :=
    (completeSpace_congr (e := e.toEquiv) e.isometry.isUniformEmbedding).1 ‹_›
  ⟨fun h ↦ h.of_linearIsometry e.symm.toLinearIsometry,
    fun h ↦ h.of_linearIsometry e.toLinearIsometry⟩

end LinearIsometry

section Antilipschitz

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Martingale type passes to isomorphic copies of subspaces.** Let `L : X →L[ℝ] Y` satisfy
`‖x‖ ≤ c ‖L x‖`. If the Banach space `Y` has martingale type `t > 0` with outer exponent `r` and
constant `C`, then `X` has martingale type `t` with outer exponent `r` and constant
`c C ‖L‖`. For a linear isometry the sharper `TauCeti.MartingaleTypeBound.of_linearIsometry`
keeps the constant `C`. -/
theorem MartingaleTypeBound.of_antilipschitz [CompleteSpace X] [CompleteSpace Y] {t r : ℝ}
    {C : ℝ≥0} (h : MartingaleTypeBound Y t r C) (ht : 0 < t) (L : X →L[ℝ] Y) {c : ℝ≥0}
    (hL : AntilipschitzWith c L) : MartingaleTypeBound X t r (c * C * ‖L‖₊) := by
  intro S _ _ ν _ F f hf n
  have hm (k : ℕ) : AEStronglyMeasurable (f k) ν :=
    ((hf.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable
  calc eLpNorm (f n) (.ofReal r) ν
      ≤ c * eLpNorm (fun ω ↦ L (f n ω)) (.ofReal r) ν :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (hm n) (.of_forall fun ω ↦ by
          simpa using hL (f n ω) 0) _
    _ ≤ c * (C * eLpNorm (jumpNorm (fun j ω ↦ L (f j ω)) n t) (.ofReal r) ν) := by
        gcongr
        exact h S ν F _ (L.martingale_comp hf) n
    _ ≤ c * (C * (‖L‖ₑ * eLpNorm (jumpNorm f n t) (.ofReal r) ν)) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
          (aemeasurable_jumpNorm (fun k _ ↦ L.continuous.comp_aestronglyMeasurable (hm k))
            t).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            simpa only [eNorm_eq_self, eNorm_eq_nnNorm] using
              L.lipschitzWith.jumpNorm_comp_le L.map_zero f n ht ω)
    _ = (c * C * ‖L‖₊ : ℝ≥0) * eLpNorm (jumpNorm f n t) (.ofReal r) ν := by
        simp only [ENNReal.coe_mul, eNorm_eq_nnNorm]
        ring

/-- **Martingale cotype passes to isomorphic copies of subspaces.** Let `L : X →L[ℝ] Y` satisfy
`‖x‖ ≤ c ‖L x‖`. If the Banach space `Y` has martingale cotype `q > 0` with outer exponent `r` and
constant `C`, then `X` has martingale cotype `q` with outer exponent `r` and constant
`c C ‖L‖`. For a linear isometry the sharper `TauCeti.MartingaleCotypeBound.of_linearIsometry`
keeps the constant `C`. -/
theorem MartingaleCotypeBound.of_antilipschitz [CompleteSpace X] [CompleteSpace Y] {q r : ℝ}
    {C : ℝ≥0} (h : MartingaleCotypeBound Y q r C) (hq : 0 < q) (L : X →L[ℝ] Y) {c : ℝ≥0}
    (hL : AntilipschitzWith c L) : MartingaleCotypeBound X q r (c * C * ‖L‖₊) := by
  intro S _ _ ν _ F f hf n
  have hm (k : ℕ) : AEStronglyMeasurable (f k) ν :=
    ((hf.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable
  calc eLpNorm (jumpNorm f n q) (.ofReal r) ν
      ≤ c * eLpNorm (jumpNorm (fun j ω ↦ L (f j ω)) n q) (.ofReal r) ν :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
          (aemeasurable_jumpNorm (fun k _ ↦ hm k) q).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            simpa only [eNorm_eq_self] using hL.jumpNorm_le_mul_jumpNorm_comp L.map_zero f n hq ω) _
    _ ≤ c * (C * eLpNorm (fun ω ↦ L (f n ω)) (.ofReal r) ν) := by
        gcongr
        exact h S ν F _ (L.martingale_comp hf) n
    _ ≤ c * (C * (‖L‖ₑ * eLpNorm (f n) (.ofReal r) ν)) := by
        gcongr
        exact L.eLpNorm_comp_le
    _ = (c * C * ‖L‖₊ : ℝ≥0) * eLpNorm (f n) (.ofReal r) ν := by
        simp only [ENNReal.coe_mul, eNorm_eq_nnNorm]
        ring

end Antilipschitz

/-- A martingale cotype bound with a positive inner exponent `q` gives the bound with the same
constant for the maximal jump: cotype `q` implies cotype `∞`. -/
theorem MartingaleCotypeBound.eLpNorm_jumpMax_le {q r : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound X q r C) (hq : 0 < q) {S : Type} [Finite S]
    [a : MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {F : Filtration ℕ a}
    {f : ℕ → S → X} (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (jumpMax f n) (.ofReal r) ν ≤ C * eLpNorm (f n) (.ofReal r) ν :=
  (eLpNorm_jumpMax_le_eLpNorm_jumpNorm
    (fun k _ ↦ ((hf.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable) hq _).trans
    (h.eLpNorm_jumpNorm_le hf n)

omit [NormedSpace ℝ X] in
/-- A type or cotype bound with positive inner exponent `s` and positive outer exponent `r`,
tested on the constant martingale with value `x` on the one-point probability space, compares
`‖x‖` with `C ‖x‖`; for a nonzero `x` this forces `1 ≤ C`. Both `one_le` proofs end here. -/
private theorem one_le_of_bound_const_unit [Nontrivial X] {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    {C : ℝ≥0} (h : ∀ x : X,
      eLpNorm (fun _ : Unit ↦ x) (.ofReal r) (Measure.dirac ()) ≤
          C * eLpNorm (jumpNorm (fun _ _ ↦ x) 0 s) (.ofReal r) (Measure.dirac ()) ∨
        eLpNorm (jumpNorm (fun _ _ ↦ x) 0 s) (.ofReal r) (Measure.dirac ()) ≤
          C * eLpNorm (fun _ : Unit ↦ x) (.ofReal r) (Measure.dirac ())) :
    1 ≤ C := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hr' : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hJ : jumpNorm (fun _ _ ↦ x) 0 s = fun _ : Unit ↦ ‖x‖ₑ :=
    funext fun ω ↦ jumpNorm_const (fun _ ↦ x) 0 hs ω
  have hb : ‖x‖ₑ ≤ C * ‖x‖ₑ := by
    simpa [hJ, eLpNorm_const _ hr' (NeZero.ne _), or_self] using h x
  exact_mod_cast ENNReal.one_le_of_le_mul_left (by simpa using hx) eNorm_ne_top hb

/-- A martingale type bound of a nontrivial space with positive inner exponent `t` and positive
outer exponent `r` has constant at least `1`, as the constant martingales show. -/
theorem MartingaleTypeBound.one_le [Nontrivial X] {t r : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound X t r C) (ht : 0 < t) (hr : 0 < r) : 1 ≤ C :=
  one_le_of_bound_const_unit ht hr fun x ↦
    .inl (h.eLpNorm_le (martingale_const (Filtration.const ℕ _ le_rfl) _ x) 0)

/-- A martingale cotype bound of a nontrivial space with positive inner exponent `q` and positive
outer exponent `r` has constant at least `1`, as the constant martingales show. -/
theorem MartingaleCotypeBound.one_le [Nontrivial X] {q r : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound X q r C) (hq : 0 < q) (hr : 0 < r) : 1 ≤ C :=
  one_le_of_bound_const_unit hq hr fun x ↦
    .inr (h.eLpNorm_jumpNorm_le (martingale_const (Filtration.const ℕ _ le_rfl) _ x) 0)

section Hilbert

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [CompleteSpace H]

include 𝕜 in
/-- **Parseval for martingales.** For a martingale with values in a Hilbert space over `𝕜`,
the `L²` norm of the jump norm with exponent `2` equals the `L²` norm of the terminal value. No
square integrability is assumed: the two norms are infinite together. -/
theorem _root_.MeasureTheory.Martingale.eLpNorm_jumpNorm_two [MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {f : ℕ → Ω → H}
    (hf : Martingale f ℱ μ) (n : ℕ) :
    eLpNorm (jumpNorm f n 2) 2 μ = eLpNorm (f n) 2 μ := by
  have hmeas {g : Ω → H} (hg : Integrable g μ) : AEMeasurable (fun ω ↦ ‖g ω‖ₑ ^ 2) μ :=
    hg.aestronglyMeasurable.eNorm.pow_const _
  have hdiff (j : ℕ) : Integrable (f (j + 1) - f j) μ :=
    (hf.integrable (j + 1)).sub (hf.integrable j)
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  calc eLpNorm (jumpNorm f n 2) 2 μ ^ 2
      = ∫⁻ ω, (‖f 0 ω‖ₑ ^ 2 + ∑ j ∈ range n, ‖f (j + 1) ω - f j ω‖ₑ ^ 2) ∂μ := by
        rw [eLpNorm_two_sq_eq_lintegral_sq
          (aemeasurable_jumpNorm (fun k _ ↦ (hf.integrable k).aestronglyMeasurable) 2)]
        simp_rw [← ENNReal.rpow_two, jumpNorm_rpow f n two_ne_zero]
    _ = ∫⁻ ω, ‖f 0 ω‖ₑ ^ 2 ∂μ + ∑ j ∈ range n, ∫⁻ ω, ‖f (j + 1) ω - f j ω‖ₑ ^ 2 ∂μ := by
        rw [lintegral_add_left' (hmeas (hf.integrable 0)),
          lintegral_finsetSum' (f := fun j ω ↦ ‖f (j + 1) ω - f j ω‖ₑ ^ 2) _
            fun j _ ↦ hmeas (hdiff j)]
    _ = eLpNorm (f 0) 2 μ ^ 2 + ∑ j ∈ range n, eLpNorm (f (j + 1) - f j) 2 μ ^ 2 := by
        rw [eLpNorm_two_sq_eq_lintegral (hf.integrable 0).aestronglyMeasurable]
        exact congrArg _ (sum_congr rfl fun j _ ↦
          (eLpNorm_two_sq_eq_lintegral (hdiff j).aestronglyMeasurable).symm)
    _ = eLpNorm (f n) 2 μ ^ 2 := (hf.eLpNorm_sq_eq_add_sum 𝕜 n).symm

variable (H) in
include 𝕜 in
/-- A Hilbert space over `𝕜` has martingale type `2` with outer exponent `2` and constant `1`. -/
theorem martingaleTypeBound_two : MartingaleTypeBound H 2 2 1 := fun _ _ _ _ _ _ _ hf n ↦ by
  rw [ENNReal.ofReal_ofNat, ENNReal.coe_one, one_mul, hf.eLpNorm_jumpNorm_two 𝕜 n]

variable (H) in
include 𝕜 in
/-- A Hilbert space over `𝕜` has martingale cotype `2` with outer exponent `2` and constant
`1`. -/
theorem martingaleCotypeBound_two : MartingaleCotypeBound H 2 2 1 := fun _ _ _ _ _ _ _ hf n ↦ by
  rw [ENNReal.ofReal_ofNat, ENNReal.coe_one, one_mul, hf.eLpNorm_jumpNorm_two 𝕜 n]

end Hilbert

end TauCeti
