/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Average

/-!
# Block averages of a process

The empirical mean of a process over a finite selection of coordinates, with its elementary
algebra and order bounds. Nothing here involves a measure or the real numbers specifically:
`blockAverage X k` is defined for any process `X : ι → Ω → E` valued in an additive commutative
monoid with a `ℚ≥0`-module structure, with `blockAverage_def`, `blockAverage_apply_eq_expect`,
`blockAverage_eq_sum`, `blockAverage_apply`, and `blockAverage_apply_of_forall_eq` giving its
expectation, scaled-sum, pointwise, and constant-block forms. The general squared-deviation
identity `TauCeti.average_sub_sq_eq_sum_sum` and product-of-averages identity
`Fintype.prod_expect` live in `TauCeti.Algebra.BigOperators.Finset.Average`;
`prod_blockAverage_eq_expect` specializes the latter to block averages of arbitrary lengths.

For `ℕ`-indexed processes, `prefixAverage X n` averages the first `n` coordinates and
`followingAverage X n` the `n` after them, with their defining and pointwise formulas.
`birkhoffAverage_eq_prefixAverage` identifies a Birkhoff average of an arbitrary self-map with a
prefix average of the iterated observable, which is how Mathlib's mean-ergodic theory reaches this
API; it holds over any division semiring acting on a `ℚ≥0`-module, since both sides are the same
normalised sum.

`fixedStart r` is the fixed-start window in *moving-selection* form — a family
`∀ n, Fin (n + 1) → ℕ` rather than a single block — which is the shape the `L²` convergence
theorems quantify over. It belongs here because it is a generic block selection with no disjointness
content; the disjoint windows those theorems also accept are `disjointWindow` in
`Process/DisjointWindow.lean`. `fixedStart_injective` gives injectivity at each length and
`fixedStart_eventually_injective` the eventual form the limit theorems take.

Measurability of these averages lives in `TauCeti.Probability.Process.BlockAverage.Measurable`,
and measurability with respect to future σ-algebras in `Process/BlockAverage/Tail.lean`.
Integrability and conditional expectations live in
`TauCeti.Probability.Process.BlockAverage.Measure`. Variance and covariance identities under
contractability live in `Exchangeability/L2/BlockAverages.lean` and
`Exchangeability/L2/LongTailAverages.lean`. Keeping the algebra separate lets averaging and
dynamical arguments use it without importing measure theory.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators

namespace TauCeti

namespace Probability

section BlockAverage

variable {ι Ω E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] {X : ι → Ω → E}

/-- The **block average** of a process `X` over a finite selection `k : Fin n → ι`:
the empirical mean `𝔼 i, X (k i)` of the block `(X (k i))ᵢ`. -/
def blockAverage (X : ι → Ω → E) {n : ℕ} (k : Fin n → ι) : Ω → E :=
  𝔼 i, X (k i)

/-- A block average is the finite expectation of the selected coordinates. -/
theorem blockAverage_def (X : ι → Ω → E) {n : ℕ} (k : Fin n → ι) :
    blockAverage X k = 𝔼 i, X (k i) := (rfl)

/-- Pointwise evaluation of a block average as a finite expectation. -/
theorem blockAverage_apply_eq_expect {n : ℕ} (k : Fin n → ι) (ω : Ω) :
    blockAverage X k ω = 𝔼 i, X (k i) ω := by
  simp [blockAverage, Finset.expect]

/-- A block average as a scaled finite sum over any division semiring acting on the codomain. -/
theorem blockAverage_eq_sum (R : Type*) [DivisionSemiring R] [Module R E]
    {n : ℕ} (k : Fin n → ι) :
    blockAverage X k = (n : R)⁻¹ • ∑ i, X (k i) := by
  rw [blockAverage, Finset.expect, Finset.card_univ, Fintype.card_fin]
  exact inv_natCast_smul_eq ℚ≥0 R n _

/-- **A block average of a constant block.** If every coordinate of a nonempty block takes the
value `c` at `ω`, then so does the block average: the normalisation `n⁻¹` cancels the `n` terms. -/
theorem blockAverage_apply_of_forall_eq {n : ℕ} (hn : 0 < n) {k : Fin n → ι} {ω : Ω} {c : E}
    (h : ∀ i, X (k i) ω = c) : blockAverage X k ω = c := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [blockAverage_apply_eq_expect, Finset.expect_congr rfl fun i _ => h i,
    Fintype.expect_const]

end BlockAverage

/-- **The pointwise formula for a block average**: at each `ω` it is the normalised finite sum
`n⁻¹ * ∑ i, X (k i) ω`. -/
@[simp]
theorem blockAverage_apply {ι Ω K : Type*} [DivisionSemiring K] [Module ℚ≥0 K]
    {X : ι → Ω → K} {n : ℕ} (k : Fin n → ι) (ω : Ω) :
    blockAverage X k ω = (n : K)⁻¹ * ∑ i, X (k i) ω := by
  rw [blockAverage_eq_sum K, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- **A product of block averages is an average of products.** Purely algebraic: the product of
sums distributes by `Fintype.prod_expect`. Each factor may have its own block length, and
disjointness of the selections plays no role here — it matters only for what the individual terms
mean. -/
theorem prod_blockAverage_eq_expect {α ι Ω E : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring E] [Module ℚ≥0 E] {n : α → ℕ} (Y : α → ι → Ω → E)
    (k : ∀ i, Fin (n i) → ι) (ω : Ω) :
    (∏ i, blockAverage (Y i) (k i) ω)
      = 𝔼 js : ∀ i, Fin (n i), ∏ i, Y i (k i (js i)) ω := by
  simp_rw [blockAverage_apply_eq_expect]
  exact Fintype.prod_expect fun i j => Y i (k i j) ω

/-! ### Prefix, following, and fixed-start selections -/

section Selections

variable {Ω E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]

/-- The average of the first `n` coordinates of a `ℕ`-indexed process. -/
def prefixAverage (X : ℕ → Ω → E) (n : ℕ) : Ω → E :=
  blockAverage X fun i : Fin n => i

/-- The average of the `n` coordinates immediately following the first `n` coordinates. -/
def followingAverage (X : ℕ → Ω → E) (n : ℕ) : Ω → E :=
  blockAverage X fun i : Fin n => n + i

/-- A prefix average is the block average over the selection `i ↦ i`. -/
theorem prefixAverage_def (X : ℕ → Ω → E) (n : ℕ) :
    prefixAverage X n = blockAverage X fun i : Fin n => (i : ℕ) := (rfl)

/-- A following-block average is the block average over the selection `i ↦ n + i`. -/
theorem followingAverage_def (X : ℕ → Ω → E) (n : ℕ) :
    followingAverage X n = blockAverage X fun i : Fin n => n + (i : ℕ) := (rfl)

end Selections

/-- **The pointwise formula for a prefix average.** -/
@[simp]
theorem prefixAverage_apply {Ω K : Type*} [DivisionSemiring K] [Module ℚ≥0 K]
    {X : ℕ → Ω → K} (n : ℕ) (ω : Ω) :
    prefixAverage X n ω = (n : K)⁻¹ * ∑ i : Fin n, X i ω := by
  simp [prefixAverage, blockAverage_apply]

/-- **The pointwise formula for a following-block average.** -/
@[simp]
theorem followingAverage_apply {Ω K : Type*} [DivisionSemiring K] [Module ℚ≥0 K]
    {X : ℕ → Ω → K} (n : ℕ) (ω : Ω) :
    followingAverage X n ω = (n : K)⁻¹ * ∑ i : Fin n, X (n + i) ω := by
  simp [followingAverage, blockAverage_apply]

/-- The **fixed-start selection**: the window of length `n + 1` beginning at `r`. -/
def fixedStart (r : ℕ) : ∀ n : ℕ, Fin (n + 1) → ℕ := fun _ j => r + (j : ℕ)

/-- Pointwise evaluation of the fixed-start selection. -/
@[simp]
theorem fixedStart_apply (r n : ℕ) (j : Fin (n + 1)) : fixedStart r n j = r + (j : ℕ) := (rfl)

/-- The fixed-start selection is injective at each length. -/
theorem fixedStart_injective (r n : ℕ) : Function.Injective (fixedStart r n) :=
  (add_right_injective r).comp Fin.val_injective

/-- The eventual form, as the moving-selection theorems take it. -/
theorem fixedStart_eventually_injective (r : ℕ) :
    ∀ᶠ n in atTop, Function.Injective (fixedStart r n) :=
  Eventually.of_forall (fixedStart_injective r)

/-- **A Birkhoff average is a prefix average of the iterated observable.** For any self-map `T` and
any observable `F`, `birkhoffAverage R T F n` is the prefix average of `i ↦ F ∘ T^[i]`.

Nothing about any particular dynamical system enters: both sides are the same normalised sum. This
is the bridge from Mathlib's mean-ergodic theory, which speaks of Birkhoff averages, to the
block-average API, which speaks of averages of a process over a selection of coordinates. -/
theorem birkhoffAverage_eq_prefixAverage {R β E : Type*} [DivisionSemiring R]
    [AddCommMonoid E] [Module R E] [Module ℚ≥0 E] (T : β → β) (F : β → E) (n : ℕ) :
    birkhoffAverage R T F n = prefixAverage (fun i (x : β) => F (T^[i] x)) n := by
  rw [prefixAverage_def, blockAverage_eq_sum R]
  funext x
  rw [Pi.smul_apply, Finset.sum_apply, birkhoffAverage, birkhoffSum, Finset.sum_range]

/-! ### Order bounds

Pointwise order bounds on the sampled coordinates pass to the block average. This is pure order
algebra — no measure and no norm is involved, so `‖·‖ ≤ C` forms are left to consumers with a
normed structure in scope. -/

section Order

variable {ι Ω E : Type*} [AddCommMonoid E] [Preorder E] [IsOrderedAddMonoid E]
  [Module ℚ≥0 E] [PosSMulMono ℚ≥0 E] {X : ι → Ω → E}

/-- A block average of nonnegative coordinates is nonnegative. Only the sampled coordinates at the
one point `ω` are constrained. -/
theorem blockAverage_nonneg {n : ℕ} {k : Fin n → ι} {ω : Ω}
    (hX : ∀ i, 0 ≤ X (k i) ω) : 0 ≤ blockAverage X k ω := by
  rw [blockAverage_apply_eq_expect, Finset.expect]
  exact smul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hX i)

/-- A nonempty block average of coordinates bounded above by `c` is at most `c`. Only the sampled
coordinates at the one point `ω` are constrained. -/
theorem blockAverage_le {n : ℕ} (hn : 0 < n) {k : Fin n → ι} {ω : Ω} {c : E}
    (hX : ∀ i, X (k i) ω ≤ c) : blockAverage X k ω ≤ c := by
  rw [blockAverage_apply_eq_expect, Finset.expect]
  have hle := smul_le_smul_of_nonneg_left (a := ((Finset.univ : Finset (Fin n)).card : ℚ≥0)⁻¹)
    (Finset.sum_le_card_nsmul Finset.univ _ c fun i _ => hX i) (by positivity)
  rwa [← Nat.cast_smul_eq_nsmul ℚ≥0, inv_smul_smul₀ (by simpa using hn.ne')] at hle

/-- A block average of coordinates bounded above by a nonnegative bound `c` is at most `c`,
including for the empty block. Only the sampled coordinates at the one point `ω` are
constrained. -/
theorem blockAverage_le_of_nonneg {n : ℕ} {k : Fin n → ι} {ω : Ω} {c : E}
    (hc : 0 ≤ c) (hX : ∀ i, X (k i) ω ≤ c) : blockAverage X k ω ≤ c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [blockAverage_apply_eq_expect] using hc
  · exact blockAverage_le hn hX

end Order

end Probability

end TauCeti
