/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.NumberTheory.Zsqrtd.PClose
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Kronecker
import TauCeti.NumberTheory.Zsqrtd.GaussianInt

/-!
# Ranks of complex matrices `P`-close to the identity

Two complex numbers are `P`-close (`TauCeti.IsPClose`) when they differ by a Gaussian integer
multiple of `2 ^ P` plus an error of norm at most `2⁻ᴾ`. This file bounds from below the rank of a
complex matrix `Z` of size `N` that is entrywise `P`-close to the identity, and deduces that the
identity matrix of a Kronecker power is not close to a sum of few Kronecker products of matrices of
small rank.

* *One matrix.* Write `1 - Z = 2 ^ P G + E` entrywise, with `G` Gaussian integral and the entries
  of `E` of norm at most `2⁻ᴾ`. For `P ≥ 1` the matrix `A = 1 - 2 ^ P G` over `ℤ[i]` is congruent to
  the identity modulo `2`, so `|det A| ≥ 1`, and `A = Z + E`. As `Z` has rank `r`, the determinant
  is at most `‖A‖ ^ r ‖E‖ ^ (N - r)` in the `ℓ²` operator norm, and an entrywise bound `B` on `Z`
  gives `‖A‖ ≤ N (B + 1)` and `‖E‖ ≤ N 2⁻ᴾ`. Taking logarithms,
  `(N - r) (P - log₂ N) ≤ r log₂ (N (B + 1))`
  (`Matrix.card_sub_rank_mul_le_rank_mul_of_isPClose_one`).
* *Kronecker words.* Let `z a`, for `a` in a finite alphabet `Λ`, be square matrices of size `N₁`
  with ranks at most `2 ^ ρ a`. A word `f : Fin k → Λ` gives the Kronecker product
  `z (f 0) ⊗ ⋯ ⊗ z (f (k - 1))`, of size `N₁ ^ k`. If `|Λ| ≤ 2 ^ η` with `η < γ` and `P > log₂ N₁`,
  then for all large `k` the identity matrix of size `N₁ ^ k` is not `(P k)`-close to the sum of
  any set of words whose letters satisfy `∑ l, ρ (f l) ≤ (log₂ N₁ - γ) k`
  (`Matrix.eventually_not_exists_finset_sum_le_and_isPClose_one_sum_kroneckerPi`). The sum has
  rank at most `N₁ ^ k 2 ^ ((η - γ) k)`, a vanishing fraction of `N₁ ^ k`, while its entries grow
  only exponentially in `k`, so the bound for one matrix fails for large `k`.

The second statement is the rank argument behind the absence of block discounts for wire systems
on two sites. A wire system whose wires all join two sites at distance `ℓ` is, as a matrix between
these sites, an identity matrix, and the upper price of a matrix between two such sites is `ℓ`
times `log₂` of its rank. Reading `N₁` as the size of a block of tensor factors, `ρ` as the prices
of the letters divided by `ℓ`, `γ` as the discount per block divided by `ℓ`, `η` as `log₂` of the
size of the alphabet and `P` as the precision per block, the statement says that the letters of a
fixed alphabet, priced by `ℓ log₂` of their ranks, cannot approximate the powers of the identity
more cheaply than the identity itself, beyond what the size of the alphabet pays for.

## Main results

* `Matrix.card_sub_rank_mul_le_rank_mul_of_isPClose_one`: if `Z` has entries of norm at most `B`
  and is entrywise `P`-close to the identity, then
  `(N - rank Z) (P - log₂ N) ≤ rank Z log₂ (N (B + 1))`.
* `Matrix.eventually_not_exists_finset_sum_le_and_isPClose_one_sum_kroneckerPi`: for all large
  `k`, the identity matrix of size `N₁ ^ k` is not `(P k)`-close to a sum of cheap Kronecker words
  in a fixed alphabet.

## References

* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, in the repository
  [openai/math](https://github.com/openai/math); not peer reviewed. The rank argument is the block
  form of the matrix case of Theorem 2.1, p. 6.
-/

public section

open Filter TauCeti
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Unit determinants near the identity.** If a complex matrix `Z` is entrywise `P`-close to the
identity with `P ≥ 1`, then some matrix `E` with entries of norm at most `2⁻ᴾ` makes the
determinant of `Z + E` of norm at least `1`. -/
theorem exists_norm_apply_le_and_one_le_norm_det_add_of_isPClose_one {P : ℕ} (hP : P ≠ 0)
    {Z : Matrix n n ℂ} (h : ∀ i j, IsPClose P ((1 : Matrix n n ℂ) i j) (Z i j)) :
    ∃ E : Matrix n n ℂ, (∀ i j, ‖E i j‖ ≤ ((2 : ℝ) ^ P)⁻¹) ∧ 1 ≤ ‖(Z + E).det‖ := by
  choose g e hge he using fun i j => isPClose_iff.1 (h i j)
  set A : Matrix n n GaussianInt := 1 - (2 ^ P : GaussianInt) • of g
  have hdet : 1 ≤ ‖(A.det : ℂ)‖ := by
    refine GaussianInt.one_le_norm_toComplex_det_of_dvd_sub_one (m := 2)
      (fun h2 => by simpa [Zsqrtd.norm_def] using Zsqrtd.norm_eq_one_iff.2 h2) fun i j => ?_
    simpa [A] using (dvd_mul_of_dvd_left (dvd_pow_self 2 hP) (g i j)).neg_right
  -- Over `ℂ`, `A = Z + e`.
  have hA : GaussianInt.toComplex.mapMatrix A = Z + of e := by
    ext i j
    have := hge i j
    have h2 : GaussianInt.toComplex 2 = 2 := map_ofNat _ 2
    rcases eq_or_ne i j with rfl | hij
    · simp [A, h2] at this ⊢
      linear_combination this
    · simp [A, h2, one_apply_ne hij] at this ⊢
      linear_combination this
  refine ⟨of e, fun i j => he i j, ?_⟩
  rwa [← hA, ← GaussianInt.toComplex.map_det]

/-- **The rank of a matrix close to the identity.** If a complex matrix `Z` of size `N` has
entries of norm at most `B` and is entrywise `P`-close to the identity, then
`(N - rank Z) (P - log₂ N) ≤ rank Z log₂ (N (B + 1))`. For `P > log₂ N` this bounds the rank of `Z`
from below. -/
theorem card_sub_rank_mul_le_rank_mul_of_isPClose_one {P : ℕ} {Z : Matrix n n ℂ} {B : ℝ}
    (hZ : ∀ i j, ‖Z i j‖ ≤ B) (h : ∀ i j, IsPClose P ((1 : Matrix n n ℂ) i j) (Z i j)) :
    ((Fintype.card n : ℝ) - Z.rank) * (P - Real.logb 2 (Fintype.card n)) ≤
      Z.rank * Real.logb 2 (Fintype.card n * (B + 1)) := by
  set N := Fintype.card n
  have hrN : Z.rank ≤ N := Z.rank_le_card_height
  have hr : (Z.rank : ℝ) ≤ N := by exact_mod_cast hrN
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have hN : N = 0 := Fintype.card_eq_zero
    have hr0 : Z.rank = 0 := by omega
    simp [hN, hr0]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hZ i₀ i₀)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hlogN : 0 ≤ Real.logb 2 N := Real.logb_nonneg one_lt_two hN
  have hNB : 1 ≤ (N : ℝ) * (B + 1) := by nlinarith
  have hlogNB : 0 ≤ Real.logb 2 (N * (B + 1)) := Real.logb_nonneg one_lt_two hNB
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · -- `0`-closeness says nothing, and then the left side is not positive.
    rw [Nat.cast_zero, zero_sub]
    nlinarith
  -- With `A = Z + E` of unit determinant: `‖A‖ ≤ N (B + 1)` and `‖E‖ ≤ N 2⁻ᴾ`, and then the
  -- determinant bound near the matrix `Z` of rank `r`.
  obtain ⟨E, hE, hdet⟩ := exists_norm_apply_le_and_one_le_norm_det_add_of_isPClose_one hP.ne' h
  have h2P : ((2 : ℝ) ^ P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hnormA : ‖Z + E‖ ≤ N * (B + 1) :=
    l2_opNorm_le_card_mul_of_norm_apply_le fun i j =>
      (norm_add_le _ _).trans (add_le_add (hZ i j) ((hE i j).trans h2P))
  have hnormE : ‖Z + E - Z‖ ≤ N * ((2 : ℝ) ^ P)⁻¹ := by
    rw [add_sub_cancel_left]
    exact l2_opNorm_le_card_mul_of_norm_apply_le hE
  have hbound : 1 ≤ ((N : ℝ) * (B + 1)) ^ Z.rank * ((N : ℝ) * ((2 : ℝ) ^ P)⁻¹) ^ (N - Z.rank) :=
    (hdet.trans (norm_det_le_l2_opNorm_pow_mul_l2_opNorm_sub_pow (Z + E) Z le_rfl hrN)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnormA _)
        (pow_le_pow_left₀ (norm_nonneg _) hnormE _) (by positivity) (by positivity))
  -- Take `log₂`.
  have hlog := Real.logb_nonneg one_lt_two hbound
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_mul (x := (N : ℝ)) (y := ((2 : ℝ) ^ P)⁻¹) (by positivity) (by positivity),
    Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_sub hrN] at hlog
  nlinarith

section KroneckerWords

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] {z : Λ → Matrix ι ι ℂ}
  {ρ : Λ → ℝ} {η γ : ℝ} {P k : ℕ}

omit [DecidableEq ι] in
/-- A sum of Kronecker words in the letters `z a`, of ranks at most `2 ^ ρ a`, over a set of
words with `∑ l, ρ (f l) ≤ (log₂ N₁ - γ) k` has rank at most `N₁ ^ k 2 ^ ((η - γ) k)` when the
alphabet has at most `2 ^ η` letters. -/
private theorem rank_sum_kroneckerPi_le [Nonempty ι] (hρ : ∀ a, ((z a).rank : ℝ) ≤ 2 ^ ρ a)
    (hΛ : (Fintype.card Λ : ℝ) ≤ 2 ^ η) (F : Finset (Fin k → Λ))
    (hF : ∀ f ∈ F, ∑ l, ρ (f l) ≤ (Real.logb 2 (Fintype.card ι) - γ) * k) :
    ((∑ f ∈ F, kroneckerPi fun l => z (f l)).rank : ℝ) ≤
      (Fintype.card ι : ℝ) ^ k * 2 ^ ((η - γ) * k) := by
  have hrank : (∑ f ∈ F, kroneckerPi fun l => z (f l)).rank ≤
      ∑ f ∈ F, ∏ l, (z (f l)).rank :=
    (Finset.le_sum_of_subadditive (fun A : Matrix (Fin k → ι) (Fin k → ι) ℂ => A.rank)
      (by simp) (fun A B => rank_add_le A B) F _).trans
      (Finset.sum_le_sum fun f _ => rank_kroneckerPi_le _)
  -- Each word has rank at most `2 ^ ((log₂ N₁ - γ) k)`, and there are at most `2 ^ (η k)` words.
  have hword (f : Fin k → Λ) (hf : f ∈ F) :
      ((∏ l, (z (f l)).rank : ℕ) : ℝ) ≤ 2 ^ ((Real.logb 2 (Fintype.card ι) - γ) * k) := by
    push_cast
    calc ∏ l, ((z (f l)).rank : ℝ) ≤ ∏ l, (2 : ℝ) ^ ρ (f l) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun l _ => hρ _
      _ = 2 ^ ∑ l, ρ (f l) := (Real.rpow_sum_of_pos two_pos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (hF f hf)
  have hcard : (F.card : ℝ) ≤ 2 ^ (η * k) := by
    calc (F.card : ℝ) ≤ Fintype.card (Fin k → Λ) := by exact_mod_cast F.card_le_univ
      _ = (Fintype.card Λ : ℝ) ^ k := by simp
      _ ≤ (2 ^ η) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hΛ k
      _ = 2 ^ (η * k) := (Real.rpow_mul_natCast zero_le_two η k).symm
  calc ((∑ f ∈ F, kroneckerPi fun l => z (f l)).rank : ℝ)
      ≤ ∑ f ∈ F, ((∏ l, (z (f l)).rank : ℕ) : ℝ) := by exact_mod_cast hrank
    _ ≤ F.card * 2 ^ ((Real.logb 2 (Fintype.card ι) - γ) * k) := by
      simpa using Finset.sum_le_sum hword
    _ ≤ 2 ^ (η * k) * 2 ^ ((Real.logb 2 (Fintype.card ι) - γ) * k) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Fintype.card ι : ℝ) ^ k * 2 ^ ((η - γ) * k) := by
      rw [← Real.rpow_add two_pos, show η * k + (Real.logb 2 (Fintype.card ι) - γ) * k =
        Real.logb 2 (Fintype.card ι) * k + (η - γ) * k by ring, Real.rpow_add two_pos,
        Real.rpow_mul_natCast zero_le_two, Real.rpow_logb two_pos one_lt_two.ne'
          (by exact_mod_cast Fintype.card_pos)]

/-- The estimate at one length `k`: if the identity matrix of size `N₁ ^ k` is `(P k)`-close
to a sum of cheap Kronecker words, then `c ≤ 2 ^ ((η - γ) k) (c + log₂ (N₁ (|Λ| M + 1)))` for
`c = P - log₂ N₁` and an entrywise bound `M` on the letters. -/
private theorem sub_logb_le_two_rpow_mul [Nonempty ι] (hρ : ∀ a, ((z a).rank : ℝ) ≤ 2 ^ ρ a)
    (hΛ : (Fintype.card Λ : ℝ) ≤ 2 ^ η) (hP : Real.logb 2 (Fintype.card ι) < P) {M : ℝ}
    (hM : ∀ a x y, ‖z a x y‖ ≤ M) (F : Finset (Fin k → Λ))
    (hF : ∀ f ∈ F, ∑ l, ρ (f l) ≤ (Real.logb 2 (Fintype.card ι) - γ) * k)
    (hclose : ∀ i j, IsPClose (P * k) ((1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) i j)
      ((∑ f ∈ F, kroneckerPi fun l => z (f l)) i j)) :
    P - Real.logb 2 (Fintype.card ι) ≤ 2 ^ ((η - γ) * k) * (P - Real.logb 2 (Fintype.card ι) +
      Real.logb 2 (Fintype.card ι * (Fintype.card Λ * M + 1))) := by
  set N₁ := Fintype.card ι
  set Z := ∑ f ∈ F, kroneckerPi fun l => z (f l)
  set c := P - Real.logb 2 N₁
  set D := Real.logb 2 (N₁ * (Fintype.card Λ * M + 1))
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  have hN₁ : (1 : ℝ) ≤ N₁ := by exact_mod_cast Fintype.card_pos (α := ι)
  have hc : 0 < c := sub_pos.2 hP
  have hΛM : 0 ≤ (Fintype.card Λ : ℝ) * M := by
    rcases isEmpty_or_nonempty Λ with hΛ | ⟨⟨a⟩⟩
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hM a x₀ x₀))
  have hD : 0 ≤ D := Real.logb_nonneg one_lt_two (one_le_mul_of_one_le_of_one_le hN₁
    (le_add_of_nonneg_left hΛM))
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hD
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  -- The entries of `Z` are at most `(|Λ| M) ^ k`.
  have hZ (i j : Fin k → ι) : ‖Z i j‖ ≤ (Fintype.card Λ * M) ^ k := by
    calc ‖Z i j‖ ≤ ∑ f ∈ F, ‖(kroneckerPi fun l => z (f l)) i j‖ := by
          simpa [Z] using norm_sum_le F fun f => (kroneckerPi fun l => z (f l)) i j
      _ ≤ ∑ f : Fin k → Λ, ‖(kroneckerPi fun l => z (f l)) i j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg F.subset_univ fun _ _ _ => norm_nonneg _
      _ = ∏ l, ∑ a, ‖z a (i l) (j l)‖ := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
          simp only [kroneckerPi_apply, norm_prod]
      _ ≤ ∏ _l : Fin k, (Fintype.card Λ * M) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            fun l _ => (Finset.sum_le_sum fun a _ => hM a (i l) (j l)).trans_eq (by simp)
      _ = (Fintype.card Λ * M) ^ k := by simp
  -- The bound for one matrix, with `N = N₁ ^ k`, divided by `k`.
  have h := card_sub_rank_mul_le_rank_mul_of_isPClose_one hZ hclose
  have hcardk : (Fintype.card (Fin k → ι) : ℝ) = (N₁ : ℝ) ^ k := by simp [N₁]
  have hlogB : Real.logb 2 ((N₁ : ℝ) ^ k * ((Fintype.card Λ * M) ^ k + 1)) ≤ k * D := by
    rw [← Real.logb_pow]
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    rw [mul_pow (N₁ : ℝ)]
    exact mul_le_mul_of_nonneg_left (by
      simpa using pow_add_pow_le hΛM zero_le_one hk)
      (by positivity)
  rw [hcardk, Real.logb_pow] at h
  have hr := rank_sum_kroneckerPi_le hρ hΛ F hF
  have hr0 : (0 : ℝ) ≤ Z.rank := Nat.cast_nonneg _
  have hNk : (0 : ℝ) < (N₁ : ℝ) ^ k := by positivity
  -- `k (N₁ ^ k - r) c ≤ k r D`, so `N₁ ^ k c ≤ r (c + D) ≤ N₁ ^ k 2 ^ ((η - γ) k) (c + D)`.
  have h' : ((N₁ : ℝ) ^ k - Z.rank) * c ≤ Z.rank * D := by
    have := h.trans (mul_le_mul_of_nonneg_left hlogB hr0)
    rw [Nat.cast_mul, show (P : ℝ) * k - k * Real.logb 2 N₁ = k * c by ring] at this
    nlinarith
  have h'' : (N₁ : ℝ) ^ k * c ≤ (N₁ : ℝ) ^ k * (2 ^ ((η - γ) * k) * (c + D)) := by
    nlinarith [mul_le_mul_of_nonneg_right hr (add_nonneg hc.le hD)]
  exact le_of_mul_le_mul_left h'' hNk

/-- **No discount for the identity by Kronecker words.** Let `z a`, for `a` in a finite alphabet
`Λ` with at most `2 ^ η` letters, be square complex matrices of size `N₁ ≥ 1` with ranks at most
`2 ^ ρ a`, and let `η < γ` and `P > log₂ N₁`. Then for all large `k`, the identity matrix of size
`N₁ ^ k` is not entrywise `(P k)`-close to `∑ f ∈ F, z (f 0) ⊗ ⋯ ⊗ z (f (k - 1))` for any set `F`
of words `f : Fin k → Λ` with `∑ l, ρ (f l) ≤ (log₂ N₁ - γ) k`. -/
theorem eventually_not_exists_finset_sum_le_and_isPClose_one_sum_kroneckerPi [Nonempty ι]
    (hρ : ∀ a, ((z a).rank : ℝ) ≤ 2 ^ ρ a) (hΛ : (Fintype.card Λ : ℝ) ≤ 2 ^ η) (hηγ : η < γ)
    (hP : Real.logb 2 (Fintype.card ι) < P) :
    ∀ᶠ k in atTop, ¬∃ F : Finset (Fin k → Λ),
      (∀ f ∈ F, ∑ l, ρ (f l) ≤ (Real.logb 2 (Fintype.card ι) - γ) * k) ∧
      ∀ i j, IsPClose (P * k) ((1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) i j)
        ((∑ f ∈ F, kroneckerPi fun l => z (f l)) i j) := by
  set M := ∑ t : Λ × ι × ι, ‖z t.1 t.2.1 t.2.2‖
  have hM (a : Λ) (x y : ι) : ‖z a x y‖ ≤ M :=
    Finset.single_le_sum (f := fun t : Λ × ι × ι => ‖z t.1 t.2.1 t.2.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (a, x, y))
  set c := P - Real.logb 2 (Fintype.card ι)
  set D := Real.logb 2 (Fintype.card ι * (Fintype.card Λ * M + 1))
  -- `2 ^ ((η - γ) k) (c + D)` tends to `0 < c`.
  have hq : (2 : ℝ) ^ (η - γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hlim : Tendsto (fun k : ℕ => (2 : ℝ) ^ ((η - γ) * k) * (c + D)) atTop (nhds 0) := by
    simpa [Real.rpow_mul_natCast zero_le_two] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).mul_const (c + D)
  filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.2 hP))] with k hk
  rintro ⟨F, hF, hclose⟩
  exact (sub_logb_le_two_rpow_mul hρ hΛ hP hM F hF hclose).not_gt hk

end KroneckerWords

end Matrix
