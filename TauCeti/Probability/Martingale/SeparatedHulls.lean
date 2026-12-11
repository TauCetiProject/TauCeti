/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh
public import TauCeti.Probability.Process.BlockAverage.Dyadic

/-!
# Binary martingales from separated convex hulls

Successively bisect a block of `2 ^ N` vectors and average the vectors in each block.
Each explicit block average lies in the convex hull of its block. If the initial and
remaining finite convex hulls have separation `δ`, the resulting process has jump norm
at least `δ / 2` for each of its first `N` jumps, on every path.

`exists_paleyWalshProcess_norm_le_and_le_norm_sub_of_separated_hulls` supplies the initial
value and coefficients with pathwise bounds, without measure assumptions.
`exists_martingale_norm_le_and_le_norm_sub_of_separated_hulls` supplies a martingale with
norm bound `C` at times `0` through `N` and those jump bounds on independent fair bits.
Such bounded martingales with uniformly large jumps are the geometric obstruction used in
reflexivity arguments.
The construction uses real convex combinations, also for complex Banach spaces regarded
as real spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, the block-average martingale in the proof of reflexivity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

open Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private local instance blockAverageNNRatModule : Module ℚ≥0 E :=
  Module.compHom E (algebraMap ℚ≥0 ℝ)

private def blockAddress {n : ℕ} (e : Fin n → Bool) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn e).reverse).toNat

private theorem blockAddress_snoc {n : ℕ} (e : Fin n → Bool) (b : Bool) :
    blockAddress (Fin.snoc e b) = 2 * blockAddress e + b.toNat := by
  have h : (List.ofFn (Fin.snoc e b)).reverse = b :: (List.ofFn e).reverse := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.reverse_concat]
  have hbits : BitVec.ofBoolListLE (b :: (List.ofFn e).reverse) =
      (BitVec.ofBoolListLE (List.ofFn e).reverse).concat b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    cases i <;> simp only [BitVec.getLsbD_ofBoolListLE, BitVec.getLsbD_concat_zero,
      BitVec.getLsbD_concat_succ, List.getD_cons_zero, List.getD_cons_succ]
  -- Decode only after rewriting the list, whose length determines the bit-vector width.
  exact (congrArg (fun l : List Bool => (BitVec.ofBoolListLE l).toNat) h).trans
    (by simpa only [hbits, BitVec.toNat_concat, blockAddress] using
      congrArg (fun j => j + b.toNat) (Nat.mul_comm (blockAddress e) 2))

private theorem blockAddress_lt {n : ℕ} (e : Fin n → Bool) : blockAddress e < 2 ^ n := by
  simpa [blockAddress] using (BitVec.ofBoolListLE (List.ofFn e).reverse).isLt

private theorem blockAddress_zero (e : Fin 0 → Bool) : blockAddress e = 0 := by
  have := blockAddress_lt e
  omega

private def blockAmplitude (x : ℕ → E) (N n : ℕ) (e : Fin n → Bool) : E :=
  if n < N then (2 : ℝ)⁻¹ •
    (dyadicBlockAverage x (N - (n + 1)) (2 * blockAddress e + 1) -
      dyadicBlockAverage x (N - (n + 1)) (2 * blockAddress e)) else 0

private theorem blockProcess_eq {Ω : Type*} (r : ℕ → Ω → Bool) (x : ℕ → E)
    (N n : ℕ) (hn : n ≤ N) (ω : Ω) :
    paleyWalshProcess r (dyadicBlockAverage x N 0) (blockAmplitude x N) n ω =
      dyadicBlockAverage x (N - n) (blockAddress (bitPrefix r n ω)) := by
  induction n with
  | zero =>
    simp [blockAddress_zero]
  | succ n ih =>
    have hn' : n < N := by omega
    have hN : N - n = N - (n + 1) + 1 := by omega
    rw [Nat.cast_succ,
      paleyWalshProcess_natCast_add_one, ih (by omega), hN, dyadicBlockAverage_succ ℝ,
      bitPrefix_succ, blockAddress_snoc]
    simp only [blockAmplitude, hn', ↓reduceIte]
    cases r n ω <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, add_zero]
    · rw [← smul_neg, neg_sub, ← invOf_eq_inv, ← left_sub_midpoint (R := ℝ), add_sub_cancel]
    · rw [← invOf_eq_inv, ← right_sub_midpoint (R := ℝ), add_sub_cancel]

private theorem norm_blockProcess_sub {Ω : Type*} (r : ℕ → Ω → Bool) (x : ℕ → E)
    (N n : ℕ) (hn : n < N) (ω : Ω) :
    ‖paleyWalshProcess r (dyadicBlockAverage x N 0) (blockAmplitude x N) (n + 1) ω -
      paleyWalshProcess r (dyadicBlockAverage x N 0) (blockAmplitude x N) n ω‖ =
        ‖dyadicBlockAverage x (N - (n + 1)) (2 * blockAddress (bitPrefix r n ω)) -
          dyadicBlockAverage x (N - (n + 1)) (2 * blockAddress (bitPrefix r n ω) + 1)‖ / 2 := by
  rw [paleyWalshProcess_natCast_add_one, add_sub_cancel_left]
  cases r n ω <;>
    simp [blockAmplitude, hn, norm_smul, norm_sub_rev, div_eq_inv_mul]

private theorem blockEnd_le (N n k : ℕ) (hn : n ≤ N) (hk : k < 2 ^ n) :
    (k + 1) * 2 ^ (N - n) ≤ 2 ^ N := by
  calc
    (k + 1) * 2 ^ (N - n) ≤ 2 ^ n * 2 ^ (N - n) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
    _ = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le hn]

/-- Finite block averages give an initial value and Walsh coefficients with pointwise norm
bound `C` at times `0` through `N` and jump norm at least `δ / 2` for the first `N` jumps.
The coefficients vanish from `N` onward. No measure or independence is needed for these
pathwise bounds; in particular, the bits can be the coordinates of `Fin N → Bool`, extended
arbitrarily after time `N`. Only the first `2 ^ N` vectors are constrained. -/
theorem exists_paleyWalshProcess_norm_le_and_le_norm_sub_of_separated_hulls
    {Ω : Type*} {x : ℕ → E} {C δ : ℝ} (N : ℕ)
    (hx : ∀ i < 2 ^ N, ‖x i‖ ≤ C)
    (hsep : ∀ k, k + 1 < 2 ^ N → ∀ u ∈ convexHull ℝ (x '' Iic k),
      ∀ v ∈ convexHull ℝ (x '' Ioo k (2 ^ N)), δ ≤ ‖u - v‖) :
    ∃ (a : E) (v : (n : ℕ) → (Fin n → Bool) → E), (∀ n, N ≤ n → v n = 0) ∧
      ∀ r : ℕ → Ω → Bool,
        (∀ n ≤ N, ∀ ω, ‖paleyWalshProcess r a v n ω‖ ≤ C) ∧
        (∀ n < N, ∀ ω, δ / 2 ≤
          ‖paleyWalshProcess r a v (n + 1) ω - paleyWalshProcess r a v n ω‖) := by
  refine ⟨dyadicBlockAverage x N 0, blockAmplitude x N, ?_, fun r => ⟨?_, ?_⟩⟩
  · intro n hn
    funext e
    simp [blockAmplitude, not_lt.mpr hn]
  · intro n hn ω
    rw [blockProcess_eq r x N n hn ω]
    exact norm_dyadicBlockAverage_le _ _ fun i hi =>
      hx i (hi.2.trans_le (blockEnd_le N n _ hn (blockAddress_lt _)))
  · intro n hn ω
    let k := blockAddress (bitPrefix r n ω)
    let m := N - (n + 1)
    have hend : (2 * k + 2) * 2 ^ m ≤ 2 ^ N := by
      apply blockEnd_le N (n + 1) (2 * k + 1) (by omega)
      have := blockAddress_lt (bitPrefix r n ω)
      dsimp [k]
      rw [pow_succ]
      omega
    have h := le_norm_dyadicBlockAverage_sub (x := x) (δ := δ) m k (fun u hu v hv => by
      apply hsep ((2 * k + 1) * 2 ^ m - 1) ?_ u hu v
        (convexHull_mono (image_mono (Ioo_subset_Ioo_right hend)) hv)
      have : 0 < 2 ^ m := by positivity
      have hsplit : (2 * k + 2) * 2 ^ m = (2 * k + 1) * 2 ^ m + 2 ^ m := by ring
      have hc : 0 < (2 * k + 1) * 2 ^ m := by positivity
      omega)
    rw [norm_blockProcess_sub r x N n hn ω]
    exact div_le_div_of_nonneg_right h (by norm_num)

/-- A sequence bounded by `C` on its first `2 ^ N` vectors with separated initial and
remaining finite hulls gives a binary martingale. Its norm is at most `C` at times `0`
through `N`, and each of its first `N` jumps has norm at least `δ / 2`, everywhere. -/
theorem exists_martingale_norm_le_and_le_norm_sub_of_separated_hulls
    {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {r : ℕ → Ω → Bool}
    [CompleteSpace E] (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) {x : ℕ → E} {C δ : ℝ} (N : ℕ)
    (hx : ∀ i < 2 ^ N, ‖x i‖ ≤ C)
    (hsep : ∀ k, k + 1 < 2 ^ N → ∀ u ∈ convexHull ℝ (x '' Iic k),
      ∀ v ∈ convexHull ℝ (x '' Ioo k (2 ^ N)), δ ≤ ‖u - v‖) :
    ∃ f : ℤ → Ω → E, Martingale f (binaryFiltration hr) μ ∧
      (∀ n ≤ N, ∀ ω, ‖f n ω‖ ≤ C) ∧
      (∀ n < N, ∀ ω, δ / 2 ≤ ‖f (n + 1) ω - f n ω‖) := by
  obtain ⟨a, v, _, h⟩ :=
    exists_paleyWalshProcess_norm_le_and_le_norm_sub_of_separated_hulls N hx hsep
  exact ⟨paleyWalshProcess r a v, martingale_paleyWalshProcess hr hind hfair a v, h r⟩

end TauCeti
