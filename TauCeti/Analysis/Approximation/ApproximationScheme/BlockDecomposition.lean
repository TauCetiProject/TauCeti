/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Approximation.QuasiENorm.Series
import TauCeti.Analysis.MeanInequalities.DiscreteHardy
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Block decompositions

Let `A` be an approximation scheme for a quasi-norm `N` on `X`. A *block decomposition* of `f : X`
is a sequence of blocks `g k ∈ A.level (2 ^ k)` whose partial sums converge to `f`, that is
`N (f - ∑ k < n, g k) → 0` (`TauCeti.ApproximationScheme.IsBlockDecomposition`). For a smoothness
`s > 0` and an exponent `0 < q ≤ ∞`, the approximation space `A^s_q` consists of the `f` with a
block decomposition for which `(2^{ks} N (g k))_k` lies in `ℓ_q`, and the infimum of
`‖(2^{ks} N (g k))_k‖_{ℓ_q}` over all block decompositions of `f`
(`TauCeti.ApproximationScheme.approxNormBlock`) is a quasi-norm equivalent to the approximation
quasi-norm.

Neither completeness of `N` nor a `ρ`-triangle inequality is assumed. The constants depend only on
`s`, `q` and a bound for the quasi-triangle constant of `N`.

For the bound of the approximation quasi-norm by blocks, `∑ k < n, g k` has level `2 ^ n`, so
`E_{2^n}(f) ≤ N (∑ k ≥ n, g k)`, which the quasi-triangle inequality for series
(`TauCeti.QuasiENorm.le_mul_rpow_tsum_of_tendsto`) and the discrete Hardy inequality for tails
(`TauCeti.exists_eLpNorm_two_rpow_mul_rpow_tsum_le`) control. Conversely, the differences of
near-best approximants of `f` at consecutive dyadic levels are the blocks of a decomposition.

## Main definitions

* `TauCeti.ApproximationScheme.IsBlockDecomposition`: block decompositions.
* `TauCeti.ApproximationScheme.approxNormBlock`: the infimum of `‖(2^{ks} N (g k))_k‖_{ℓ_q}` over
  the block decompositions of `f`.
* `TauCeti.ApproximationScheme.approxQuasiENormBlock`: this infimum, as a `TauCeti.QuasiENorm`.

## Main results

* `TauCeti.ApproximationScheme.mem_approxSpace_iff_exists_isBlockDecomposition`: for `s > 0` and
  `q ≠ 0`, membership in `A^s_q` in terms of block decompositions.
* `TauCeti.ApproximationScheme.exists_approxNorm_le_mul_approxNormBlock` and
  `TauCeti.ApproximationScheme.exists_approxNormBlock_le_mul_approxNorm`: the equivalence of the two
  quasi-norms.

## References

* R. A. DeVore and V. A. Popov, *Interpolation of Besov spaces*, Trans. Amer. Math. Soc. 305
  (1988), 397–414, Theorem 5.1 and Corollary 5.3.
* A. Pietsch, *Approximation spaces*, J. Approx. Theory 32 (1981), 115–134.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Topology
open scoped ENNReal NNReal

namespace TauCeti

namespace ApproximationScheme

section QuasiENorm

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}

/-! ### Block decompositions -/

/-- A **block decomposition** of `f` for the approximation scheme `A` is a sequence of blocks
`g k ∈ A.level (2 ^ k)` whose partial sums converge to `f` for the quasi-norm `N`. -/
structure IsBlockDecomposition (A : ApproximationScheme N) (f : X) (g : ℕ → X) : Prop where
  /-- The `k`-th block is an approximant of level `2 ^ k`. -/
  mem_level (k : ℕ) : g k ∈ A.level (2 ^ k)
  /-- The partial sums of the blocks converge to `f`. -/
  tendsto : Tendsto (fun n ↦ N (f - ∑ k ∈ Finset.range n, g k)) atTop (𝓝 0)

namespace IsBlockDecomposition

variable {A : ApproximationScheme N} {f f' : X} {g g' : ℕ → X}

variable (A) in
/-- The zero blocks decompose `0`. -/
protected theorem zero : A.IsBlockDecomposition 0 0 where
  mem_level k := A.zero_mem_level (2 ^ k)
  tendsto := by simp

/-- Multiplying the blocks of `f` by a scalar `c` decomposes `c • f`. -/
theorem const_smul (h : A.IsBlockDecomposition f g) (c : 𝕜) :
    A.IsBlockDecomposition (c • f) (c • g) where
  mem_level k := A.smul_mem c (h.mem_level k)
  tendsto := by
    simpa [← Finset.smul_sum, ← smul_sub] using
      ENNReal.Tendsto.const_mul h.tendsto (.inr (eNorm_ne_top (x := c)))

/-- The sums of the blocks of `f` and `f'`, moved up by one level, decompose `f + f'`. -/
theorem add (h : A.IsBlockDecomposition f g) (h' : A.IsBlockDecomposition f' g') :
    A.IsBlockDecomposition (f + f') fun k ↦ Nat.casesOn k 0 fun k ↦ g k + g' k where
  mem_level
    | 0 => A.zero_mem_level _
    | k + 1 => by simpa [pow_succ, mul_two] using A.add_mem (h.mem_level k) (h'.mem_level k)
  tendsto := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have hlim := ENNReal.Tendsto.const_mul (h.tendsto.add h'.tendsto)
      (.inr (ENNReal.coe_ne_top (r := N.K)))
    simp only [add_zero, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hsum : ∑ k ∈ Finset.range (n + 1), (Nat.casesOn k 0 fun k ↦ g k + g' k : X) =
        ∑ k ∈ Finset.range n, g k + ∑ k ∈ Finset.range n, g' k :=
      (Finset.sum_range_succ' _ n).trans ((add_zero _).trans Finset.sum_add_distrib)
    rw [hsum, add_sub_add_comm]
    exact N.add_le _ _

/-- The sum of the first `n` blocks is an approximant of level `2 ^ n`. -/
theorem sum_mem_level (h : A.IsBlockDecomposition f g) (n : ℕ) :
    ∑ k ∈ Finset.range n, g k ∈ A.level (2 ^ n) := by
  induction n with
  | zero => simpa using A.zero_mem_level 1
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, mul_two]
    exact A.add_mem ih (h.mem_level n)

/-- The blocks from the `n`-th on have the sum `f - ∑ k < n, g k`. -/
theorem tendsto_tail (h : A.IsBlockDecomposition f g) (n : ℕ) :
    Tendsto (fun m ↦ N (f - ∑ k ∈ Finset.range n, g k - ∑ i ∈ Finset.range m, g (n + i)))
      atTop (𝓝 0) :=
  ((tendsto_add_atTop_iff_nat n).2 h.tendsto).congr fun m ↦ by
    rw [sub_sub, ← Finset.sum_range_add, add_comm m]

/-- The error of best approximation of `f` at level `2 ^ n` is controlled by the blocks from the
`n`-th on: `E_{2^n}(f) ≤ 4 ^ ρ⁻¹ (∑ i, N (g (n + i)) ^ ρ) ^ (1 / ρ)` when the quasi-triangle
constant of `N` is at most `2 ^ (ρ⁻¹ - 1)`. -/
theorem approxError_le (h : A.IsBlockDecomposition f g) {ρ : ℝ}
    (hK : (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1)) (n : ℕ) :
    A.approxError (2 ^ n) f ≤ 4 ^ ρ⁻¹ * (∑' i, N (g (n + i)) ^ ρ) ^ (1 / ρ) :=
  (approxError_le_of_mem (h.sum_mem_level n)).trans
    (QuasiENorm.le_mul_rpow_tsum_of_tendsto hK (h.tendsto_tail n))

end IsBlockDecomposition

/-! ### The block quasi-norm -/

variable (A : ApproximationScheme N)

/-- The **block quasi-norm** of `f`: the infimum of `‖(2^{ks} N (g k))_{k ≥ 0}‖_{ℓ_q}` over the
block decompositions `g` of `f`. It is `∞` when `f` has no block decomposition. -/
def approxNormBlock (s : ℝ) (q : ℝ≥0∞) (f : X) : ℝ≥0∞ :=
  ⨅ (g : ℕ → X) (_ : A.IsBlockDecomposition f g),
    eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * N (g k)) q count

theorem approxNormBlock_def (s : ℝ) (q : ℝ≥0∞) (f : X) :
    A.approxNormBlock s q f = ⨅ (g : ℕ → X) (_ : A.IsBlockDecomposition f g),
      eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * N (g k)) q count :=
  (rfl)

variable {A} {s : ℝ} {q r : ℝ≥0∞} {f : X} {g : ℕ → X}

/-- Every block decomposition bounds the block quasi-norm. -/
theorem IsBlockDecomposition.approxNormBlock_le (h : A.IsBlockDecomposition f g) (s : ℝ)
    (q : ℝ≥0∞) : A.approxNormBlock s q f ≤
      eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * N (g k)) q count :=
  iInf₂_le g h

theorem le_approxNormBlock_iff : r ≤ A.approxNormBlock s q f ↔ ∀ g, A.IsBlockDecomposition f g →
    r ≤ eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * N (g k)) q count :=
  le_iInf₂_iff

/-- A block quasi-norm below `r` is witnessed by a block decomposition. -/
theorem approxNormBlock_lt_iff : A.approxNormBlock s q f < r ↔ ∃ g, A.IsBlockDecomposition f g ∧
    eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * N (g k)) q count < r := by
  simp only [approxNormBlock, iInf_lt_iff, exists_prop]

variable (A) (s q)

@[simp]
theorem approxNormBlock_zero_right : A.approxNormBlock s q 0 = 0 :=
  nonpos_iff_eq_zero.1 <| by
    simpa using (IsBlockDecomposition.zero A).approxNormBlock_le s q

private theorem approxNormBlock_smul_le (c : 𝕜) (f : X) :
    A.approxNormBlock s q (c • f) ≤ ‖c‖ₑ * A.approxNormBlock s q f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  simp only [approxNormBlock_def A s q f, ENNReal.mul_iInf_of_ne (eNorm_ne_zero.2 hc) eNorm_ne_top]
  refine le_iInf₂ fun g hg ↦ ((hg.const_smul c).approxNormBlock_le s q).trans_eq ?_
  simp only [Pi.smul_apply, N.map_smul_eq_mul, mul_left_comm _ ‖c‖ₑ]
  exact eLpNorm_const_mul_ennreal .of_discrete

/-- Homogeneity of the block quasi-norm. -/
@[simp]
theorem approxNormBlock_smul (c : 𝕜) (f : X) :
    A.approxNormBlock s q (c • f) = ‖c‖ₑ * A.approxNormBlock s q f := by
  refine le_antisymm (A.approxNormBlock_smul_le s q c f) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc ‖c‖ₑ * A.approxNormBlock s q f = ‖c‖ₑ * A.approxNormBlock s q (c⁻¹ • c • f) := by
        rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * A.approxNormBlock s q (c • f)) := by
        gcongr
        exact A.approxNormBlock_smul_le s q c⁻¹ (c • f)
    _ = A.approxNormBlock s q (c • f) := by
        rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

@[simp]
theorem approxNormBlock_neg (f : X) : A.approxNormBlock s q (-f) = A.approxNormBlock s q f := by
  simpa using A.approxNormBlock_smul s q (-1 : 𝕜) f

/-- **The quasi-triangle inequality for the block quasi-norm**, with the constant `L² 2^s K`, where
`K` is the quasi-triangle constant of `N` and `L = ENNReal.LpAddConst q` is that of `ℓ_q`. -/
theorem approxNormBlock_add_le (f f' : X) : A.approxNormBlock s q (f + f') ≤
    ENNReal.LpAddConst q ^ 2 * 2 ^ s * N.K *
      (A.approxNormBlock s q f + A.approxNormBlock s q f') := by
  set L := ENNReal.LpAddConst q
  set w : (ℕ → X) → ℕ → ℝ≥0∞ := fun g k ↦ 2 ^ (s * k) * N (g k) with hw
  have hL : L ≠ ∞ := (ENNReal.LpAddConst_lt_top q).ne
  have hL0 : L ≠ 0 := ENNReal.LpAddConst_ne_zero q
  have hK : (N.K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 N.K_pos.ne'
  simp only [approxNormBlock_def A s q f, approxNormBlock_def A s q f', ENNReal.iInf_add,
    ENNReal.add_iInf, ENNReal.mul_iInf_of_ne (a := L ^ 2 * 2 ^ s * N.K) (by simp [hL0, hK])
      (by finiteness)]
  refine le_iInf₂ fun g' hg' ↦ le_iInf₂ fun g hg ↦
    ((hg.add hg').approxNormBlock_le s q).trans ?_
  refine (eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ _ q).trans ?_
  have hstep (k : ℕ) : (2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) * N (g k + g' k) ≤
      2 ^ s * N.K * (w g + w g') k := by
    have hpow : (2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) = 2 ^ s * 2 ^ (s * k) := by
      simp only [ENNReal.rpow_mul_natCast, pow_succ']
    rw [hpow]
    grw [N.add_le (g k) (g' k)]
    simp only [hw, Pi.add_apply]
    exact le_of_eq (by ring)
  calc L * (‖(2 : ℝ≥0∞) ^ (s * (0 : ℕ)) * N 0‖ₑ +
        eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) * N (g k + g' k)) q count)
      ≤ L * (0 + eLpNorm (fun k ↦ 2 ^ s * N.K * (w g + w g') k) q count) := by
        gcongr
        · simp
        · exact eLpNorm_mono_eNorm .of_discrete hstep
    _ = L * (2 ^ s * N.K * eLpNorm (w g + w g') q count) := by
        rw [zero_add, eLpNorm_const_mul_ennreal .of_discrete]
    _ ≤ L * (2 ^ s * N.K * (L * (eLpNorm (w g) q count + eLpNorm (w g') q count))) := by
        gcongr
        exact eLpNorm_add_le' q
    _ = L ^ 2 * 2 ^ s * N.K * (eLpNorm (w g) q count + eLpNorm (w g') q count) := by ring

/-- The block quasi-norm `TauCeti.ApproximationScheme.approxNormBlock`, as a quasi-norm on `X`. -/
def approxQuasiENormBlock : QuasiENorm 𝕜 X where
  toFun := A.approxNormBlock s q
  map_smul' := A.approxNormBlock_smul s q
  exists_add_le' := by
    have hL : ENNReal.LpAddConst q ≠ ∞ := (ENNReal.LpAddConst_lt_top q).ne
    refine ⟨(ENNReal.LpAddConst q ^ 2 * 2 ^ s * N.K).toNNReal, fun f f' ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (by finiteness)]
    exact A.approxNormBlock_add_le s q f f'

@[simp]
theorem approxQuasiENormBlock_apply (f : X) :
    A.approxQuasiENormBlock s q f = A.approxNormBlock s q f :=
  (rfl)

/-! ### Comparison with the approximation quasi-norm -/

variable {s q}

variable {A} in
/-- The dyadic approximation quasi-norm is controlled by the weighted `ℓ_q` quasi-norm of the tails
`(∑ j, N (g (k + j)) ^ ρ) ^ (1 / ρ)` of a block decomposition `g`. -/
private theorem IsBlockDecomposition.approxNormDyadic_le_eLpNorm_tail
    (hg : A.IsBlockDecomposition f g) {ρ : ℝ} (hK : (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1)) (s : ℝ)
    (hq : q ≠ 0) : A.approxNormDyadic s q f ≤ 2 * 4 ^ ρ⁻¹ * eLpNorm (fun k : ℕ ↦
      (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * (∑' j, N (g (k + j)) ^ ρ) ^ (1 / ρ)) q count := by
  set T : ℕ → ℝ≥0∞ := fun k ↦ 2 ^ ((k : ℝ) * s) * (∑' j, N (g (k + j)) ^ ρ) ^ (1 / ρ) with hT
  have hNf : N f ≤ 4 ^ ρ⁻¹ * eLpNorm T q count := by
    calc N f ≤ 4 ^ ρ⁻¹ * T 0 := by
          simpa [hT] using QuasiENorm.le_mul_rpow_tsum_of_tendsto hK hg.tendsto
      _ ≤ 4 ^ ρ⁻¹ * eLpNorm T q count := by
          gcongr
          simpa using eNorm_le_eLpNorm_count T 0 hq
  have herr : eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) q count ≤
      4 ^ ρ⁻¹ * eLpNorm T q count := by
    rw [← eLpNorm_const_mul_ennreal .of_discrete]
    refine eLpNorm_mono_eNorm .of_discrete fun k ↦ ?_
    simp only [eNorm_eq_self, hT]
    grw [hg.approxError_le hK k]
    rw [mul_left_comm, mul_comm s]
  grw [approxNormDyadic_def, hNf, herr]
  exact le_of_eq (by ring)

/-- **The approximation quasi-norm is bounded by the block quasi-norm.** For `s > 0`, every exponent
`q` and every `κ` there is a constant `C`, depending only on `s`, `q` and `κ`, such that
`A.approxNorm s q f ≤ C * A.approxNormBlock s q f` for every quasi-norm `N` with quasi-triangle
constant at most `κ` on every space `X`, every approximation scheme `A` for `N` and every `f`. -/
theorem exists_approxNorm_le_mul_approxNormBlock (hs : 0 < s) (q : ℝ≥0∞) (κ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (_ : N.K ≤ κ) (A : ApproximationScheme N) (f : X),
      A.approxNorm s q f ≤ C * A.approxNormBlock s q f := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, fun _ A f ↦ by simp⟩
  -- an exponent `ρ` for which every such `N` is equivalent to a `ρ`-norm
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt κ one_lt_two
  set ρ : ℝ := ((m : ℝ) + 1)⁻¹ with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨C₁, hC₁⟩ := exists_approxNorm_le_mul_approxNormDyadic s q
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_two_rpow_mul_rpow_tsum_le hs hρ q
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D : ℝ≥0∞) = 4 ^ ρ⁻¹ :=
    ⟨_, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))⟩
  refine ⟨C₁ * (2 * D * C₂) + 1, fun {_ _} _ _ _ {N} hN A f ↦ ?_⟩
  have hK : (N.K : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1) := by
    rw [hρdef, inv_inv, add_sub_cancel_right, ENNReal.rpow_natCast]
    exact_mod_cast hN.trans hm.le
  rw [approxNormBlock_def, ENNReal.mul_iInf_of_ne (by simp) ENNReal.coe_ne_top]
  simp only [ENNReal.mul_iInf_of_ne (a := ((C₁ * (2 * D * C₂) + 1 : ℝ≥0) : ℝ≥0∞)) (by simp)
    ENNReal.coe_ne_top]
  refine le_iInf₂ fun g hg ↦ ?_
  calc A.approxNorm s q f
      ≤ C₁ * (2 * 4 ^ ρ⁻¹ * (C₂ *
          eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ ((k : ℝ) * s) * N (g k)) q count)) := by
        grw [hC₁ A f, hg.approxNormDyadic_le_eLpNorm_tail hK s hq, hC₂ fun k ↦ N (g k)]
    _ = (C₁ * (2 * D * C₂) : ℝ≥0) *
          eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * N (g k)) q count := by
        simp only [mul_comm s, ← hD]
        push_cast
        ring
    _ ≤ _ := by
        gcongr
        exact le_self_add

/-- The blocks obtained from approximants `b k` of level `2 ^ k`: the block of index `k + 2` is
`b (k + 1) - b k`, the block of index `1` is `b 0`, and the block of index `0` vanishes. -/
private def dyadicBlocks (b : ℕ → X) : ℕ → X
  | 0 => 0
  | 1 => b 0
  | k + 2 => b (k + 1) - b k

private theorem sum_dyadicBlocks (b : ℕ → X) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), dyadicBlocks b k = b n := by
  induction n with
  | zero => simp [Finset.sum_range_succ, dyadicBlocks]
  | succ n ih => rw [Finset.sum_range_succ, ih, dyadicBlocks, add_sub_cancel]

variable {A} in
private theorem isBlockDecomposition_dyadicBlocks {b : ℕ → X} (hb : ∀ k, b k ∈ A.level (2 ^ k))
    (hf : Tendsto (fun n ↦ N (f - b n)) atTop (𝓝 0)) :
    A.IsBlockDecomposition f (dyadicBlocks b) where
  mem_level
    | 0 => A.zero_mem_level _
    | 1 => A.monotone_level (by simp) (hb 0)
    | k + 2 => by
      have hneg : -b k ∈ A.level (2 ^ k) := by simpa using A.smul_mem (-1) (hb k)
      rw [dyadicBlocks, sub_eq_add_neg]
      refine A.monotone_level ?_ (A.add_mem (hb (k + 1)) hneg)
      rw [pow_succ, pow_succ]
      omega
  tendsto := (tendsto_add_atTop_iff_nat 2).1 <| by simpa only [sum_dyadicBlocks] using hf

/-- If `N (f - b k) ≤ e k` for an antitone sequence `e`, then the blocks obtained from `b` satisfy
the weighted estimate with the weighted errors `2^{ks} e k`. -/
private theorem eLpNorm_dyadicBlocks_le (s : ℝ) (q : ℝ≥0∞) {b : ℕ → X} {e : ℕ → ℝ≥0∞}
    (he : Antitone e) (hb : ∀ k, N (f - b k) ≤ e k) :
    eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * N (dyadicBlocks b k)) q count ≤
      ENNReal.LpAddConst q ^ 2 * N.K * (2 ^ s * (N f + e 0) +
        2 * 2 ^ (2 * s) * eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * e k) q count) := by
  set L := ENNReal.LpAddConst q
  set W : ℕ → ℝ≥0∞ := fun k ↦ 2 ^ (s * k) * N (dyadicBlocks b k) with hW
  have h0 : W 0 = 0 := by simp [hW, dyadicBlocks]
  have h1 : W 1 ≤ 2 ^ s * (N.K * (N f + e 0)) := by
    have h := N.add_le f (-(f - b 0))
    rw [N.map_neg_eq_map, ← sub_eq_add_neg, sub_sub_cancel] at h
    simp only [hW, dyadicBlocks, Nat.cast_one, mul_one]
    grw [h, hb 0]
  have h2 (k : ℕ) : W (k + 2) ≤ 2 * 2 ^ (2 * s) * N.K * (2 ^ (s * k) * e k) := by
    have hpow : (2 : ℝ≥0∞) ^ (s * (k + 2 : ℕ)) = 2 ^ (2 * s) * 2 ^ (s * k) := by
      rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
      push_cast
      ring_nf
    have h := N.add_le (f - b k) (-(f - b (k + 1)))
    rw [N.map_neg_eq_map, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at h
    simp only [hW, dyadicBlocks, hpow]
    grw [h, hb k, hb (k + 1), he k.le_succ]
    exact le_of_eq (by ring)
  calc eLpNorm W q count
      ≤ L * (‖W 0‖ₑ + L * (‖W 1‖ₑ + eLpNorm (fun k ↦ W (k + 2)) q count)) := by
        grw [eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ W q,
          eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ (fun k ↦ W (k + 1)) q]
    _ ≤ L * (0 + L * (2 ^ s * (N.K * (N f + e 0)) + 2 * 2 ^ (2 * s) * N.K *
          eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * e k) q count)) := by
        rw [← eLpNorm_const_mul_ennreal .of_discrete, h0, eNorm_zero, eNorm_eq_self]
        gcongr
        exact eLpNorm_mono_eNorm .of_discrete h2
    _ = _ := by ring

/-- The errors `E_{2^k}(f) + M 2^{-k(s + 1)}` of near-best approximants of `f`, where `M` is the
dyadic approximation quasi-norm of `f`. The second summand makes them attainable also when
`E_{2^k}(f) = 0`, and its weighted `ℓ_q` quasi-norm is a multiple of `M`. -/
private def nearError (s : ℝ) (q : ℝ≥0∞) (f : X) (k : ℕ) : ℝ≥0∞ :=
  A.approxError (2 ^ k) f + A.approxNormDyadic s q f * ((2 : ℝ≥0∞) ^ (-(s + 1))) ^ k

private theorem two_rpow_neg_add_one_lt_one (hs : 0 < s) : (2 : ℝ≥0∞) ^ (-(s + 1)) < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg ENNReal.one_lt_two (by linarith)

private theorem nearError_antitone (hs : 0 < s) (q : ℝ≥0∞) (f : X) :
    Antitone (A.nearError s q f) := fun _ _ hij ↦
  add_le_add (A.approxError_antitone f (Nat.pow_le_pow_right two_pos hij))
    (mul_le_mul_right (pow_le_pow_of_le_one zero_le (two_rpow_neg_add_one_lt_one hs).le hij) _)

variable {A} in
private theorem tendsto_nearError (hs : 0 < s) (hq : q ≠ 0) (hM : A.approxNormDyadic s q f ≠ ∞) :
    Tendsto (A.nearError s q f) atTop (𝓝 0) := by
  have h₁ := (A.tendsto_approxError_atTop_zero_of_mem_approxSpace hs hq
    ((mem_approxSpace_iff_approxNormDyadic_lt_top hq).2 hM.lt_top)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h₂ := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (two_rpow_neg_add_one_lt_one hs)) (.inr hM)
  have h := h₁.add h₂
  rw [mul_zero, add_zero] at h
  exact h.congr fun k ↦ by rw [nearError, Function.comp_apply]

variable {A} in
/-- An `f` of finite nonzero dyadic approximation quasi-norm has approximants of level `2 ^ k` with
errors at most `nearError`. -/
private theorem exists_nearBest (hM0 : A.approxNormDyadic s q f ≠ 0)
    (hM : A.approxNormDyadic s q f ≠ ∞) : ∃ b : ℕ → X, (∀ k, b k ∈ A.level (2 ^ k)) ∧
      ∀ k, N (f - b k) ≤ A.nearError s q f k := by
  have hE (k : ℕ) : A.approxError (2 ^ k) f ≠ ∞ :=
    ne_top_of_le_ne_top hM ((A.approxError_le_self _ f).trans (A.le_approxNormDyadic s q f))
  have hδ (k : ℕ) : A.approxNormDyadic s q f * ((2 : ℝ≥0∞) ^ (-(s + 1))) ^ k ≠ 0 :=
    mul_ne_zero hM0 (pow_ne_zero _ (by simp))
  choose b hb hlt using fun k ↦ approxError_lt_iff.1 (ENNReal.lt_add_right (hE k) (hδ k))
  exact ⟨b, hb, fun k ↦ (hlt k).le⟩

/-- The weighted errors `2^{ks} (E_{2^k}(f) + M 2^{-k(s + 1)}) = 2^{ks} E_{2^k}(f) + M 2^{-k}` have
`ℓ_q` quasi-norm at most a multiple of `M`. -/
private theorem eLpNorm_nearError_le (s : ℝ) (q : ℝ≥0∞) (f : X) :
    eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.nearError s q f k) q count ≤
      ENNReal.LpAddConst q * (1 + eLpNorm (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k) q count) *
        A.approxNormDyadic s q f := by
  set M := A.approxNormDyadic s q f with hMdef
  have hpt : (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.nearError s q f k) =
      (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) +
        fun k : ℕ ↦ M * (2⁻¹ : ℝ≥0∞) ^ k := by
    ext k
    have : (2 : ℝ≥0∞) ^ (s * k) * ((2 : ℝ≥0∞) ^ (-(s + 1))) ^ k = 2⁻¹ ^ k := by
      rw [ENNReal.rpow_mul_natCast, ← mul_pow,
        ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
      simp [ENNReal.rpow_neg_one]
    simp only [nearError, Pi.add_apply, mul_add, mul_left_comm _ M, this, ← hMdef]
  have hle : eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) q count ≤ M := by
    rw [hMdef, approxNormDyadic_def]
    exact le_add_self
  rw [hpt]
  grw [eLpNorm_add_le' q, eLpNorm_const_mul_ennreal .of_discrete, hle]
  exact le_of_eq (by ring)

/-- **The block quasi-norm is bounded by the approximation quasi-norm.** For `s > 0` and `q ≠ 0`
there is a constant `C`, depending only on `s` and `q`, such that
`A.approxNormBlock s q f ≤ C K (A.approxNorm s q f)` for every quasi-norm `N` on every space `X`,
with quasi-triangle constant `K`, every approximation scheme `A` for `N` and every `f`. -/
theorem exists_approxNormBlock_le_mul_approxNorm (hs : 0 < s) (hq : q ≠ 0) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N) (f : X),
      A.approxNormBlock s q f ≤ C * N.K * A.approxNorm s q f := by
  obtain ⟨C, hC⟩ := exists_approxNormDyadic_le_mul_approxNorm s hq
  set L := ENNReal.LpAddConst q
  have hL : L ≠ ∞ := (ENNReal.LpAddConst_lt_top q).ne
  set G := eLpNorm (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k) q count with hGdef
  have hG : G ≠ ∞ := by
    rw [hGdef, eLpNorm_count_pow (ENNReal.inv_le_one.2 one_le_two) hq]
    exact ENNReal.rpow_inv_one_sub_rpow_ne_top (by simp) q.toReal
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0,
      (D : ℝ≥0∞) = L ^ 2 * (2 ^ s * 3 + 2 * 2 ^ (2 * s) * (L * (1 + G))) :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨D * C, fun {_ _} _ _ _ {N} A f ↦ ?_⟩
  set M := A.approxNormDyadic s q f with hMdef
  suffices h : A.approxNormBlock s q f ≤ D * N.K * M by
    calc A.approxNormBlock s q f ≤ D * N.K * (C * A.approxNorm s q f) := by grw [h, hMdef, hC A f]
      _ = (D * C : ℝ≥0) * N.K * A.approxNorm s q f := by push_cast; ring
  have hNf : N f ≤ M := A.le_approxNormDyadic s q f
  rcases eq_or_ne M 0 with hM0 | hM0
  · -- the zero blocks decompose an `f` with `N f = 0`
    have h0 : A.IsBlockDecomposition f 0 :=
      ⟨fun k ↦ A.zero_mem_level _, by simp [nonpos_iff_eq_zero.1 (hNf.trans_eq hM0)]⟩
    exact (h0.approxNormBlock_le s q).trans (by simp)
  rcases eq_or_ne M ∞ with hM | hM
  · have hD0 : (D : ℝ≥0∞) ≠ 0 := by simp [hD, L, ENNReal.LpAddConst_ne_zero]
    simp [hM, ENNReal.mul_top (mul_ne_zero hD0 (ENNReal.coe_ne_zero.2 N.K_pos.ne'))]
  obtain ⟨b, hb, hbf⟩ := exists_nearBest hM0 hM
  have hdec := isBlockDecomposition_dyadicBlocks hb <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_nearError hs hq hM) (fun _ ↦ zero_le) hbf
  have he0 : A.nearError s q f 0 ≤ M + M :=
    add_le_add ((A.approxError_le_self _ f).trans hNf) (by simp [hMdef])
  calc A.approxNormBlock s q f ≤ L ^ 2 * N.K * (2 ^ s * (M + (M + M)) +
          2 * 2 ^ (2 * s) * (L * (1 + G) * M)) := by
        grw [hdec.approxNormBlock_le s q,
          eLpNorm_dyadicBlocks_le s q (A.nearError_antitone hs q f) hbf, hNf, he0,
          A.eLpNorm_nearError_le s q f]
    _ = D * N.K * M := by
        rw [hD]
        ring

/-! ### Approximation spaces in terms of blocks -/

variable {A}

/-- For `s > 0` and `q ≠ 0`, the approximation space `A^s_q` is also the finiteness domain of the
block quasi-norm. -/
theorem mem_approxSpace_iff_approxNormBlock_lt_top (hs : 0 < s) (hq : q ≠ 0) :
    f ∈ A.approxSpace s q ↔ A.approxNormBlock s q f < ∞ := by
  obtain ⟨C₁, hC₁⟩ := exists_approxNorm_le_mul_approxNormBlock hs q N.K
  obtain ⟨C₂, hC₂⟩ := exists_approxNormBlock_le_mul_approxNorm hs hq
  rw [mem_approxSpace_iff]
  exact ⟨fun h ↦ (hC₂ A f).trans_lt (ENNReal.mul_lt_top (by finiteness) h),
    fun h ↦ (hC₁ le_rfl A f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h)⟩

/-- **Block decompositions of the elements of an approximation space.** For `s > 0` and `q ≠ 0`, an
element `f` lies in `A^s_q` if and only if it is the limit, for `N`, of the partial sums of blocks
`g k ∈ A.level (2 ^ k)` with `(2^{ks} N (g k))_k ∈ ℓ_q`. -/
theorem mem_approxSpace_iff_exists_isBlockDecomposition (hs : 0 < s) (hq : q ≠ 0) :
    f ∈ A.approxSpace s q ↔ ∃ g, A.IsBlockDecomposition f g ∧
      eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * N (g k)) q count < ∞ :=
  (mem_approxSpace_iff_approxNormBlock_lt_top hs hq).trans approxNormBlock_lt_iff

variable (A) in
/-- For `s > 0` and `q ≠ 0`, the elements of finite block quasi-norm form the approximation space
`A^s_q`. -/
theorem finiteSubmodule_approxQuasiENormBlock (hs : 0 < s) (hq : q ≠ 0) :
    (A.approxQuasiENormBlock s q).finiteSubmodule = A.approxSpace s q := by
  ext f
  rw [QuasiENorm.mem_finiteSubmodule, approxQuasiENormBlock_apply,
    mem_approxSpace_iff_approxNormBlock_lt_top hs hq]

end QuasiENorm

section ENorm

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E] {A : ApproximationScheme (QuasiENorm.ofENorm 𝕜 E)} {f : E} {g : ℕ → E}

/-- For the norm of a seminormed space, a block decomposition of `f` is a sequence of blocks
`g k ∈ A.level (2 ^ k)` whose partial sums converge to `f` in the topology of the space. -/
theorem isBlockDecomposition_ofENorm_iff : A.IsBlockDecomposition f g ↔
    (∀ k, g k ∈ A.level (2 ^ k)) ∧
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, g k) atTop (𝓝 f) := by
  have hlim : Tendsto (fun n ↦ QuasiENorm.ofENorm 𝕜 E (f - ∑ k ∈ Finset.range n, g k)) atTop
      (𝓝 0) ↔ Tendsto (fun n ↦ ∑ k ∈ Finset.range n, g k) atTop (𝓝 f) := by
    simp only [QuasiENorm.map_sub_rev _ f, QuasiENorm.ofENorm_apply]
    exact tendsto_iff_eNorm_sub_tendsto_zero.symm
  exact ⟨fun h ↦ ⟨h.mem_level, hlim.1 h.tendsto⟩, fun h ↦ ⟨h.1, hlim.2 h.2⟩⟩

end ENorm

end ApproximationScheme

end TauCeti
