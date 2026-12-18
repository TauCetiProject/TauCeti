/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.UniformBounds

/-!
# Time differences of Friedrichs' scheme

One step `Q v = P v + k (g − b v)` of Friedrichs' scheme changes `v` by a multiple of the time step
`k`, up to the averaging term: by `friedrichsOp_eq`,
`P w − w = (h²/2n) Σᵢ D₊ᵢD₋ᵢ w − k Σᵢ aᵢ D₀ᵢ w`, so the change costs one more difference than the
transport term (`gridNorm_friedrichsOp_sub_le`):

    ‖P w − w‖_h ≤ (h²/2n) Σᵢ ‖D₊ᵢD₊ᵢ w‖_h + k Λ Σᵢ ‖D₊ᵢ w‖_h,

when `|aᵢ(j) ξ| ≤ Λ |ξ|`. Applied to the differentiated scheme `D₊^α (Q v) = P^{(α)} D₊^α v + k R_α`
this gives, in the discrete norm of order `s` (`higherGridNorm_friedrichsStep_sub_le`),

    E_s(Q v − v) ≤ (#{α : |α| ≤ s} (h²/2 + k n Λ) + k C) E_{s+2}(v) + k E_s(g),

with `C = friedrichsOrderConst n s Λ`, and with the uniform bound of order `s + 2` it bounds
`E_s(u^{m+1} − u^m)` on a time interval `m k ≤ T` (`higherGridNorm_friedrichsIter_succ_sub_le`).
For the mesh ratio `k = μ h` with `0 < h ≤ 1`, `h² ≤ k/μ`, so the bound is `O(k)`.
With the discrete Sobolev inequality the same bound holds for the values of
`D₊^β (u^{m+1} − u^m)` with `|β| + n ≤ s` (`dotProduct_self_fwdQuotPow_friedrichsIter_succ_sub_le`).

Reference: F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- **The change of the Friedrichs operator.** For `h > 0`, `k ≥ 0` and coefficients with
`|aᵢ(j) ξ| ≤ Λ |ξ|`, `‖P w − w‖_h ≤ (h²/2n) Σᵢ ‖D₊ᵢD₊ᵢ w‖_h + k Λ Σᵢ ‖D₊ᵢ w‖_h`. -/
theorem gridNorm_friedrichsOp_sub_le {h k Λ : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    (hΛ : 0 ≤ Λ) {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (ha : ∀ i j (ξ : Fin N → ℝ), (a i j *ᵥ ξ) ⬝ᵥ (a i j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (w : State n N) :
    gridNorm h (friedrichsOp h k a w - w) ≤
      h ^ 2 / (2 * n) * ∑ i, gridNorm h (fwdQuot h (Pi.single i 1) (fwdQuot h (Pi.single i 1) w)) +
        k * Λ * ∑ i, gridNorm h (fwdQuot h (Pi.single i 1) w) := by
  rw [friedrichsOp_eq hn hh.ne', add_sub_assoc, add_sub_cancel_left]
  refine (gridNorm_sub_le hh.le _ _).trans ?_
  rw [gridNorm_smul, gridNorm_smul, abs_of_nonneg (by positivity), abs_of_nonneg hk, mul_assoc k]
  gcongr
  · refine (gridNorm_sum_le hh.le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [bwdQuot_eq_fwdQuot_shift_neg, ← shift_fwdQuot, ← shift_fwdQuot, gridNorm_shift]
  · refine (gridNorm_sum_le hh.le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (gridNorm_fieldMulVec_le hh.le hΛ (ha i) _).trans ?_
    exact mul_le_mul_of_nonneg_left (gridNorm_ctrQuot_le hh.le _ _) hΛ

/-- **The time difference of one step for one difference quotient.** Under the coefficient
bounds of `higherGridNorm_friedrichsStep_le` at order `s`, for `|α| ≤ s`,
`‖D₊^α (Q v − v)‖_h ≤ (h²/2 + k n Λ) E_{s+2}(v) + k (Λ c_α E_{s+2}(v) + ‖D₊^α g‖_h)` with
`c_α = (n + 1) Σ_{β < α} (α choose β) + 1`. -/
theorem gridNorm_fwdQuotPow_friedrichsStep_sub_le {h k Λ : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) (hΛ : 0 ≤ Λ) {s : ℕ} {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ s → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ s → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ b j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ b j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    {α : Fin n → ℕ} (hαs : ∑ i, α i ≤ s) (g v : State n N) :
    gridNorm h (fwdQuotPow h α (friedrichsStep h k a b g v - v)) ≤
      (h ^ 2 / 2 + k * (n * Λ)) * higherGridNorm h (s + 2) v +
        k * (Λ * ((n + 1) * ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) + 1) *
          higherGridNorm h (s + 2) v + gridNorm h (fwdQuotPow h α g)) := by
  set E := higherGridNorm h (s + 2) v
  have ha0 (d : Fin n → ℤ) (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ) :
      (translate d (a i) j *ᵥ ξ) ⬝ᵥ (translate d (a i) j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ) := by
    simpa using hA 0 (by simp) i (j + d) ξ
  have hEs : higherGridNorm h s v ≤ E := higherGridNorm_mono h (by omega) v
  have hle (β : Fin n → ℕ) (hβ : ∑ i, β i ≤ ∑ i, α i + 2) :
      gridNorm h (fwdQuotPow h β v) ≤ E :=
    gridNorm_fwdQuotPow_le_higherGridNorm h (by omega) v
  have h1 (i : Fin n) : gridNorm h (fwdQuot h (Pi.single i 1) (fwdQuotPow h α v)) ≤ E := by
    rw [← fwdQuotPow_add_single]
    refine hle _ ?_
    simp [Finset.sum_add_distrib]
  have h2 (i : Fin n) : gridNorm h (fwdQuot h (Pi.single i 1)
      (fwdQuot h (Pi.single i 1) (fwdQuotPow h α v))) ≤ E := by
    rw [← fwdQuotPow_add_single, ← fwdQuotPow_add_single]
    refine hle _ ?_
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    simp
  have hP := gridNorm_friedrichsOp_sub_le hh hk hn hΛ (ha0 fun l ↦ (α l : ℤ))
    (fwdQuotPow h α v)
  have hR := gridNorm_friedrichsRemainder_le_higherGridNorm hh.le hΛ hαs hA hB g v
  have hsum2 : ∑ i, gridNorm h (fwdQuot h (Pi.single i 1)
      (fwdQuot h (Pi.single i 1) (fwdQuotPow h α v))) ≤ n * E := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i
  have hsum1 : ∑ i, gridNorm h (fwdQuot h (Pi.single i 1) (fwdQuotPow h α v)) ≤ n * E := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
  have hc0 : 0 ≤ Λ * ((n + 1) * ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) + 1) :=
    mul_nonneg hΛ (add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) zero_le_one)
  rw [map_sub, fwdQuotPow_friedrichsStep, add_sub_right_comm]
  refine (gridNorm_add_le hh.le _ _).trans ?_
  rw [gridNorm_smul, abs_of_nonneg hk]
  have hRE : gridNorm h (friedrichsRemainder h α a b g v) ≤
      Λ * ((n + 1) * ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) + 1) * E +
        gridNorm h (fwdQuotPow h α g) :=
    hR.trans (by gcongr)
  have hPE : gridNorm h (friedrichsOp h k (fun i ↦ translate (fun l ↦ (α l : ℤ)) (a i))
      (fwdQuotPow h α v) - fwdQuotPow h α v) ≤ (h ^ 2 / 2 + k * (n * Λ)) * E := by
    refine hP.trans ?_
    have e1 : h ^ 2 / (2 * n) * (n * E) = h ^ 2 / 2 * E := by field_simp
    calc _ ≤ h ^ 2 / (2 * n) * (n * E) + k * Λ * (n * E) := by gcongr
      _ = _ := by rw [e1]; ring
  exact add_le_add hPE (mul_le_mul_of_nonneg_left hRE hk)


/-- **The time difference of one step, in the norm of order `s`.** Under the coefficient bounds of
`higherGridNorm_friedrichsStep_le` at order `s` (difference quotients of order at most `s` of `aᵢ`
and `b` bounded by `Λ ≥ 0`), one step `Q v` of Friedrichs' scheme satisfies
`E_s(Q v − v) ≤ (#{α : |α| ≤ s} (h²/2 + k n Λ) + k C) E_{s+2}(v) + k E_s(g)` with
`C = friedrichsOrderConst n s Λ`. -/
theorem higherGridNorm_friedrichsStep_sub_le {h k Λ : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    (hΛ : 0 ≤ Λ) {s : ℕ} {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ s → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ s → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ b j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ b j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (g v : State n N) :
    higherGridNorm h s (friedrichsStep h k a b g v - v) ≤
      ((multiIndicesLE (Fin n) s).card * (h ^ 2 / 2 + k * (n * Λ)) +
          k * friedrichsOrderConst n s Λ) * higherGridNorm h (s + 2) v +
        k * higherGridNorm h s g := by
  rw [higherGridNorm_def h s (friedrichsStep h k a b g v - v)]
  refine (Finset.sum_le_sum fun α hα ↦ gridNorm_fwdQuotPow_friedrichsStep_sub_le hh hk hn hΛ hA
    hB (mem_multiIndicesLE.1 hα) g v).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul]
  rw [← higherGridNorm_def, friedrichsOrderConst_def]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  ring

/-- **The time differences of Friedrichs' scheme.** Under the hypotheses of
`higherGridNorm_friedrichsIter_le_of_le` at order `s + 2`, with `E_{s+2}(g l) ≤ G` for `l ≤ m` and
`m k ≤ T`, the change of the iterates in one step satisfies
`E_s(u^{m+1} − u^m) ≤ (#{α : |α| ≤ s} (h²/2 + k n Λ) + k C) e^{(nL/2 + C') T} (U + T G) + k G`
with `C = friedrichsOrderConst n s Λ` and `C' = friedrichsOrderConst n (s + 2) Λ`. -/
theorem higherGridNorm_friedrichsIter_succ_sub_le {h k L Λ U G T : ℝ} (hh : 0 < h)
    (hk : 0 ≤ k) (hn : n ≠ 0) {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hΛ : 0 ≤ Λ) {s : ℕ}
    (hA : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ s + 2 → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a m i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a m i) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ s + 2 → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (b m) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (b m) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    {g : ℕ → State n N} {u₀ : State n N} {m : ℕ} (hu₀ : higherGridNorm h (s + 2) u₀ ≤ U)
    (hG : 0 ≤ G) (hg : ∀ l ≤ m, higherGridNorm h (s + 2) (g l) ≤ G) (hT : m * k ≤ T) :
    higherGridNorm h s (friedrichsIter h k a b g u₀ (m + 1) - friedrichsIter h k a b g u₀ m) ≤
      ((multiIndicesLE (Fin n) s).card * (h ^ 2 / 2 + k * (n * Λ)) +
          k * friedrichsOrderConst n s Λ) *
        (Real.exp ((n * L / 2 + friedrichsOrderConst n (s + 2) Λ) * T) * (U + T * G)) +
        k * G := by
  rw [friedrichsIter_succ]
  have hstep := higherGridNorm_friedrichsStep_sub_le hh hk hn hΛ (s := s)
    (fun γ hγ ↦ hA m γ (by omega)) (fun γ hγ ↦ hB m γ (by omega)) (g m)
    (friedrichsIter h k a b g u₀ m)
  have hu := higherGridNorm_friedrichsIter_le_of_le hh hk hn hsymm hcfl hL0 hL hΛ hA hB hu₀ hG
    (fun l hl ↦ hg l hl.le) hT
  have hgm : higherGridNorm h s (g m) ≤ G :=
    (higherGridNorm_mono h (by omega) _).trans (hg m le_rfl)
  have hc : 0 ≤ (multiIndicesLE (Fin n) s).card * (h ^ 2 / 2 + k * (n * Λ)) +
      k * friedrichsOrderConst n s Λ :=
    add_nonneg (by positivity) (mul_nonneg hk (friedrichsOrderConst_nonneg n s hΛ))
  refine hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hu hc)
    (mul_le_mul_of_nonneg_left hgm hk))

/-- **The pointwise time differences.** Under the hypotheses of
`higherGridNorm_friedrichsIter_succ_sub_le`, the discrete Sobolev inequality
`dotProduct_self_fwdQuotPow_le_higherGridNorm_sq` bounds every value of a difference quotient
`D₊^β (u^{m+1} − u^m)` with `|β| + n ≤ s` by the bound of that theorem. For `s = n + 1` this
bounds `u^{m+1} − u^m` and `D₊ᵢu^{m+1} − D₊ᵢu^m` pointwise, by `O(k)` when `k = μ h` and
`0 < h ≤ 1`. -/
theorem dotProduct_self_fwdQuotPow_friedrichsIter_succ_sub_le {h k L Λ U G T : ℝ} (hh : 0 < h)
    (hk : 0 ≤ k) (hn : n ≠ 0) {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hΛ : 0 ≤ Λ) {s : ℕ}
    (hA : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ s + 2 → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a m i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a m i) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ s + 2 → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (b m) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (b m) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    {g : ℕ → State n N} {u₀ : State n N} {m : ℕ} (hu₀ : higherGridNorm h (s + 2) u₀ ≤ U)
    (hg : ∀ l ≤ m, higherGridNorm h (s + 2) (g l) ≤ G) (hT : m * k ≤ T)
    {β : Fin n → ℕ} (hβ : ∑ i, β i + n ≤ s) (j : Fin n → ℤ) :
    fwdQuotPow h β (friedrichsIter h k a b g u₀ (m + 1) - friedrichsIter h k a b g u₀ m) j ⬝ᵥ
        fwdQuotPow h β (friedrichsIter h k a b g u₀ (m + 1) - friedrichsIter h k a b g u₀ m) j ≤
      (((multiIndicesLE (Fin n) s).card * (h ^ 2 / 2 + k * (n * Λ)) +
          k * friedrichsOrderConst n s Λ) *
        (Real.exp ((n * L / 2 + friedrichsOrderConst n (s + 2) Λ) * T) * (U + T * G)) +
        k * G) ^ 2 :=
  (dotProduct_self_fwdQuotPow_le_higherGridNorm_sq hh hβ _ j).trans
    (pow_le_pow_left₀ (higherGridNorm_nonneg h s _)
      (higherGridNorm_friedrichsIter_succ_sub_le hh hk hn hsymm hcfl hL0 hL hΛ hA hB hu₀
        ((higherGridNorm_nonneg _ _ _).trans (hg 0 m.zero_le)) hg hT) 2)

end TauCeti.SymmetricHyperbolic.LatticeGrid
