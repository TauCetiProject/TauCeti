/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Combinatorics.Additive.LacunaryProgression
public import TauCeti.Probability.LittlewoodOfford.DualProgression

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The level-set estimate for progressions

Let `x` be a complex random variable whose law `ν` has `κ`-controlled second moment and let
`Q = Q(v, N)` be the symmetric progression `{∑ᵢ nᵢ vᵢ : |nᵢ| ≤ Nᵢ}` of rank `r` in `ℂ`, with
dispersion `D(Q) = #Q / #(Q ∩ B(0, 1))`. Tao and Vu's level-set estimate (Lemma 6.7) says that the
set `Σ` of frequencies `ξ` in a unit disc with `‖ξ vᵢ‖ₓ ≤ D(Q)^ε / Nᵢ` for every `i` has measure
`O(D(Q)^{-1 + O(ε)})`. This file proves it in the following polynomial form. Let `Σ` lie in a
closed unit disc with `Nᵢ ‖ξ vᵢ‖ₓ ≤ s` for every `ξ ∈ Σ` and every `i`. If `K ≥ 2 κ`,
`K ≥ M^{a + 2}` for the constant `M = 10⁴ · 2^{2 (r + 5)²}` and `4 κ² K² r s ≤ 1`, then

  `vol(Σ)^{a + 2} · #Q^a ≤ (4 π)^{a + 2} · 324² · K^{2 r + 1} · #(Q ∩ B(0, 1))^a`,

that is `vol(Σ) ≤ 4 π (324² K^{2 r + 1})^{1/(a + 2)} D(Q)^{-1 + 2/(a + 2)}`. Applied to the shrunk
progression `Q(v, ⌊N / k⌋)` (Tao and Vu's `K⁻⁴ Q`) for a natural number `k ≥ 4 κ² K³ r`, this gives
the same bound, with an extra factor `(3 k)^{r a}`, for thresholds `Nᵢ ‖ξ vᵢ‖ₓ ≤ K`. With
`K = D(Q)^ε` and `a ≈ 1/ε` that is Lemma 6.7.

The proof follows Tao and Vu. Lemma 7.1 (`TauCeti.exists_lacunary_card_symmetricGAP_le`, with
`R = 1`) gives lacunary `w₁, …, w_d` and companions `w'₁, …, w'_d` in `Q` with `‖wᵢ‖ > 1`, with
`#Q ≤ ∏ᵢ (C K Kᵢ) · #(Q ∩ B(0, 1))` for `C = 2^{2 (r + 5)²}`, and with
`K^d · #(Q ∩ B(0, 1))² ≤ 324² K^{2 r + 1} #Q²`. By the triangle inequality for the x-norm, every
element `w` of `Q` has `‖ξ w‖ₓ ≤ ∑ᵢ Nᵢ ‖ξ vᵢ‖ₓ ≤ r s` on `Σ` (Tao and Vu's (23)), so the dual
progression bound `TauCeti.Probability.HasControlledSecondMoment.ofReal_prod_mul_volume_le` gives
`(∏ᵢ K Kᵢ) vol(Σ) ≤ 10^{4 d} vol(B(ξ₀, 2))`. Together, `vol(Σ) #Q ≤ 4 π M^d #(Q ∩ B(0, 1))`, and
the factor `M^d` is absorbed by `K^d` after raising to the power `a + 2`.

## Main results

* `TauCeti.Probability.xNorm_mul_le_sum_of_mem_symmetricGAP`: `‖ξ w‖ₓ ≤ ∑ᵢ Nᵢ ‖ξ vᵢ‖ₓ` for
  every `w ∈ Q(v, N)`.
* `TauCeti.Probability.HasControlledSecondMoment.measureReal_pow_mul_card_pow_le`: the
  level-set estimate above.
* `TauCeti.Probability.HasControlledSecondMoment.measureReal_pow_mul_card_pow_le_of_mul_xNorm_le`:
  the level-set estimate for thresholds `Nᵢ ‖ξ vᵢ‖ₓ ≤ K`,
  `vol(Σ)^{a + 2} #Q^a ≤ (3 k)^{r a} (4 π)^{a + 2} 324² K^{2 r + 1} #(Q ∩ B(0, 1))^a`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, §6 (Lemma 6.7) and §8 (its proof), https://arxiv.org/abs/0708.2895.
-/

public section

open Complex Finset MeasureTheory Metric
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure ℂ} {κ : ℝ}

/-- **The x-norm along a progression** (Tao–Vu, (23)). Every element `w` of the symmetric
progression `Q(v, N)` satisfies `‖ξ w‖ₓ ≤ ∑ᵢ Nᵢ ‖ξ vᵢ‖ₓ`. -/
theorem xNorm_mul_le_sum_of_mem_symmetricGAP (ν : Measure ℂ) [IsFiniteMeasure ν] {v : ι → ℂ}
    {N : ι → ℕ} {w : ℂ} (hw : w ∈ symmetricGAP v N) (ξ : ℂ) :
    xNorm ν (ξ * w) ≤ ∑ i, N i * xNorm ν (ξ * v i) := by
  obtain ⟨n, hn, rfl⟩ := mem_symmetricGAP.1 hw
  rw [mul_sum]
  refine (xNorm_sum_le ν _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [mul_smul_comm]
  refine (xNorm_zsmul_le ν _ _).trans (mul_le_mul_of_nonneg_right ?_ (xNorm_nonneg _ _))
  exact_mod_cast hn i

/-- The volume bound of the dual progression in real form. If `S` lies in a closed unit disc and
`P vol(S) ≤ 10ⁿ vol(S_ρ)` for the closed `ρ`-thickening `S_ρ` with `ρ = (10 K)⁻¹` and `K ≥ 1`,
then `P vol(S) ≤ 10ⁿ · 4 π`, since `S_ρ` lies in the concentric disc of radius `2`. -/
private theorem mul_measureReal_le_of_ofReal_mul_volume_le {P K : ℝ} (hK : 1 ≤ K) {n : ℕ}
    {ξ₀ : ℂ} {S : Set ℂ} (hS : S ⊆ closedBall ξ₀ 1)
    (h : ENNReal.ofReal P * volume S ≤ 10 ^ n * volume (cthickening (10 * K * 1)⁻¹ S)) :
    P * volume.real S ≤ 10 ^ n * (4 * Real.pi) := by
  have hthick : cthickening (10 * K * 1)⁻¹ S ⊆ closedBall ξ₀ 2 := by
    have hle : (10 * K * 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine (cthickening_subset_of_subset _ hS).trans ?_
    rw [cthickening_closedBall (by positivity) zero_le_one]
    exact closedBall_subset_closedBall (by linarith)
  have h2 : volume (closedBall ξ₀ 2) ≠ ∞ := measure_closedBall_lt_top.ne
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) h2)
    (h.trans (mul_le_mul_of_nonneg_left (measure_mono hthick) zero_le))
  have h4 : (volume (closedBall ξ₀ 2)).toReal = 4 * Real.pi := by
    simp [Complex.volume_closedBall]
    ring
  have h5 : ((10 : ℝ≥0∞) ^ n).toReal = 10 ^ n := by simp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_mul, h4, h5] at h3
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg).trans h3

/-- The final absorption step of the level-set estimate: from `V Q ≤ X · 4 π · c`,
`X^{a + 2} ≤ K^d` and the crude bound `K^d c² ≤ 324² K^{2 r + 1} Q²` with `Q > 0`, deduce
`V^{a + 2} Q^a ≤ (4 π)^{a + 2} 324² K^{2 r + 1} c^a`. -/
private theorem pow_add_two_mul_pow_le_of_mul_le {V Q c X K : ℝ} {a d r : ℕ} (hV : 0 ≤ V)
    (hQ : 0 < Q) (hc : 0 ≤ c) (hVQ : V * Q ≤ X * (4 * Real.pi) * c) (hXK : X ^ (a + 2) ≤ K ^ d)
    (hd : K ^ d * c ^ 2 ≤ 324 ^ 2 * K ^ (2 * r + 1) * Q ^ 2) :
    V ^ (a + 2) * Q ^ a ≤ (4 * Real.pi) ^ (a + 2) * 324 ^ 2 * K ^ (2 * r + 1) * c ^ a := by
  have hfin : (V ^ (a + 2) * Q ^ a) * Q ^ 2 ≤
      ((4 * Real.pi) ^ (a + 2) * 324 ^ 2 * K ^ (2 * r + 1) * c ^ a) * Q ^ 2 := by
    calc (V ^ (a + 2) * Q ^ a) * Q ^ 2 = (V * Q) ^ (a + 2) := by ring
      _ ≤ (X * (4 * Real.pi) * c) ^ (a + 2) := pow_le_pow_left₀ (mul_nonneg hV hQ.le) hVQ _
      _ = X ^ (a + 2) * (4 * Real.pi) ^ (a + 2) * c ^ a * c ^ 2 := by ring
      _ ≤ K ^ d * (4 * Real.pi) ^ (a + 2) * c ^ a * c ^ 2 := by gcongr
      _ = (4 * Real.pi) ^ (a + 2) * c ^ a * (K ^ d * c ^ 2) := by ring
      _ ≤ (4 * Real.pi) ^ (a + 2) * c ^ a * (324 ^ 2 * K ^ (2 * r + 1) * Q ^ 2) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfin (by positivity)

/-- **Level-set estimate** (Tao–Vu, Lemma 6.7, in polynomial form). Let `ν` have `κ`-controlled
second moment and let `Q = Q(v, N)` be a symmetric progression of rank `r` in `ℂ`. Let `S` be a
set of frequencies in a closed unit disc such that `Nᵢ ‖ξ vᵢ‖ₓ ≤ s` for every `ξ ∈ S` and every
`i`. If `K ≥ 2 κ`, `K ≥ M^{a + 2}` with `M = 10⁴ · 2^{2 (r + 5)²}`, and `4 κ² K² r s ≤ 1`, then
`vol(S)^{a + 2} #Q^a ≤ (4 π)^{a + 2} 324² K^{2 r + 1} #(Q ∩ B(0, 1))^a`. -/
theorem HasControlledSecondMoment.measureReal_pow_mul_card_pow_le
    (h : HasControlledSecondMoment ν κ) (v : ι → ℂ) (N : ι → ℕ) {K s : ℝ} (a : ℕ)
    (hκK : 2 * κ ≤ K)
    (hK : ((10 : ℝ) ^ 4 * 2 ^ (2 * (Fintype.card ι + 5) ^ 2)) ^ (a + 2) ≤ K)
    (hs : 4 * κ ^ 2 * K ^ 2 * (Fintype.card ι * s) ≤ 1) {ξ₀ : ℂ} {S : Set ℂ}
    (hS₀ : S ⊆ closedBall ξ₀ 1) (hS : ∀ ξ ∈ S, ∀ i, N i * xNorm ν (ξ * v i) ≤ s) :
    volume.real S ^ (a + 2) * (#(symmetricGAP v N) : ℝ) ^ a ≤
      (4 * Real.pi) ^ (a + 2) * 324 ^ 2 * K ^ (2 * Fintype.card ι + 1) *
        (#{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} : ℝ) ^ a := by
  have := h.isFiniteMeasure
  set r := Fintype.card ι
  set Q := symmetricGAP v N
  set cB := #{w ∈ Q | ‖w‖ ≤ 1}
  set C : ℝ := 2 ^ (2 * (r + 5) ^ 2)
  set M : ℝ := 10 ^ 4 * C
  have hC : 1 ≤ C := one_le_pow₀ one_le_two
  have hM : 1 ≤ M := by nlinarith
  have hK1 : 1 ≤ K := (one_le_pow₀ hM).trans hK
  obtain ⟨d, w, w', hwQ, hlac, hw, hcard, hd⟩ :=
    exists_lacunary_card_symmetricGAP_le v N hK1 zero_le_one
  -- Tao and Vu's (23): on `S`, every element of `Q` has x-norm at most `r s`.
  have hxQ : ∀ ξ ∈ S, ∀ x ∈ Q, xNorm ν (ξ * x) ≤ r * s := fun ξ hξ x hx ↦
    (xNorm_mul_le_sum_of_mem_symmetricGAP ν hx ξ).trans
      ((sum_le_sum fun i _ ↦ hS ξ hξ i).trans_eq (by simp [r]))
  have hvol := h.ofReal_prod_mul_volume_le hκK one_pos hs hlac (fun i ↦ (hw i).1.le)
    (fun i ↦ (hw i).2) fun ξ hξ i ↦ ⟨hxQ ξ hξ _ (hwQ i).1, hxQ ξ hξ _ (hwQ i).2⟩
  set P := ∏ i, K * (1 + K * |(w' i / w i).im|)
  have hvolR : P * volume.real S ≤ 10 ^ (4 * d) * (4 * Real.pi) :=
    mul_measureReal_le_of_ofReal_mul_volume_le hK1 hS₀ hvol
  have hcard' : (#Q : ℝ) ≤ C ^ d * P * cB := by
    refine hcard.trans_eq ?_
    simp only [P, C, r, Q, cB, mul_assoc, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hmain : volume.real S * #Q ≤ M ^ d * (4 * Real.pi) * cB := by
    calc volume.real S * #Q ≤ volume.real S * (C ^ d * P * cB) :=
          mul_le_mul_of_nonneg_left hcard' measureReal_nonneg
      _ = C ^ d * (P * volume.real S) * cB := by ring
      _ ≤ C ^ d * (10 ^ (4 * d) * (4 * Real.pi)) * cB := by gcongr
      _ = M ^ d * (4 * Real.pi) * cB := by rw [mul_pow, pow_mul]; ring
  -- Absorb `M^d` into `K^d` and use the crude bound on `K^d`.
  have hQ : (0 : ℝ) < #Q := by exact_mod_cast card_pos.2 ⟨0, zero_mem_symmetricGAP v N⟩
  have hX : (M ^ d) ^ (a + 2) ≤ K ^ d := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hK d
  exact pow_add_two_mul_pow_le_of_mul_le measureReal_nonneg hQ (Nat.cast_nonneg _) hmain hX hd

/-- **Level-set estimate** (Tao–Vu, Lemma 6.7, with thresholds relative to `Q`). Let `ν` have
`κ`-controlled second moment and let `Q = Q(v, N)` be a symmetric progression of rank `r` in `ℂ`.
Let `S` be a set of frequencies in a closed unit disc such that `‖ξ vᵢ‖ₓ ≤ K / Nᵢ`, that is
`Nᵢ ‖ξ vᵢ‖ₓ ≤ K`, for every `ξ ∈ S` and every `i`. If `K ≥ 2 κ`, `K ≥ M^{a + 2}` with
`M = 10⁴ · 2^{2 (r + 5)²}`, and the natural number `k` satisfies `4 κ² K³ r ≤ k`, then
`vol(S)^{a + 2} #Q^a ≤ (3 k)^{r a} (4 π)^{a + 2} 324² K^{2 r + 1} #(Q ∩ B(0, 1))^a`.

For `K = D(Q)^ε`, `k = ⌈4 κ² K³ r⌉` and `a ≈ 1 / ε`, and `D(Q)` large in terms of `ε`, `r`
and `κ`, this says `vol(S) ≪ D(Q)^{-1 + O(ε)}`, where `D(Q) = #Q / #(Q ∩ B(0, 1))`. -/
theorem HasControlledSecondMoment.measureReal_pow_mul_card_pow_le_of_mul_xNorm_le
    (h : HasControlledSecondMoment ν κ) (v : ι → ℂ) (N : ι → ℕ) {K : ℝ} {k : ℕ} (a : ℕ)
    (hκK : 2 * κ ≤ K)
    (hK : ((10 : ℝ) ^ 4 * 2 ^ (2 * (Fintype.card ι + 5) ^ 2)) ^ (a + 2) ≤ K)
    (hk : 4 * κ ^ 2 * K ^ 3 * Fintype.card ι ≤ k) {ξ₀ : ℂ} {S : Set ℂ}
    (hS₀ : S ⊆ closedBall ξ₀ 1) (hS : ∀ ξ ∈ S, ∀ i, N i * xNorm ν (ξ * v i) ≤ K) :
    volume.real S ^ (a + 2) * (#(symmetricGAP v N) : ℝ) ^ a ≤
      (3 * k) ^ (Fintype.card ι * a) * ((4 * Real.pi) ^ (a + 2) * 324 ^ 2 *
        K ^ (2 * Fintype.card ι + 1) * (#{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} : ℝ) ^ a) := by
  set r := Fintype.card ι
  have hK0 : 0 < K := by linarith [h.pos]
  rcases Nat.eq_zero_or_pos k with rfl | hk₁
  · -- `k = 0` forces `r = 0`, and then the progression is `{0}`.
    have hr : r = 0 := by
      by_contra hr
      have : 0 < 4 * κ ^ 2 * K ^ 3 * r := by
        have := h.pos
        have : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr)
        positivity
      rw [Nat.cast_zero] at hk
      linarith
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hr
    simpa [hr] using h.measureReal_pow_mul_card_pow_le v N (s := 0) a hκK hK (by simp) hS₀
      fun _ _ i ↦ isEmptyElim i
  set N' : ι → ℕ := fun i ↦ N i / k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk₁
  -- On `S`, the thresholds of the shrunk progression are `K / k`.
  have hS' : ∀ ξ ∈ S, ∀ i, N' i * xNorm ν (ξ * v i) ≤ K / k := fun ξ hξ i ↦ by
    rw [le_div_iff₀ hk0]
    calc N' i * xNorm ν (ξ * v i) * k = ((N i / k : ℕ) * k : ℝ) * xNorm ν (ξ * v i) := by ring
      _ ≤ N i * xNorm ν (ξ * v i) := by
          refine mul_le_mul_of_nonneg_right ?_ (xNorm_nonneg _ _)
          exact_mod_cast Nat.div_mul_le_self (N i) k
      _ ≤ K := hS ξ hξ i
  have hs : 4 * κ ^ 2 * K ^ 2 * (r * (K / k)) ≤ 1 := by
    have heq : 4 * κ ^ 2 * K ^ 2 * (r * (K / k)) = 4 * κ ^ 2 * K ^ 3 * r / k := by ring
    rw [heq, div_le_one hk0]
    exact hk
  have hmain := h.measureReal_pow_mul_card_pow_le v N' a hκK hK hs hS₀ hS'
  -- Shrinking divides the cardinality by at most `(3 k)^r` and only removes short elements.
  have hN' : N' ≤ N := fun i ↦ Nat.div_le_self _ _
  have hcard : (#(symmetricGAP v N) : ℝ) ≤ (3 * k) ^ r * #(symmetricGAP v N') := by
    exact_mod_cast card_symmetricGAP_le_pow_mul_card_div v N hk₁
  have hcB : (#{w ∈ symmetricGAP v N' | ‖w‖ ≤ 1} : ℝ) ≤ #{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} := by
    exact_mod_cast card_le_card (filter_subset_filter _ (symmetricGAP_mono v hN'))
  calc volume.real S ^ (a + 2) * (#(symmetricGAP v N) : ℝ) ^ a
      ≤ volume.real S ^ (a + 2) * ((3 * k) ^ r * #(symmetricGAP v N')) ^ a := by gcongr
    _ = (3 * k) ^ (r * a) * (volume.real S ^ (a + 2) * #(symmetricGAP v N') ^ a) := by
        rw [mul_pow, pow_mul]
        ring
    _ ≤ (3 * k) ^ (r * a) * ((4 * Real.pi) ^ (a + 2) * 324 ^ 2 * K ^ (2 * r + 1) *
          #{w ∈ symmetricGAP v N' | ‖w‖ ≤ 1} ^ a) := by gcongr
    _ ≤ (3 * k) ^ (r * a) * ((4 * Real.pi) ^ (a + 2) * 324 ^ 2 * K ^ (2 * r + 1) *
          #{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} ^ a) := by gcongr

end TauCeti.Probability
