/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.LowFrequencySeries
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Annulus
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Homogeneous reconstruction from pieces with spectra in dyadic annuli

Let `a > 0`, `b : ℝ`, `s : ℝ` and `1 ≤ p, q ≤ ∞`. Suppose that `uⱼ ∈ Lᵖ`, `j ∈ ℤ`, has spectrum in
the dyadic annulus `2^j a ≤ ‖ξ‖ ≤ 2^j b` and that `2^{js} ‖uⱼ‖_p ≤ wⱼ` for some `w ∈ ℓ^q(ℤ)`. Then
`∑_{j ∈ ℤ} uⱼ` converges in the tempered distributions modulo polynomials: there are `Qⱼ` with
spectrum at the origin such that `∑ⱼ (uⱼ - Qⱼ)` converges to an element `v` of the homogeneous Besov
space `\dot B^s_{p,q}`, and

`‖v‖_{\dot B^s_{p,q}} ≤ C ‖w‖_{ℓ^q}`,

where `C` depends only on `F`, the bump function, `a`, `b` and `s`
(`TauCeti.HomogeneousBesovSpace.exists_hasSum_sub_toDistr_and_norm_le_of_annulus`).

This is the homogeneous form of `TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_annulus`.
Without the corrections `Qⱼ` the series need not converge when `s` exceeds `n / p`, where `n` is the
dimension of `E`, because the pieces `uⱼ` may then grow as `j → -∞`. The seminorm of
`\dot B^s_{p,q}` does not see the corrections.

A finite sum needs no corrections. If `t` has `N` elements and `2^{js} ‖uⱼ‖_p ≤ B` for `j ∈ t`, then
`∑_{j ∈ t} uⱼ` lies in `\dot B^s_{p,q}`, with seminorm at most `C B N^{1/q}`
(`TauCeti.HomogeneousBesovSpace.exists_toDistr_eq_sum_and_norm_le_of_annulus`).

## The argument

* *High frequencies.* The pieces with `j ≥ 0` have a convergent sum by the inhomogeneous theorem.
* *Low frequencies.* By Bernstein's inequality `‖uⱼ‖_∞ ≤ C 2^{j(n/p - s)} ‖w‖`. This may grow as
  `j → -∞`, but `∑_{j < 0} 2^{jm} ‖uⱼ‖_∞` is finite for large `m`, which suffices for convergence
  modulo spectrum at the origin
  (`TemperedDistribution.exists_hasSum_sub_of_summable_pow_mul_norm`).
* *The Besov bound.* The block `Pₖ` vanishes on the `Qⱼ` and on the `uⱼ` with `|j - k| ≥ L`, so
  `Pₖ v = ∑_{-L ≤ i < L} Pₖ u_{k + i}`, whose weighted norm is at most a constant times a window sum
  of `w`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.23 (the
  reconstruction when the series converges without corrections).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Distribution TemperedDistribution Metric Module
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.HomogeneousBesovSpace

/-- **The low-frequency half.** If `uⱼ ∈ Lᵖ` has spectrum in the closed ball of radius `2^j b` and
`2^{js} ‖uⱼ‖_p` is bounded, then `∑_{j < 0} uⱼ` converges in the tempered distributions modulo
distributions with spectrum at the origin. The terms are indexed by `j = -(k + 1)`, `k ∈ ℕ`. -/
private theorem exists_hasSum_sub_negSucc (s b : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ℤ → Lp F p (volume : Measure E)) {B : ℝ}
    (hb : ∀ j, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ)
    (hu : ∀ j : ℤ, 2 ^ (s * j) * ‖u j‖ ≤ B) :
    ∃ Q : ℕ → 𝓢'(E, F), (∀ k, IsVanishingOn (𝓕 (Q k) : 𝓢'(E, F)) {0}ᶜ) ∧
      ∃ v : 𝓢'(E, F), HasSum (fun k : ℕ ↦ (u (Int.negSucc k) : 𝓢'(E, F)) - Q k) v := by
  obtain ⟨C, hC, hbern⟩ := exists_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (p := p)
    (q := ∞) le_top
  set d : ℝ := finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹)
  have hd : 0 ≤ d := by simp only [d, ENNReal.toReal_top, inv_zero, sub_zero]; positivity
  -- A positive radius, and an exponent `m` with `m + d - s ≥ 1`.
  set R := max b 1
  have hR : 0 < R := lt_max_of_lt_right one_pos
  obtain ⟨m, hm⟩ := exists_nat_ge (s + 1)
  have hr (k : ℕ) : 0 < (2 : ℝ) ^ (Int.negSucc k) * R := by positivity
  have hspec (k : ℕ) : IsVanishingOn (𝓕 (u (Int.negSucc k) : 𝓢'(E, F)) : 𝓢'(E, F))
      (closedBall 0 (2 ^ (Int.negSucc k) * R))ᶜ :=
    (hb _).mono (Set.compl_subset_compl.2 (closedBall_subset_closedBall (by
      gcongr; exact le_max_left _ _)))
  choose g hg hgn using fun k ↦ hbern (hr k) (u (Int.negSucc k)) (hspec k)
  have hterm (k : ℕ) : ((2 : ℝ) ^ (Int.negSucc k) * R) ^ m * ‖g k‖ ≤
      R ^ m * (C * R ^ d * B) * (1 / 2) ^ (k + 1) := by
    set j := Int.negSucc k
    have : 0 ≤ B := le_trans (by positivity) (hu 0)
    have hj : (j : ℝ) ≤ 0 := by exact_mod_cast (Int.negSucc_lt_zero k).le
    calc ((2 : ℝ) ^ j * R) ^ m * ‖g k‖
        ≤ ((2 : ℝ) ^ j * R) ^ m * (C * ((2 : ℝ) ^ j * R) ^ d * ‖u j‖) := by gcongr; exact hgn k
      _ = R ^ m * (C * R ^ d) * 2 ^ ((m + d - s) * j) * (2 ^ (s * j) * ‖u j‖) := by
          have h1 : ((2 : ℝ) ^ j) ^ m = 2 ^ ((m : ℝ) * j) := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast zero_le_two, mul_comm]
          have h2 : ((2 : ℝ) ^ j) ^ d = 2 ^ (d * j) := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, mul_comm]
          have h3 : (2 : ℝ) ^ ((m + d - s) * j) * 2 ^ (s * j) =
              2 ^ ((m : ℝ) * j) * 2 ^ (d * j) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            ring_nf
          rw [mul_pow, Real.mul_rpow (by positivity) hR.le, h1, h2]
          linear_combination (-(R ^ m * (C * R ^ d) * ‖u j‖)) * h3
      _ ≤ R ^ m * (C * R ^ d) * 2 ^ (j : ℝ) * B := by
          gcongr
          · exact one_le_two
          · nlinarith
          · exact hu j
      _ = R ^ m * (C * R ^ d * B) * (1 / 2) ^ (k + 1) := by
          rw [Real.rpow_intCast, zpow_negSucc, one_div, inv_pow]
          ring
  obtain ⟨Q, hQ, v, hv⟩ := exists_hasSum_sub_of_summable_pow_mul_norm m hr
    (fun k ↦ by rw [← hg]; exact hspec k)
    (.of_nonneg_of_le (fun k ↦ by have := hr k; positivity) hterm
      (((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _))
  exact ⟨Q, hQ, v, by simpa only [hg] using hv⟩

/-- **Convergence of a series of annular pieces modulo polynomials.** If `uⱼ ∈ Lᵖ`, `j ∈ ℤ`, has
spectrum in the dyadic annulus of radii `2^j a` and `2^j b` and `2^{js} ‖uⱼ‖_p` is bounded, then
`∑ⱼ uⱼ` converges in the tempered distributions modulo distributions with spectrum at the origin. -/
private theorem exists_hasSum_sub_of_annulus (φ : ContDiffBump (0 : E)) (s : ℝ) {a : ℝ}
    (ha : 0 < a) (b : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : ℤ → Lp F p (volume : Measure E)) {B : ℝ}
    (hb : ∀ j, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ)
    (ha' : ∀ j, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a)))
    (hu : ∀ j : ℤ, 2 ^ (s * j) * ‖u j‖ ≤ B) :
    ∃ Q : ℤ → 𝓢'(E, F), (∀ j, IsVanishingOn (𝓕 (Q j) : 𝓢'(E, F)) {0}ᶜ) ∧
      ∃ v : 𝓢'(E, F), HasSum (fun j ↦ (u j : 𝓢'(E, F)) - Q j) v := by
  obtain ⟨Q, hQ, v₁, hv₁⟩ := exists_hasSum_sub_negSucc s b u hb hu
  -- The pieces of nonnegative index have a sum in the inhomogeneous space `B^s_{p,∞}`.
  obtain ⟨C, hC⟩ := BesovSpace.exists_hasSum_toDistr_and_norm_le_of_annulus (F := F) φ s ha b
  let w : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun _ ↦ B, memℓp_infty ⟨‖B‖, by rintro _ ⟨_, rfl⟩; rfl⟩⟩
  have hw (j : ℕ) : w j = B := rfl
  obtain ⟨v₂, hv₂, -⟩ := hC (p := p) (fun j : ℕ ↦ u j) w
    (fun j ↦ by simpa only [zpow_natCast] using hb j)
    (fun j _ ↦ by simpa only [zpow_natCast] using ha' j)
    fun j ↦ by simpa only [hw, Int.cast_natCast] using hu j
  refine ⟨Int.rec (fun _ ↦ 0) Q, ?_, _, (hv₂.int_rec hv₁).congr_fun ?_⟩
  · rintro (_ | k)
    · exact fun ψ _ ↦ by simp
    · exact hQ k
  · rintro (j | k)
    · exact sub_zero _
    · rfl

variable (φ : ContDiffBump (0 : E))

/-- **Homogeneous reconstruction from pieces with spectra in dyadic annuli.** Let `s : ℝ`, `a > 0`
and `b : ℝ`. There is `C`, depending only on `F`, `φ`, `a`, `b` and `s`, with the following
property. Let `1 ≤ p, q ≤ ∞`, and let `uⱼ ∈ Lᵖ`, `j ∈ ℤ`, have Fourier transform vanishing outside
the closed ball of radius `2^j b` and on the open ball of radius `2^j a`. If `2^{js} ‖uⱼ‖_p ≤ wⱼ`
for a sequence `w ∈ ℓ^q(ℤ)`, then there are tempered distributions `Qⱼ` with spectrum at the origin
such that `∑ⱼ (uⱼ - Qⱼ)` converges in the tempered distributions to an element `v` of
`\dot B^s_{p,q}` with `‖v‖ ≤ C ‖w‖`. -/
theorem exists_hasSum_sub_toDistr_and_norm_le_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
      (u : ℤ → Lp F p (volume : Measure E)) (w : lp (fun _ : ℤ ↦ ℝ) q),
      (∀ j, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a))) →
      (∀ j : ℤ, 2 ^ (s * j) * ‖u j‖ ≤ w j) →
      ∃ (v : HomogeneousBesovSpace F φ s p q) (Q : ℤ → 𝓢'(E, F)),
        (∀ j, IsVanishingOn (𝓕 (Q j) : 𝓢'(E, F)) {0}ᶜ) ∧
          HasSum (fun j ↦ (u j : 𝓢'(E, F)) - Q j) v.toDistr ∧ ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨L, hL⟩ :=
    exists_homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus (F := F) φ ha b
  obtain ⟨C₀, hC₀⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  set K := max C₀ 0 * 2 ^ (|s| * L)
  have hK : 0 ≤ K := by positivity
  refine ⟨K * (2 * L), fun {p} _ {q} _ u w hb ha' huw ↦ ?_⟩
  obtain ⟨Q, hQ, U, hU⟩ := exists_hasSum_sub_of_annulus φ s ha b u hb ha' (B := ‖w‖) fun j ↦
    (huw j).trans ((Real.le_norm_self _).trans
      (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' w j))
  -- `Pₖ U = ∑_{-L ≤ i < L} Pₖ u_{k + i}`, and each `Pₖ u_{k + i}` is an `Lᵖ` function.
  choose g hg hgn using fun k j ↦ hC₀ (p := p) k (u j)
  have hblock (k : ℤ) : homogeneousLittlewoodPaleyBlock F φ k U =
      ((∑ i ∈ Finset.Ico (-(L : ℤ)) L, g k (k + i) : Lp F p (volume : Measure E)) :
        𝓢'(E, F)) := by
    refine ((Equiv.addLeft k).hasSum_iff.2 (hU.map (homogeneousLittlewoodPaleyBlock F φ k)
      (map_continuous _))).unique ?_
    simp only [Function.comp_def, Equiv.coe_addLeft, map_sub, sub_zero, hg,
      homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ (hQ _),
      Lp.toTemperedDistribution_sum]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
    rw [← hg]
    exact hL (k + i) k _ (hb _) (ha' _) (by omega)
  -- The window sums of `w`, as an element of `ℓ^q`; they dominate the weighted blocks of `U`.
  obtain ⟨W, hW, hWn⟩ := lp.exists_eq_sum_Ico_add_and_norm_le w L
  have hle (k : ℤ) : 2 ^ (s * k) * ‖∑ i ∈ Finset.Ico (-(L : ℤ)) L, g k (k + i)‖ ≤ (K • W) k := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hW]
    exact (two_rpow_mul_norm_sum_Ico_add_le s (hgn k) k L).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ huw (k + i)) hK)
  obtain ⟨v, hv, hvn⟩ :=
    exists_toDistr_eq_and_norm_le_of_homogeneousLittlewoodPaleyBlock_eq _ _ hblock hle
  refine ⟨v, Q, hQ, hv ▸ hU, hvn.trans ?_⟩
  calc ‖K • W‖ = K * ‖W‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
    _ ≤ K * (2 * L * ‖w‖) := by gcongr
    _ = K * (2 * L) * ‖w‖ := by ring

/-- The sequence equal to `B ≥ 0` on a finite set of `N` integers and to `0` off it has norm at most
`B N^{1/q}` in `ℓ^q(ℤ)`. -/
private theorem exists_lp_eq_ite_and_norm_le (t : Finset ℤ) {B : ℝ} (hB : 0 ≤ B) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] : ∃ w : lp (fun _ : ℤ ↦ ℝ) q, (∀ j, w j = if j ∈ t then B else 0) ∧
      ‖w‖ ≤ B * (t.card : ℝ) ^ q.toReal⁻¹ := by
  have hq : 0 < q := zero_lt_one.trans_le Fact.out
  have hw (j : ℤ) : (∑ i ∈ t, lp.single q i B : lp (fun _ : ℤ ↦ ℝ) q) j =
      if j ∈ t then B else 0 := by
    simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
  refine ⟨∑ i ∈ t, lp.single q i B, hw, ?_⟩
  rcases eq_or_ne q ∞ with rfl | hq'
  · simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, mul_one]
    refine lp.norm_le_of_forall_le hB fun j ↦ ?_
    rw [hw]
    split_ifs <;> simp [abs_of_nonneg, hB]
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq'
    refine le_of_eq ((Real.rpow_left_inj (norm_nonneg _) (by positivity) hr.ne').1 ?_)
    rw [lp.norm_sum_single hr, Finset.sum_const, nsmul_eq_mul,
      Real.mul_rpow hB (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
      inv_mul_cancel₀ hr.ne', Real.rpow_one, Real.norm_of_nonneg hB, mul_comm]

/-- **Finite sums of pieces with spectra in dyadic annuli.** Let `s : ℝ`, `a > 0` and `b : ℝ`.
There is `C`, depending only on `F`, `φ`, `a`, `b` and `s`, with the following property. Let
`1 ≤ p, q ≤ ∞`, and let `uⱼ ∈ Lᵖ`, `j ∈ t`, be finitely many functions whose Fourier transforms
vanish outside the closed ball of radius `2^j b` and on the open ball of radius `2^j a`. If
`2^{js} ‖uⱼ‖_p ≤ B` for every `j ∈ t`, then `∑_{j ∈ t} uⱼ` is an element of `\dot B^s_{p,q}` of
seminorm at most `C B N^{1/q}`, where `N` is the number of elements of `t`. A finite sum needs no
corrections with spectrum at the origin, unlike the series of
`TauCeti.HomogeneousBesovSpace.exists_hasSum_sub_toDistr_and_norm_le_of_annulus`. -/
theorem exists_toDistr_eq_sum_and_norm_le_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)] (t : Finset ℤ)
      (u : ℤ → Lp F p (volume : Measure E)) {B : ℝ}, 0 ≤ B →
      (∀ j ∈ t, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j ∈ t, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a))) →
      (∀ j ∈ t, 2 ^ (s * j) * ‖u j‖ ≤ B) →
      ∃ v : HomogeneousBesovSpace F φ s p q, v.toDistr = ∑ j ∈ t, (u j : 𝓢'(E, F)) ∧
        ‖v‖ ≤ C * (B * (t.card : ℝ) ^ q.toReal⁻¹) := by
  obtain ⟨C, hC⟩ := exists_hasSum_sub_toDistr_and_norm_le_of_annulus (F := F) φ s ha b
  refine ⟨max C 0, le_max_right _ _, fun {p} _ {q} _ t u B hB hb ha' hu ↦ ?_⟩
  have hzero (S : Set E) : IsVanishingOn (𝓕 ((0 : Lp F p (volume : Measure E)) : 𝓢'(E, F)) :
      𝓢'(E, F)) S := fun ψ _ ↦ by simp
  -- Extend the family by zero, and dominate its weighted norms by `B` on `t` and `0` off `t`.
  set u' : ℤ → Lp F p (volume : Measure E) := fun j ↦ if j ∈ t then u j else 0 with hu'
  obtain ⟨w, hwj, hwn⟩ := exists_lp_eq_ite_and_norm_le t hB q
  obtain ⟨v, Q, hQ, hsum, hvn⟩ := hC u' w
    (fun j ↦ by by_cases hj : j ∈ t <;> simp only [hu', hj, ite_true, ite_false, hb, hzero])
    (fun j ↦ by by_cases hj : j ∈ t <;> simp only [hu', hj, ite_true, ite_false, ha', hzero])
    fun j ↦ by
      rw [hwj]
      by_cases hj : j ∈ t
      · simpa only [hu', hj, ite_true] using hu j hj
      · simp [hu', hj]
  -- The corrections `Qⱼ` have no homogeneous blocks, so `v` has the blocks of `∑_{j ∈ t} uⱼ`.
  have hfin : HasSum (fun j ↦ (u' j : 𝓢'(E, F))) (∑ j ∈ t, (u j : 𝓢'(E, F))) := by
    have h : HasSum (fun j ↦ (u' j : 𝓢'(E, F))) (∑ j ∈ t, (u' j : 𝓢'(E, F))) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by simp [hu', hj]
    have ht : ∑ j ∈ t, (u' j : 𝓢'(E, F)) = ∑ j ∈ t, (u j : 𝓢'(E, F)) :=
      Finset.sum_congr rfl fun j hj ↦ by simp only [hu', hj, ite_true]
    rwa [ht] at h
  have hblock (k : ℤ) : homogeneousLittlewoodPaleyBlock F φ k (∑ j ∈ t, (u j : 𝓢'(E, F))) =
      v.block k := by
    rw [coe_block]
    refine (hfin.map (homogeneousLittlewoodPaleyBlock F φ k) (map_continuous _)).unique ?_
    refine (hsum.map (homogeneousLittlewoodPaleyBlock F φ k) (map_continuous _)).congr_fun
      fun j ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, map_sub,
      homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ (hQ j), sub_zero]
  obtain ⟨v', hv', hvn'⟩ := exists_toDistr_eq_and_norm_le_of_homogeneousLittlewoodPaleyBlock_eq
    (s := s) v.block (lp.toNorm v.weightedBlocks) hblock fun k ↦ by
      rw [lp.coe_toNorm, norm_weightedBlocks_apply]
  refine ⟨v', hv', hvn'.trans ?_⟩
  rw [lp.norm_toNorm, norm_weightedBlocks]
  calc ‖v‖ ≤ C * ‖w‖ := hvn
    _ ≤ max C 0 * (B * (t.card : ℝ) ^ q.toReal⁻¹) :=
        mul_le_mul (le_max_left _ _) hwn (norm_nonneg _) (le_max_right _ _)

end TauCeti.HomogeneousBesovSpace
