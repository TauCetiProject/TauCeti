/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.SlopeLedger
public import Mathlib.Analysis.Convex.Combination
import TauCeti.NumberTheory.ThetaLift.ChainErrorBudget
import TauCeti.NumberTheory.ThetaLift.SlopeSpread

/-!
# The pointwise Frobenius Riesz bound from a theta-chain slope ledger

A two-word comparison controls the spread of the corrected maximal slopes above their
rank-weighted mean. This absorbs the logarithmic penalty from the frame inequality. The
slope ledger and the error budget then give an upper bound for the actual Frobenius Riesz
remainder of one translate, before taking the mean over translates.

The ledger and its error terms follow Levent Alpöge's
`Formalism.LFunctionChainParameters.WeightedSlopeBounds.each_unit_bound_statement` and
`Formalism.LFunctionChainParameters.LChain.errX5at_le` in
[`LevelOfCongruence.lean`][level] and [`PChain.lean`][chain], respectively.

[level]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean
[chain]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/PChain.lean
-/

public section

open Finset TauCeti
open scoped BigOperators

namespace MonoidHom

open scoped Classical in
/-- The per-translate Frobenius Riesz remainder of a theta chain is bounded by the scale factor
`x ^ (3 * ε)` times its combined top-place and per-lift budgets. Here `J` indexes the steps,
`S` the top places and `W` the words. At `τ`, the prime sum reads its caps via
`g ↦ partner τ * g`. For a quadratic `q` and `q (partner τ) ≠ 1`, this sends the prime-sum
coset into the kernel where the main term reads its caps.

The size parameters are the reference top weight `a₀`, the row unit `b`, the cap scale `b'`,
and the initial rank `k`. The per-lift budgets are `B` and `N`, `X` is the extra colength, and
`La` is the logarithmic size bound for rank matching and division. The scale assumptions
allow the constants and logarithmic terms to be absorbed into the power of `x`.

The source and divided-source slopes are `src` and `divided`, with their respective maximal
slopes `srcMax` and `divMax`. The gains `gain` and `bulk` are common to all words. The two-word
bound compares source slopes corrected by the combined type cost and pairing height `cost`.
The frame inequality uses the rank-weighted mean `mean`, the spread `spread` and slope range
`H`; `D` is the inverse good-row fraction and `F` the combined frame defect. The hypotheses on
source, division, level, type, frame, and local gains are separate inequalities; the conclusion
does not assume any pre-budgeted bound for the frame penalty. -/
theorem sub_sum_frobeniusRieszMainTerm_re_le_of_slope_ledger
    {n : ℕ} [NeZero n] {G ι κ ω : Type*} [Group G] [Fintype G]
    (f : (ZMod n)ˣ →* G) (q : G →* ℂˣ) (J : Finset ι) (S : Finset κ) (W : Finset ω)
    (a : κ → ℝ) (w : ι → G → ℝ) (partner : κ → G)
    (rank : ω → ℕ) (hrank : 0 < ∑ u ∈ W, rank u)
    {src srcMax divided divMax height typeCost loss logLevel : ω → ℝ}
    {x ε c C a₀ b b' k La B N X D F rd target gain bulk logType : ℝ}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hC : 0 ≤ C) (hb : 1 ≤ b) (hba : b ≤ a₀)
    (hBN : 0 ≤ B + N) (hN : 0 ≤ N) (hD₀ : 0 ≤ D) (hD : D ≤ 2) (hF : F * x ^ c ≤ 6)
    (hrd : rd ≠ 0) (hw : ∀ j ∈ J, ∀ g ∈ q.ker, w j g ≠ 0)
    (hLa : La ≤ 2 * x ^ ε) (hlogk : Real.log k ≤ x ^ ε)
    (hb' : k * b' ≤ a₀) (hX : X ≤ a₀) (hlog : Real.log (1 + x ^ c) ≤ (1 + c) * x ^ ε)
    (hlarge : 200 * (1 + C) * (1 + c) ≤ x ^ ε) :
    let P : ℝ := S.card
    let m : ℝ := J.card
    let A := ∑ τ ∈ S, a τ
    let logPeriod := Real.eulerMascheroniConstant + Real.log (2 * Real.pi / rd) -
      (logDeriv (PrimitiveDirichletCharacter.of
        (MulChar.ofUnitHom (q.comp f))).character.LFunction 1).re
    let stirling := m * ∑ τ ∈ S, (a τ * Real.log (a τ) - a τ - a τ * logPeriod)
    let level := ∑ j ∈ J, 𝔼 g with q g = 1, Real.log (w j g * rd / (2 * Real.pi))
    let sourceLoss := C * (P * m * b + P * m ^ 2 * (a₀ / k + b') * x ^ ε + X) + 1
    let cost := fun u ↦ typeCost u + height u
    let mean := W.centerMass (fun u ↦ (rank u : ℝ)) (fun u ↦ divided u - height u)
    let hW : W.Nonempty := nonempty_of_ne_empty (by rintro rfl; simp at hrank)
    let spread := W.sup' hW (fun u ↦ divMax u - height u) - mean
    let H := x ^ c * b
    let primeSum := ∑ j ∈ J, ∑ τ ∈ S,
      2 * f.frobeniusRieszSum (univ.filter fun g ↦ q g ≠ 1) (fun g ↦ w j (partner τ * g)) (a τ)
    0 ≤ A → A ≤ 2 * P * a₀ → m * b ≤ a₀ → m ≤ k →
    (∀ u ∈ W, src u + gain + bulk - typeCost u - loss u ≤ divided u) →
    (∀ u ∈ W, rank u ≠ 0 → - (C * P * a₀ * La * (1 + m / k)) ≤ src u) →
    (∀ u ∈ W, divided u ≤ divMax u) →
    (∀ u ∈ W, divMax u ≤ srcMax u + gain + bulk - typeCost u) →
    (∀ u ∈ W, ∀ v ∈ W, (srcMax u - cost u) - (src v - cost v) ≤
      C * P * a₀ * La * (2 + m / k) + C * m * B + C * A * Real.log k) →
    (∀ u ∈ W, rank u ≠ 0 → target + height u - bulk ≤
      stirling - A * logLevel u + C * P * a₀ * La + C * m * (B + N) * x ^ ε) →
    (∀ u ∈ W, rank u ≠ 0 → level + m * logType - C * (La + m ^ 2 * La / k) ≤ logLevel u) →
    (∀ u ∈ W, rank u ≠ 0 → typeCost u ≤ A * (m * logType) + C * m * B) →
    (∀ u ∈ W, loss u ≤ sourceLoss) →
    mean - D * (4 * spread * Real.log (1 + H / spread) + F * H) ≤ target →
    primeSum - gain ≤ C * P * m * b →
    primeSum - ∑ j ∈ J, ∑ τ ∈ S, (f.frobeniusRieszMainTerm q (w j) (a τ)).re ≤
      x ^ (3 * ε) * (P * a₀ * (1 + m ^ 2 / k) + m * (B + N)) := by
  intro P m A logPeriod stirling level sourceLoss cost mean hW spread H primeSum
    hA₀ hA hmb hmk hsrc hsrc₀ hdivMax₀ hdivMax hcross hdiv hlevel htype hloss hframe hlocal
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa only [primeSum, P, hS, sum_empty, sum_const_zero, sub_zero, card_empty, Nat.cast_zero,
      zero_mul, zero_add] using mul_nonneg (Real.rpow_nonneg hx (3 * ε))
        (mul_nonneg (Nat.cast_nonneg J.card) hBN)
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · have ha₀ : 0 ≤ a₀ := zero_le_one.trans (hb.trans hba)
    simpa only [primeSum, m, hJ, sum_empty, sub_self, card_empty, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, mul_one, zero_mul]
      using mul_nonneg (Real.rpow_nonneg hx (3 * ε))
        (mul_nonneg (Nat.cast_nonneg S.card) ha₀)
  have hm : 0 < m := Nat.cast_pos.mpr hJ.card_pos
  let U := C * P * a₀ * La * (2 + m / k) + C * m * B + C * A * Real.log k + sourceLoss
  have hmass : 0 < ∑ u ∈ W, (rank u : ℝ) := by exact_mod_cast hrank
  -- Absorb the type cost and pairing height into the source slopes before comparing words.
  have hus : spread ∈ Set.Icc 0 U := by
    simpa only [spread, mean, U, sub_zero, add_zero] using thetaChainSlopeSpread_mem_Icc
      (d := fun u ↦ (rank u : ℝ)) (μ := fun u ↦ src u - cost u)
      (μMax := fun u ↦ srcMax u - cost u) (ν := fun u ↦ divided u - height u)
      (νMax := fun u ↦ divMax u - height u) (cost := fun _ ↦ 0) (height := fun _ ↦ 0)
      (gain := gain + bulk)
      (T := 0) (V := 0) (fun _ _ ↦ Nat.cast_nonneg _) hmass
      (fun u hu ↦ sub_le_sub_right (hdivMax₀ u hu) _)
      (fun u hu ↦ by dsimp only [cost]; linarith only [hsrc u hu])
      (fun u hu ↦ by dsimp only [cost]; linarith only [hdivMax u hu])
      hcross (by simp) (by simp) hloss
  have hpen := thetaChainFramePenalty_le hus.1 hus.2 (Real.rpow_nonneg hx c)
    (zero_le_one.trans hb) hD₀ (F := F)
  have havg : (∑ u ∈ W, (rank u : ℝ) * (divided u - height u)) / (∑ u ∈ W, (rank u : ℝ)) -
      (D * 4 * Real.log (1 + x ^ c) * (U + b) + D * (F * x ^ c) * b) ≤ target := by
    simpa only [mean, Finset.centerMass, smul_eq_mul, div_eq_inv_mul] using
      sub_le_sub_left hpen mean |>.trans hframe
  have hbound := f.sub_sum_frobeniusRieszMainTerm_re_le_of_slope_bounds q J S W a w
    rank hrank hrd hw hA₀ (fun u hu _ ↦ hsrc u hu) hsrc₀ hdiv hlevel htype
    (fun u hu _ ↦ hloss u hu) havg hlocal
  have hP : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast Nat.succ_le_of_lt hS.card_pos
  have hbudget := thetaChainErrorBudget_le (m := m) hx hc hC hP hb hba (Nat.cast_nonneg _)
    (hm.trans_le hmk) hA₀ hBN hN hD₀ hD hF hLa hlogk hA hmb hmk hb' hX hlog hlarge
  exact hbound.trans (by linarith only [hbudget])

end MonoidHom
