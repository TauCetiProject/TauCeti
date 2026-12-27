/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Convergence
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Power
import Mathlib.Order.Filter.Finite
import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses

/-!
# The cyclicity theorem for max-plus matrices

Let `A` be a square max-plus matrix over an Archimedean ordered field whose pattern of finite
entries is irreducible, let `μ` be its maximum cycle mean and `σ` its critical cyclicity. The
cyclicity theorem says that the max-plus powers of `A` are eventually periodic with period `σ`
up to the shift by `σ • μ`: `mpPow A (k + σ) = σ • μ + mpPow A k` entrywise for all large `k`
(`Matrix.eventually_mpPow_add_criticalCyclicity`). Together with `Matrix.criticalCyclicity_dvd`,
the exponents `p` with `mpPow A (k + p) = p • μ + mpPow A k` for all large `k` are exactly the
multiples of `σ` (`Matrix.criticalCyclicity_dvd_iff_eventually_mpPow_add_eq`).

After subtracting `μ`, the power `B = mpPow A σ` has maximum cycle mean `0` and critical cyclicity
`1`, so each finite entry of its spectral projector is eventually the corresponding entry of the
powers of `B` (`Matrix.eventually_mpPow_apply_eq_spectralProjector`). The other entries of the
powers of `B` are all `⊥`. Indeed, the indices fall into the cyclic classes of the pattern of `A`,
whose number divides `σ`, so a finite entry of a power of `B` joins two indices of one class.
Every class contains a critical node, which joins them through the spectral projector of `B`.
Hence `mpPow B (M + 1) = mpPow B M` for some `M`, and the powers of `A` repeat with period `σ`
from `σ * M` on.

## References

* J. van der Woude and G. J. Olsder, On a proof of the general version of the spectral theorem in
  max-plus algebra, *Proceedings of the 44th IEEE Conference on Decision and Control*, 2005,
  Theorem 5.1, p. 7806, with the proof of §§V–VIII, pp. 7806–7809.
* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Theorem 3.112, p. 150, and the proof of
  Theorem 3.112, p. 151.
-/

public section

open Filter

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {A : Matrix n n (WithBot R)}

/-- For an irreducible pattern, a finite entry `(i, j)` of a power of `mpPow A σ`, with `σ` the
critical cyclicity, is a finite entry of the spectral projector of `mpPow A σ`: the indices `i`
and `j` lie in one cyclic class of the pattern, and a critical node of that class joins them. -/
private theorem spectralProjector_mpPow_criticalCyclicity_apply_ne_bot
    (hA : A.mpPattern.IsIrreducible) {m : ℕ} {i j : n}
    (h : A.mpPow (A.criticalCyclicity * m) i j ≠ ⊥) :
    (A.mpPow A.criticalCyclicity).spectralProjector i j ≠ ⊥ := by
  have : Nonempty n := ⟨i⟩
  have hσ : A.criticalCyclicity ≠ 0 := criticalCyclicity_pos.ne'
  -- Label the indices by the cyclic classes of the pattern, whose number `ρ` divides `σ`.
  obtain ⟨c, -, hc, -⟩ := exists_cyclicClasses hA i
  have : NeZero (A.mpPattern.period i) := NeZero.of_pos (period_mem_Icc hA i).1
  obtain ⟨d, hd⟩ := period_mpPattern_dvd_criticalCyclicity hA i
  have hlabel {k : ℕ} {u v : n} (huv : A.mpPow k u v ≠ ⊥) : c v = c u + k :=
    eq_add_of_pow_apply_pos A.mpPattern_apply_nonneg hc
      ((A.mpPow_ne_bot_iff_pow_mpPattern_pos k u v).mp huv)
  have hij : c j = c i := by
    rw [hlabel h, hd, mul_assoc, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  -- Following critical arcs from a critical node leads to a critical node `s` of the class of `i`.
  obtain ⟨s₀, hs₀⟩ :=
    exists_isCriticalNode_iff_cycleMeans_nonempty.mpr (cycleMeans_nonempty_of_isIrreducible hA)
  have hℓ := (c i - c s₀ - 1).val.succ_ne_zero
  obtain ⟨s, hs⟩ := isCriticalNode_iff.mp ((isCriticalNode_mpPow_iff hℓ).mpr hs₀)
  have hscrit : A.IsCriticalNode s :=
    (isCriticalNode_mpPow_iff hℓ).mp (isCriticalNode_iff_exists_isCriticalArc.mpr ⟨s₀, hs⟩)
  have hsi : c s = c i := by
    rw [hlabel hs.apply_ne_bot, Nat.cast_succ, ZMod.natCast_zmod_val]
    ring
  -- Two indices of one class are joined by walks of every large length divisible by `σ`.
  have hreach {u v : n} (huv : c u = c v) : (A.mpPow A.criticalCyclicity).kleenePlus u v ≠ ⊥ := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_pos_pow_period_mul_apply hA hc huv)
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hσ (by rw [hd, h0, mul_zero])
    refine (kleenePlus_apply_ne_bot_iff _ u v).mpr ⟨M + 1, M.succ_pos, ?_⟩
    rw [← mpPow_mul, mpPow_ne_bot_iff_pow_mpPattern_pos, hd, mul_assoc]
    exact hM _ ((Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ hd0))
  exact ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨hreach hsi.symm, hreach (hsi.trans hij.symm)⟩)
    (kleenePlus_add_kleenePlus_le_spectralProjector ((isCriticalNode_mpPow_iff hσ).mpr hscrit) i j)

/-- The normalized case of `Matrix.eventually_mpPow_add_criticalCyclicity`: for an irreducible
pattern and maximum cycle mean `0`, some power `mpPow A N` equals `mpPow A (N + σ)`. -/
private theorem exists_mpPow_add_criticalCyclicity_eq [Archimedean R]
    (hA : A.mpPattern.IsIrreducible) (h0 : IsGreatest A.cycleMeans 0) :
    ∃ N, A.mpPow (N + A.criticalCyclicity) = A.mpPow N := by
  have hσ : A.criticalCyclicity ≠ 0 := criticalCyclicity_pos.ne'
  have hB0 : IsGreatest (A.mpPow A.criticalCyclicity).cycleMeans 0 := by
    simpa using (A.isGreatest_cycleMeans_mpPow_iff hσ 0).mpr h0
  have hentry (i j : n) : ∀ᶠ m in atTop, (A.mpPow A.criticalCyclicity).mpPow (m + 1) i j =
      (A.mpPow A.criticalCyclicity).mpPow m i j := by
    by_cases hQ : (A.mpPow A.criticalCyclicity).spectralProjector i j = ⊥
    · -- Off the spectral projector, every power of `mpPow A σ` vanishes.
      have hbot (m : ℕ) : (A.mpPow A.criticalCyclicity).mpPow m i j = ⊥ := by
        by_contra hm
        exact spectralProjector_mpPow_criticalCyclicity_apply_ne_bot hA (m := m)
          (by rwa [mpPow_mul]) hQ
      exact Eventually.of_forall fun m ↦ by rw [hbot, hbot]
    · have h := eventually_mpPow_apply_eq_spectralProjector hB0
        (criticalCyclicity_mpPow_criticalCyclicity_eq_one A) hQ
      filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with m hm hm1
      rw [hm1, hm]
  obtain ⟨M, hM⟩ := (eventually_all.mpr fun i ↦ eventually_all.mpr (hentry i)).exists
  refine ⟨A.criticalCyclicity * M, ?_⟩
  rw [← mul_add_one, mpPow_mul, mpPow_mul]
  exact Matrix.ext hM

/-- **The cyclicity theorem.** Over an Archimedean ordered field, if the pattern of finite entries
of `A` is irreducible, `μ` is the maximum cycle mean and `σ` the critical cyclicity, then
`mpPow A (k + σ) = σ • μ + mpPow A k` entrywise for all large `k`. The critical cyclicity is
positive (`Matrix.criticalCyclicity_pos`). -/
theorem eventually_mpPow_add_criticalCyclicity [Archimedean R]
    (hA : A.mpPattern.IsIrreducible) {μ : R} (hμ : IsGreatest A.cycleMeans μ) :
    ∀ᶠ k in atTop, A.mpPow (k + A.criticalCyclicity) =
      (A.mpPow k).map (· + ((A.criticalCyclicity • μ : R) : WithBot R)) := by
  -- Normalize: `A` is `A'` with `μ` added to every entry, and `A'` has maximum cycle mean `0`.
  set A' := A.map (· + ((-μ : R) : WithBot R))
  obtain ⟨N, hN⟩ := exists_mpPow_add_criticalCyclicity_eq (A := A')
    (by rwa [mpPattern_map_add]) (isGreatest_cycleMeans_map_add_neg hμ)
  rw [criticalCyclicity_map_add] at hN
  have hpow (k : ℕ) : A.mpPow k = (A'.mpPow k).map (· + k • (μ : WithBot R)) := by
    rw [← mpPow_map_add]
    congr
    ext i j
    simp [A', add_assoc, ← WithBot.coe_add]
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [hpow, hpow, A'.mpPow_add_eq_of_le hN hk]
  ext i j
  simp only [map_apply, add_nsmul, add_assoc, WithBot.coe_nsmul]

/-- Over an Archimedean ordered field, for an irreducible pattern of finite entries and maximum
cycle mean `μ`, the eventual periods of the max-plus powers are exactly the multiples of the
critical cyclicity: `mpPow A (k + p) = p • μ + mpPow A k` for all large `k` if and only if the
critical cyclicity divides `p`. -/
theorem criticalCyclicity_dvd_iff_eventually_mpPow_add_eq [Archimedean R]
    (hA : A.mpPattern.IsIrreducible) {μ : R} (hμ : IsGreatest A.cycleMeans μ) {p : ℕ} :
    A.criticalCyclicity ∣ p ↔
      ∀ᶠ k in atTop, A.mpPow (k + p) = (A.mpPow k).map (· + ((p • μ : R) : WithBot R)) := by
  refine ⟨?_, criticalCyclicity_dvd⟩
  rintro ⟨t, rfl⟩
  induction t with
  | zero =>
    refine Eventually.of_forall fun k ↦ ?_
    ext i j
    simp
  | succ t ih =>
    filter_upwards [ih, (tendsto_add_atTop_nat (A.criticalCyclicity * t)).eventually
      (eventually_mpPow_add_criticalCyclicity hA hμ)] with k hk hk'
    rw [mul_add_one, ← add_assoc, hk', hk]
    ext i j
    simp only [map_apply, add_nsmul, add_assoc, WithBot.coe_add]

end Matrix
