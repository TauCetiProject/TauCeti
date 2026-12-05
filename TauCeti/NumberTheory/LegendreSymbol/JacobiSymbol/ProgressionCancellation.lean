/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.PrimeWindow
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Rpow
import TauCeti.NumberTheory.Chebyshev.PrimeCountAP.Window
import TauCeti.NumberTheory.Chebyshev.RefinedProgressions
import TauCeti.NumberTheory.MulChar.Real

/-!
# Relative cancellation of Jacobi sums on prime windows

Relative prime-counting estimates in the refined residue classes bound the error in a
Jacobi-weighted prime count by a multiple of the *observed* coarse window count. An exceptional
term survives only when the exceptional character agrees with the Jacobi character on the kernel
of reduction. When the coarse count is not depleted, the surviving term costs a relative error
of order `U^(β - 1)`, where `β` is the exponent in the refined main term.

This is the relative-error argument in Levent Alpöge's
[formalization of Dirichlet GRH](https://github.com/leanprover-community/riemann-hypothesis),
using the shape of the progression estimates in P. X. Gallagher, *A large sieve density
estimate near σ = 1*, Invent. Math. 11 (1970), 329–339. The endpoint estimates are inputs here.
-/

public section

open Chebyshev DirichletCharacter Filter Finset Real TauCeti.Real

namespace TauCeti

open scoped Classical in
/-- Relative endpoint errors in the refined classes modulo `m * s` give a relative bound for
the Jacobi sum on the coarse prime window `(L, U]`. If the product of the Jacobi character and
`χ` descends to `m`, pay at most `|B U - B L| / φ(m)` for the exceptional term, where `B` is its
coefficient before totient normalization. -/
theorem abs_sum_primesLE_sdiff_filter_jacobiSym_le_of_relative_error {m s : ℕ}
    [NeZero m] [NeZero s] (hs : Odd s) (hs₁ : s ≠ 1) (hsq : Squarefree s) (hsm : s.Coprime m)
    (χ : DirichletCharacter ℝ (m * s)) (a : (ZMod m)ˣ) (A B : ℝ → ℝ)
    {L U ε : ℝ} (hLU : L ≤ U) (hε : 0 ≤ ε) (hε₁ : ε < 1) :
    let h := dvd_mul_right m s
    let J := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
    let E := fun (x : ℝ) (b : ZMod (m * s)) ↦
      (A x - B x * χ b) / ((m * s).totient : ℝ)
    let P := (Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊L⌋₊).filter
      (fun p : ℕ ↦ (p : ZMod m) = (a : ZMod m))
    2 * (primeCountAP m a L : ℝ) ≤ primeCountAP m a U →
    (∀ x ∈ ({L, U} : Set ℝ), ∀ b : (ZMod (m * s))ˣ, ZMod.unitsMap h b = a →
      |(primeCountAP (m * s) b x : ℝ) - E x b| ≤ ε * E x b) →
    |∑ p ∈ P, (jacobiSym p s : ℝ)| ≤ 3 * ε / (1 - ε) * P.card +
      (if (J * χ).FactorsThrough m then |B U - B L| / (m.totient : ℝ) else 0) := by
  classical
  intro h J E P hsmall hest
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective h a
  let S := (univ : Finset (ZMod (m * s))ˣ).filter (fun b ↦ ZMod.unitsMap h b = a)
  let C := S.map ⟨Units.val, Units.val_injective⟩
  have hC : ∀ b ∈ C, ZMod.castHom h (ZMod m) b = (a : ZMod m) := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
    exact (ZMod.unitsMap_val h v).symm.trans (congrArg Units.val (mem_filter.mp hv).2)
  have hFine (x : ℝ) (hx : x ∈ ({L, U} : Set ℝ)) :
      ∀ b ∈ C, |(primeCountAP (m * s) b x : ℝ) - E x b| ≤ ε * E x b := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
    exact hest x hx v (mem_filter.mp hv).2
  have herr := sum_abs_primeCountAP_sub_le_mul_window_of_relative h hC hε hε₁ le_rfl hsmall
    (hFine L (by simp)) (hFine U (by simp))
  have hcard : (P.card : ℝ) = (primeCountAP m a U : ℝ) - primeCountAP m a L :=
    card_filter_primesLE_sdiff_eq_primeCountAP_sub m a hLU
  have hmain := abs_sum_primesLE_sdiff_filter_jacobiSym_add_ite_le hs hs₁ hsq hsm χ u
    (A U - A L) (B U - B L) (Nat.floor_mono hLU)
  dsimp only at hmain
  rw [hu] at hmain
  let t := if (J * χ).FactorsThrough m then (B U - B L) / (m.totient : ℝ) * (J * χ) u else 0
  have hnorm : |t| = if (J * χ).FactorsThrough m then |B U - B L| / (m.totient : ℝ) else 0 := by
    have hunit : |(J * χ) u| = 1 := by
      simpa only [Real.norm_eq_abs] using MulChar.norm_apply_unit (J * χ) u
    unfold t
    split_ifs <;> simp only [abs_mul, abs_div, hunit, mul_one, Nat.abs_cast, abs_zero]
  rw [← hnorm, hcard]
  have htriangle := abs_add_le ((∑ p ∈ P, (jacobiSym p s : ℝ)) + t) (-t)
  rw [add_neg_cancel_right, abs_neg] at htriangle
  refine htriangle.trans (add_le_add_left (hmain.trans ?_) _)
  -- Subtracting the endpoint models gives the model for the window.
  unfold C at herr
  rw [Finset.sum_map] at herr
  refine le_trans (sum_le_sum fun b _ ↦ ?_) herr
  have hsub := abs_add_le ((primeCountAP (m * s) b U : ℝ) - E U b)
    (-((primeCountAP (m * s) b L : ℝ) - E L b))
  rw [abs_neg] at hsub
  convert hsub using 2
  dsimp only [E]
  ring

open scoped Classical in
/-- On a sufficiently large square-root window, a Jacobi sum is bounded relative to the
observed number of primes in its coarse class: the relative error is `3ε / (1 - ε)`, plus at
most `24 * |v| * U^(β - 1)` if the exceptional term survives, where `v` scales the fine
correction. The coarse endpoint estimates may include a correction with exponent `γ`; only
when there is a nonzero surviving term and a positive coarse correction is a non-depletion
margin `1 ≤ (1 - γ) * log U` needed.
A zero coefficient models the absence of an exceptional term at either level. -/
theorem eventually_abs_sum_primesLE_sdiff_filter_jacobiSym_le_of_relative_error :
    ∀ᶠ U : ℝ in atTop, ∀ {m s : ℕ} [NeZero m] [NeZero s], Odd s → s ≠ 1 →
      Squarefree s → s.Coprime m → ∀ (χ : DirichletCharacter ℝ (m * s)) (a : (ZMod m)ˣ),
      ∀ {ε β γ v w : ℝ}, 0 ≤ ε → ε < 1 → 1 / 2 ≤ β →
        γ ∈ Set.Icc (1 / 2 : ℝ) 1 → w ≤ 1 →
      let h := dvd_mul_right m s
      let J := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
      let E := fun x : ℝ ↦ (logIntegral x - w * logIntegral (x ^ γ)) / (m.totient : ℝ)
      let F := fun (x : ℝ) (b : (ZMod (m * s))ˣ) ↦
        (logIntegral x - (v * logIntegral (x ^ β)) * χ b) / ((m * s).totient : ℝ)
      let P := (Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊).filter
        (fun p : ℕ ↦ (p : ZMod m) = (a : ZMod m))
      E U - E U / 5 ≤ (primeCountAP m a U : ℝ) →
      (primeCountAP m a √U : ℝ) ≤ E √U + E √U / 5 →
      (∀ x ∈ ({√U, U} : Set ℝ), ∀ b : (ZMod (m * s))ˣ, ZMod.unitsMap h b = a →
        |(primeCountAP (m * s) b x : ℝ) - F x b| ≤ ε * F x b) →
      ((J * χ).FactorsThrough m → v ≠ 0 → 0 < w → 1 ≤ (1 - γ) * log U) →
      |∑ p ∈ P, (jacobiSym p s : ℝ)| ≤
        (3 * ε / (1 - ε) + (if (J * χ).FactorsThrough m then 24 * |v| * U ^ (β - 1) else 0)) *
          P.card := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_abs_logIntegral_rpow_sub_logIntegral_sqrt_rpow_le,
    eventually_two_mul_primeCountAP_sqrt_le_of_relative_error (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_le_card_primeCountAP_window_of_relative_error (by norm_num : (0 : ℝ) < 1 / 2)]
    with U hU hinc hsmall hcount
  intro m s hm hs hsOdd hs₁ hsq hsm χ a ε β γ v w hε hε₁ hβ hγ hw h J E F P hhi hlo hfine hnd
  have hbound : |∑ p ∈ P, (jacobiSym p s : ℝ)| ≤ 3 * ε / (1 - ε) * P.card +
      (if (J * χ).FactorsThrough m then
        |v * logIntegral (U ^ β) - v * logIntegral ((√U) ^ β)| / (m.totient : ℝ) else 0) :=
    abs_sum_primesLE_sdiff_filter_jacobiSym_le_of_relative_error hsOdd hs₁ hsq hsm χ a
      logIntegral (fun x ↦ v * logIntegral (x ^ β)) (sqrt_le_self_iff.mpr (Or.inr hU)) hε hε₁
      (hsmall m a γ hγ w hw hhi hlo) hfine
  refine hbound.trans ?_
  by_cases hsurvives : (J * χ).FactorsThrough m
  · simp only [hsurvives, ite_true, add_mul]
    apply add_le_add_right
    by_cases hv : v = 0
    · simp [hv]
    have hsize := hcount m a γ hγ w hw hhi hlo
    have hfactor : (if 0 < w then min 1 ((1 - γ) * log U) else 1) = 1 := by
      split_ifs with hwpos
      · exact min_eq_left (hnd hsurvives hv hwpos)
      · rfl
    rw [hfactor, one_mul] at hsize
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ (|v| * (6 * U ^ (β - 1) * (U / log U))) / (m.totient : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hinc β hβ) (abs_nonneg _))
          (Nat.cast_nonneg _)
      _ = (24 * |v| * U ^ (β - 1)) * (U / (4 * log U * (m.totient : ℝ))) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
  · simp [hsurvives]

end TauCeti
