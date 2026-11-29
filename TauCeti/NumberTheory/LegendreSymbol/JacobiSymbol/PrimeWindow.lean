/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ResidueClass
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.ReductionFiber
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ClassOfOne

/-!
# Jacobi-weighted prime counts on a residue class

On a window `(L, U]`, split the prime count of a reduced class modulo `m` into the unit
classes modulo `m * s` and weight them by the Jacobi symbol of denominator `s`. The common
main term cancels. The exceptional term survives exactly when the exceptional character
agrees with the Jacobi character on the kernel of unit reduction.

This is the finite summation step in the quadratic twist selection argument of Levent Alpöge's
[Dirichlet GRH formalization](https://github.com/leanprover-community/riemann-hypothesis),
with the relative prime-counting main terms of P. X. Gallagher, *A large sieve density
estimate near σ = 1*, Invent. Math. 11 (1970), 329–339.
-/

public section

open Finset

namespace TauCeti

open scoped Classical in
/-- The weighted sum of fine progression main terms over the unit lifts of `a`. The common
term `A / φ(ms)` cancels. The exceptional term involving `B` is projected onto the characters
that agree with the Jacobi character on the reduction kernel, with normalization `1 / φ(m)`. -/
theorem sum_jacobiChar_mul_progression_main_term {m s : ℕ} [NeZero m] [NeZero s]
    (hs : Odd s) (hs1 : s ≠ 1) (hsq : Squarefree s) (hsm : s.Coprime m)
    (a : (ZMod m)ˣ) (χ : DirichletCharacter ℝ (m * s)) (A B : ℝ) :
    let ψ := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
    (∑ b ∈ univ.filter (fun b ↦ ZMod.unitsMap (dvd_mul_right m s) b = a),
      ψ b * ((A - χ b * B) / ((m * s).totient : ℝ))) =
      if h : (ψ * χ).FactorsThrough m then -(h.χ₀ a * B / (m.totient : ℝ)) else 0 := by
  classical
  dsimp only
  let ψ := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
  let S := univ.filter (fun b ↦ ZMod.unitsMap (dvd_mul_right m s) b = a)
  have hψ : ¬ ψ.FactorsThrough m := by
    intro h
    obtain ⟨u, hu, hval⟩ := exists_mem_ker_unitsMap_changeLevel_jacobiChar_eq_neg_one ℝ
      hs hs1 hsq hsm
    have hquad : ψ.IsQuadratic := (jacobiChar_isQuadratic (R := ℝ)).changeLevel (dvd_mul_left s m)
    have hprod : (ψ * 1).FactorsThrough m := by rwa [mul_one]
    have hval' : (1 : DirichletCharacter ℝ (m * s)) u = ψ u :=
      ((DirichletCharacter.mul_factorsThrough_iff_eqOn_unitsMap_ker _ hquad.sq_eq_one
        (dvd_mul_right m s)).mp hprod) hu
    rw [MulChar.one_apply_coe, hval] at hval'
    norm_num at hval'
  have hN : ((m * s).totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos (m * s))).ne'
  have h₁ := ψ.sum_unitsMap_fiber_div_totient (dvd_mul_right m s) a hN
  have h₂ := (ψ * χ).sum_unitsMap_fiber_div_totient (dvd_mul_right m s) a hN
  rw [dite_eq_right hψ] at h₁
  calc
    _ = (∑ b ∈ S, ψ b) / ((m * s).totient : ℝ) * A -
        (∑ b ∈ S, (ψ * χ) b) / ((m * s).totient : ℝ) * B := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sum_mul, sum_mul, sum_div, sum_div,
        ← sum_sub_distrib]
      exact sum_congr rfl fun b _ ↦ by rw [MulChar.mul_apply]; ring
    _ = _ := by rw [h₁, h₂]; split_ifs <;> ring

open scoped Classical in
/-- The Jacobi sum over the primes in a reduced class in `(L, U]` is the sum of the
fine progression counts, weighted by the lifted Jacobi character. A prime dividing `s`
needs no separate correction: its Jacobi symbol is zero. -/
theorem sum_jacobiSym_primeWindow_eq {m s : ℕ} [NeZero m] [NeZero s]
    (a : (ZMod m)ˣ) {L U : ℝ} (hLU : L ≤ U) :
    (∑ p ∈ (Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊L⌋₊).filter
        (fun p : ℕ ↦ (p : ZMod m) = a), (jacobiSym p s : ℝ)) =
      ∑ b ∈ univ.filter (fun b ↦ ZMod.unitsMap (dvd_mul_right m s) b = a),
        (jacobiChar ℝ s).changeLevel (dvd_mul_left s m) b *
          ((Chebyshev.primeCountAP (m * s) b U : ℝ) - Chebyshev.primeCountAP (m * s) b L) := by
  classical
  let ψ := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
  let T := Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊L⌋₊
  calc
    _ = ∑ p ∈ T.filter (fun p : ℕ ↦ (p : ZMod m) = a), ψ p := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hm : p.Coprime m := (ZMod.isUnit_iff_coprime p m).mp
        ((mem_filter.mp hp).2 ▸ a.isUnit)
      by_cases hs : p.Coprime s
      · rw [DirichletCharacter.changeLevel_natCast_of_coprime _ _ (hm.mul_right hs),
          jacobiChar_natCast]
      · have hJ : jacobiSym p s = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr
          (by simpa only [Int.gcd_natCast_natCast] using hs)
        rw [hJ, Int.cast_zero, ψ.map_nonunit]
        exact fun hu ↦ hs (((ZMod.isUnit_iff_coprime p (m * s)).mp hu).coprime_dvd_right
          (dvd_mul_left s m))
    _ = _ := by
      rw [ψ.sum_filter_natCast_eq_sum_unitsMap_fiber (dvd_mul_right m s) a T]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_comm, Chebyshev.primeCountAP_def, Chebyshev.primeCountAP_def]
      congr 1
      have hsub := filter_subset_filter (fun p : ℕ ↦ (p : ZMod (m * s)) = b)
        (Nat.primesLE_mono (Nat.floor_mono hLU))
      have hfilter : T.filter (fun p : ℕ ↦ (p : ZMod (m * s)) = b) =
          ((Nat.primesLE ⌊U⌋₊).filter fun p : ℕ ↦ (p : ZMod (m * s)) = b) \
          ((Nat.primesLE ⌊L⌋₊).filter fun p : ℕ ↦ (p : ZMod (m * s)) = b) := by
        ext p
        simp only [T, mem_filter, mem_sdiff]
        tauto
      rw [hfilter, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]

open scoped Classical in
/-- Transfer absolute errors for fine progression counts on `(L, U]` to the Jacobi sum on
that window. The only main term retained is the descended product of the exceptional and
Jacobi characters. The errors add with no enlargement of their sum. -/
theorem abs_sum_jacobiSym_primeWindow_add_exceptional_le {m s : ℕ} [NeZero m] [NeZero s]
    (hs : Odd s) (hs1 : s ≠ 1) (hsq : Squarefree s) (hsm : s.Coprime m)
    (a : (ZMod m)ˣ) (χ : DirichletCharacter ℝ (m * s)) {L U : ℝ} (hLU : L ≤ U)
    (A B : ℝ) (E : (ZMod (m * s))ˣ → ℝ)
    (herr : ∀ b : (ZMod (m * s))ˣ, ZMod.unitsMap (dvd_mul_right m s) b = a →
      |(Chebyshev.primeCountAP (m * s) b U : ℝ) - Chebyshev.primeCountAP (m * s) b L -
        (A - χ b * B) / ((m * s).totient : ℝ)| ≤ E b) :
    let ψ := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
    |(∑ p ∈ (Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊L⌋₊).filter
        (fun p : ℕ ↦ (p : ZMod m) = a), (jacobiSym p s : ℝ)) +
      (if h : (ψ * χ).FactorsThrough m then h.χ₀ a * B / (m.totient : ℝ) else 0)| ≤
      ∑ b ∈ univ.filter (fun b ↦ ZMod.unitsMap (dvd_mul_right m s) b = a), E b := by
  classical
  dsimp only
  let ψ := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
  let S := univ.filter (fun b ↦ ZMod.unitsMap (dvd_mul_right m s) b = a)
  let mainTerm := fun b : (ZMod (m * s))ˣ ↦ (A - χ b * B) / ((m * s).totient : ℝ)
  have hmain := sum_jacobiChar_mul_progression_main_term hs hs1 hsq hsm a χ A B
  have hneg : (if h : (ψ * χ).FactorsThrough m then h.χ₀ a * B / (m.totient : ℝ) else 0) =
      -(∑ b ∈ S, ψ b * mainTerm b) := by
    rw [hmain]
    split_ifs <;> ring
  rw [sum_jacobiSym_primeWindow_eq a hLU, hneg, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb ↦ ?_)
  rw [← mul_sub, abs_mul]
  have hψ : |ψ b| ≤ 1 := by
    rw [changeLevel_jacobiChar_apply_units]
    exact_mod_cast Int.abs_le_one_iff.mpr (jacobiSym.trichotomy _ _)
  exact (mul_le_of_le_one_left (abs_nonneg _) hψ).trans (herr b (mem_filter.mp hb).2)

end TauCeti
