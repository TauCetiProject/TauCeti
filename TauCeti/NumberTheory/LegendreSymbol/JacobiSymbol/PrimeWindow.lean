/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ResidueClass
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.FiberSum
import TauCeti.NumberTheory.DirichletCharacter.PrimeCount
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ClassOfOne

/-!
# Jacobi sums over primes with an exceptional main term

To estimate `∑ J(p | s)` over primes in a residue class modulo `m`, split the sum across
reduced classes modulo `m * s`. The constant part of a prime-counting main term cancels for
odd squarefree `s > 1` coprime to `m`. The part proportional to a real character `χ` cancels
unless the product of `χ` and the lifted Jacobi character factors through `m`, equivalently
unless the two characters agree on the kernel of reduction. The sum of
the absolute errors in the finer residue classes bounds the remaining error.

The exceptional main term has the form of Gallagher's prime number theorem in progressions
(P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970),
329–339). The Jacobi-sum application is from L. Alpöge's formalization of the Riemann hypothesis
for Dirichlet L-functions, <https://github.com/leanprover-community/riemann-hypothesis>.
-/

public section

open Finset

namespace TauCeti

open scoped Classical in
/-- Sum the model `A - B * χ` of the prime counts against the Jacobi character in the finer
classes lying above one class modulo `m`. The constant term cancels; the coefficient of `-B`
is zero unless the product character is induced from level `m`. -/
theorem sum_jacobiChar_mul_exceptional_main_term {m s : ℕ} [NeZero m] [NeZero s]
    (hs : Odd s) (hs₁ : s ≠ 1) (hsq : Squarefree s) (hsm : s.Coprime m)
    (χ : DirichletCharacter ℝ (m * s)) (u : (ZMod (m * s))ˣ) (A B : ℝ) :
    let h := dvd_mul_right m s
    let J := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
    ∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u, J b * (A - B * χ b) =
      if (J * χ).FactorsThrough m then
        -B * ((#{b | ZMod.unitsMap h b = ZMod.unitsMap h u} : ℝ) * (J * χ) u) else 0 := by
  classical
  intro h J
  have hJ : ¬ J.FactorsThrough m := by
    intro hf
    obtain ⟨b, hb, hneg⟩ :=
      exists_mem_ker_unitsMap_changeLevel_jacobiChar_eq_neg_one ℝ hs hs₁ hsq hsm
    have hone := (DirichletCharacter.factorsThrough_iff_ker_unitsMap h).mp hf hb
    have := congrArg Units.val (MonoidHom.mem_ker.mp hone)
    norm_num [J, hneg] at this
  have hzero := J.sum_filter_unitsMap_eq_ite h u
  rw [ite_eq_right hJ] at hzero
  have hsum := (J * χ).sum_filter_unitsMap_eq_ite h u
  calc
    _ = A * (∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u, J b) -
        B * (∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u, (J * χ) b) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ ↦ by rw [MulChar.mul_apply]; ring
    _ = _ := by rw [hzero, mul_zero, zero_sub, hsum, mul_ite, mul_zero, neg_ite, neg_mul, neg_zero]

open scoped Classical in
/-- The Jacobi sum over the primes of `(y, x]` in a reduced class is within the sum of the
absolute finer-class count errors of its exceptional main term. Here `A` and `B` are the
principal and exceptional coefficients for the window before dividing by the totient.
The theorem also applies to a window containing primes dividing `s`, since their Jacobi
symbols vanish. -/
theorem abs_sum_primesLE_sdiff_jacobiSym_add_exceptional_le {m s : ℕ}
    [NeZero m] [NeZero s] (hs : Odd s) (hs₁ : s ≠ 1) (hsq : Squarefree s) (hsm : s.Coprime m)
    (χ : DirichletCharacter ℝ (m * s)) (u : (ZMod (m * s))ˣ) (A B : ℝ) {y x : ℝ}
    (hyx : ⌊y⌋₊ ≤ ⌊x⌋₊) :
    let h := dvd_mul_right m s
    let a := ZMod.unitsMap h u
    let J := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
    |(∑ p ∈ (Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊) with ((p : ℕ) : ZMod m) = (a : ZMod m),
        (jacobiSym p s : ℝ)) +
      (if (J * χ).FactorsThrough m then
        B / (m.totient : ℝ) * (J * χ) u else 0)| ≤
      ∑ b with ZMod.unitsMap h b = a,
        |(Chebyshev.primeCountAP (m * s) b x : ℝ) - (Chebyshev.primeCountAP (m * s) b y : ℝ) -
          (A / ((m * s).totient : ℝ) - B / ((m * s).totient : ℝ) * χ b)| := by
  classical
  intro h a J
  have hJ (p : ℕ) (hp : (p : ZMod m) = (a : ZMod m)) : J (p : ZMod (m * s)) = jacobiSym p s := by
    have hm := (ZMod.isUnit_iff_coprime p m).mp (hp ▸ a.isUnit)
    simp only [J, DirichletCharacter.changeLevel_natCast, Nat.coprime_mul_iff_right,
      jacobiChar_natCast]
    split_ifs with hc
    · rfl
    · have hps : ¬ p.Coprime s := fun hs ↦ hc ⟨hm, hs⟩
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr
        (by simpa only [Int.gcd_natCast_natCast] using hps), Int.cast_zero]
  have hsum := J.sum_primesLE_sdiff_filter_eq_sum_primeCountAP_sub h a hyx
  let T : ℝ := (m * s).totient
  have hcard : (#{b | ZMod.unitsMap h b = a} : ℝ) * (m.totient : ℝ) = T := by
    have hc : #{b | ZMod.unitsMap h b = a} = Nat.card (ZMod.unitsMap h).ker := by
      calc
        _ = Nat.card {b // ZMod.unitsMap h b = a} := by
          rw [Nat.card_eq_fintype_card]
          exact (Fintype.card_of_subtype _ (fun b ↦ by simp)).symm
        _ = _ := (ZMod.unitsMap h).card_fiber_eq_card_ker (a := u) rfl
    simpa only [T, ← Nat.cast_mul, hc] using
      congrArg (Nat.cast : ℕ → ℝ) (ZMod.card_ker_unitsMap_mul_totient h)
  have hcoef : B / T * (#{b | ZMod.unitsMap h b = a} : ℝ) = B / (m.totient : ℝ) := by
    have hm : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
    have hT : T ≠ 0 := by
      dsimp only [T]
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (m * s))).ne'
    exact (eq_div_iff hm).2 (by rw [mul_assoc, hcard, div_mul_cancel₀ _ hT])
  have hmodel : (∑ b with ZMod.unitsMap h b = a, J b * (A / T - B / T * χ b)) =
      if (J * χ).FactorsThrough m then
        -(B / T) * ((#{b | ZMod.unitsMap h b = a} : ℝ) * (J * χ) u) else 0 :=
    sum_jacobiChar_mul_exceptional_main_term hs hs₁ hsq hsm χ u (A / T) (B / T)
  have hnmodel : -(∑ b with ZMod.unitsMap h b = a, J b * (A / T - B / T * χ b)) =
      if (J * χ).FactorsThrough m then B / (m.totient : ℝ) * (J * χ) u else 0 := by
    rw [hmodel, neg_ite]
    simp only [neg_mul, neg_neg, neg_zero, ← mul_assoc, hcoef]
  rw [sum_congr rfl (fun p hp ↦ (hJ p (mem_filter.mp hp).2).symm), hsum, ← hnmodel,
    ← sub_eq_add_neg, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [mul_comm _ (J b), ← mul_sub, abs_mul]
  let ρ := (Units.coeHom ℝ).comp J.toUnitHom
  have hb : ‖ρ b‖ = 1 := (ρ.isOfFinOrder (isOfFinOrder_of_finite b)).norm_eq_one
  have habs : |J b| = 1 := by
    simpa only [ρ, MonoidHom.comp_apply, Units.coeHom_apply, MulChar.coe_toUnitHom,
      Real.norm_eq_abs] using hb
  rw [habs, one_mul]

end TauCeti
