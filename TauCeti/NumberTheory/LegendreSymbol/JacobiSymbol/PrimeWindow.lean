/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ResidueClass
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.PrimeCount
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ClassOfOne

/-!
# Jacobi sums over primes with an exceptional main term

To estimate `∑ J(p | s)` over primes in a residue class modulo `m`, split the sum across
reduced classes modulo `m * s` and compare the finer prime counts with a model
`A / φ(m s) - B / φ(m s) * χ` for a real character `χ`. For odd squarefree `s > 1` coprime to
`m`, the lifted Jacobi character does not factor through `m`, so the constant part of the model
cancels. The part proportional to `χ` cancels unless the product of `χ` and the lifted Jacobi
character factors through `m`, equivalently unless the two characters agree on the kernel of
reduction. The sum of the absolute errors in the finer residue classes bounds the remaining
error. This is the case `ψ = J(· | s)` of
`DirichletCharacter.abs_sum_primesLE_sdiff_filter_add_ite_le`.

The exceptional main term has the form of Gallagher's prime number theorem in progressions
(P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970),
329–339). The Jacobi-sum application is from L. Alpöge's formalization of the Riemann hypothesis
for Dirichlet L-functions, <https://github.com/leanprover-community/riemann-hypothesis>.
-/

public section

open Finset

namespace TauCeti

open scoped Classical in
/-- The Jacobi sum over the primes of `(y, x]` in a reduced class is within the sum of the
absolute finer-class count errors of its exceptional main term. Here `A` and `B` are the
principal and exceptional coefficients for the window before dividing by the totient, and the
added `if` term is the exceptional main term, which survives only when the product of `χ` and
the lifted Jacobi character factors through `m`. The theorem also applies to a window containing
primes dividing `s`, since their Jacobi symbols vanish. -/
theorem abs_sum_primesLE_sdiff_filter_jacobiSym_add_ite_le {m s : ℕ}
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
    rw [DirichletCharacter.changeLevel_natCast_eq_ite_coprime_div,
      Nat.mul_div_cancel _ (NeZero.pos s), ite_eq_left hm, jacobiChar_natCast]
  rw [sum_congr rfl (fun p hp ↦ (hJ p (mem_filter.mp hp).2).symm)]
  exact DirichletCharacter.abs_sum_primesLE_sdiff_filter_add_ite_le h
    (not_factorsThrough_changeLevel_jacobiChar (by norm_num) hs hs₁ hsq hsm) χ u A B hyx

end TauCeti
