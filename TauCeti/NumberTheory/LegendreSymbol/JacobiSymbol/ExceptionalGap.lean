/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ModulusRefinement
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ClassOfOne

/-!
# Non-depletion when a Jacobi exceptional term survives

In a reduced class modulo `m`, the exceptional term of the prime count refined to `m * s`
can survive Jacobi averaging only if its character agrees with the Jacobi character on the
kernel of reduction. It therefore cannot descend to `m`. By fine-level uniqueness, a coarse
exceptional zero then lies below the fine cutoff, giving the full coarse prime-counting scale
for large enough endpoints.

This is the non-depletion argument in L. Alpöge's formalization of Dirichlet GRH
(<https://github.com/leanprover-community/riemann-hypothesis>), for prime-counting estimates
of the form in Gallagher, *A large sieve density estimate near σ = 1* (1970).
-/

public section

namespace TauCeti

open DirichletCharacter

/-- If the exceptional Jacobi correction survives refinement from `m` to `m * s`, the coarse
window has unit depletion factor at an endpoint `U` with `log(m * s) / c ≤ log U`.
The fine character is real-valued as in the prime-count formula and the exceptional-pair
hypothesis uses its complexification. Only uniqueness at the finer modulus is required. -/
theorem one_le_gap_mul_log_of_jacobi_correction {m s : ℕ} [NeZero m] [NeZero s]
    (hs : Odd s) (hs₁ : s ≠ 1) (hsq : Squarefree s) (hsm : s.Coprime m)
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℝ (m * s)} {c γ β U : ℝ}
    (hχ : χ.IsExceptionalPair c γ) (hψ : IsExceptionalPair (ψ.ringHomComp Complex.ofRealHom) c β)
    (huniq : Set.Subsingleton {p : DirichletCharacter ℂ (m * s) × ℝ | p.1.IsExceptionalPair c p.2})
    (hJψ : ((jacobiChar ℝ s).changeLevel (dvd_mul_left s m) * ψ).FactorsThrough m)
    (hU : Real.log (m * s : ℕ) / c ≤ Real.log U) : 1 ≤ (1 - γ) * Real.log U := by
  let d : m ∣ m * s := dvd_mul_right m s
  have hno (φ : DirichletCharacter ℂ (m * s)) (hφ : φ.IsExceptionalPair c γ) :
      ¬ φ.FactorsThrough m := by
    intro hdesc
    have he : φ = ψ.ringHomComp Complex.ofRealHom :=
      congrArg Prod.fst (huniq (x := (φ, γ)) (y := (_, β)) hφ hψ)
    have hψdesc := (factorsThrough_ringHomComp_iff ψ Complex.ofRealHom Complex.ofReal_injective).mp
      (he ▸ hdesc)
    apply not_factorsThrough_changeLevel_jacobiChar (R := ℝ) (by norm_num) hs hs₁ hsq hsm
    refine (factorsThrough_iff_ker_unitsMap d).2 fun u hu ↦ ?_
    have h₁ := (factorsThrough_iff_ker_unitsMap d).mp hJψ hu
    have h₂ : ψ u = 1 := by
      simpa [Units.ext_iff] using (factorsThrough_iff_ker_unitsMap d).mp hψdesc hu
    simpa [Units.ext_iff, MulChar.mul_apply, h₂] using h₁
  exact (hχ.min_one_gap_mul_log_eq_one d hno hU).ge.trans (min_le_right ..)

end TauCeti
