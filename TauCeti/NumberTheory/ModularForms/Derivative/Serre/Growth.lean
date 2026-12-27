/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian

import TauCeti.NumberTheory.ModularForms.Derivative.Basic

/-!
# Exponential growth of Serre iterates and Wronskians

Changing-weight Serre iteration preserves uniform exponential bounds at imaginary infinity,
including bounds with negative rates. The Wronskian inherits the sum of the component rates.
-/

public noncomputable section

open Asymptotics Matrix UpperHalfPlane
open scoped BigOperators Manifold

namespace TauCeti

/-- The actual Serre-jet determinant preserves the sum of the original component rates,
including exponential decay. -/
theorem isBigO_modularWronskian_exp {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    modularWronskian k F =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((∑ i, C i) * z.im) := by
  classical
  have hjet (i : Fin r) (n : ℕ) :
      serreIter k n (F i) =O[atImInfty] fun z => Real.exp (C i * z.im) := by
    induction n with
    | zero => simpa using hgrowth i
    | succ n ih =>
        rw [serreIter_succ]
        exact isBigO_exp_serreDerivative (k + 2 * n) (mdifferentiable_serreIter (hF i) k n) ih
  let T : Equiv.Perm (Fin r) → ℍ → ℂ := fun σ z =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, serreIter k i.val (F (σ i)) z
  have hterm (σ : Equiv.Perm (Fin r)) :
      T σ =O[UpperHalfPlane.atImInfty] fun z => Real.exp ((∑ i, C i) * z.im) := by
    have hp : (fun z => ∏ i : Fin r, serreIter k i.val (F (σ i)) z) =O[
        UpperHalfPlane.atImInfty] fun z => Real.exp ((∑ i, C (σ i)) * z.im) := by
      simpa only [← Real.exp_sum, ← Finset.sum_mul, Finset.prod_apply] using
        Asymptotics.IsBigO.finsetProd
          (fun (i : Fin r) (_ : i ∈ Finset.univ) => hjet (σ i) i.val)
    rw [Equiv.sum_comp σ C] at hp
    simpa [T] using hp.const_mul_left (((Equiv.Perm.sign σ : ℤ) : ℂ))
  have hsum := Asymptotics.IsBigO.fun_sum (s := Finset.univ) (fun σ _ => hterm σ)
  apply hsum.congr_left
  intro z
  simp [modularWronskian_apply, T, Matrix.det_apply']

end TauCeti
