/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian

import TauCeti.NumberTheory.ModularForms.Derivative.Basic

/-!
# Exponential growth of Serre-iterate determinants and Wronskians

If each row function `F i` is holomorphic and satisfies an exponential upper bound
`O(exp (C i * im z))` at imaginary infinity, then the determinant of a square matrix of
changing-weight Serre iterates `serreIter k (c j) (F i)`, for arbitrary column orders `c`,
satisfies the upper bound with rate `∑ i, C i`. The modular Wronskian is the case of consecutive
columns. These rates are upper bounds, which may be negative, not exact growth rates.
-/

public noncomputable section

open Asymptotics Matrix UpperHalfPlane
open scoped BigOperators Manifold

namespace TauCeti

/-- If each holomorphic row function `F i` satisfies the exponential upper bound
`O(exp (C i * im z))`, then the determinant of the matrix of Serre iterates
`serreIter k (c j) (F i)`, for arbitrary column orders `c`, satisfies the upper bound with rate
`∑ i, C i`. Negative rates are allowed. -/
theorem isBigO_det_serreIter_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℂ)
    (F : ι → ℍ → ℂ) (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) (c : ι → ℕ) (C : ι → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C i * z.im)) :
    (fun z => (Matrix.of fun i j => serreIter k (c j) (F i) z).det) =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((∑ i, C i) * z.im) := by
  let T : Equiv.Perm ι → ℍ → ℂ := fun σ z =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, serreIter k (c i) (F (σ i)) z
  have hterm (σ : Equiv.Perm ι) :
      T σ =O[UpperHalfPlane.atImInfty] fun z => Real.exp ((∑ i, C i) * z.im) := by
    have hp : (fun z => ∏ i, serreIter k (c i) (F (σ i)) z) =O[
        UpperHalfPlane.atImInfty] fun z => Real.exp ((∑ i, C (σ i)) * z.im) := by
      simpa only [← Real.exp_sum, ← Finset.sum_mul, Finset.prod_apply] using
        Asymptotics.IsBigO.finsetProd
          (fun (i : ι) (_ : i ∈ Finset.univ) =>
            isBigO_exp_serreIter k (c i) (hF (σ i)) (hgrowth (σ i)))
    rw [Equiv.sum_comp σ C] at hp
    simpa [T] using hp.const_mul_left (((Equiv.Perm.sign σ : ℤ) : ℂ))
  have hsum := Asymptotics.IsBigO.fun_sum (s := Finset.univ) (fun σ _ => hterm σ)
  apply hsum.congr_left
  intro z
  simp [T, Matrix.det_apply']

/-- If each holomorphic component `F i` satisfies the exponential upper bound
`O(exp (C i * im z))`, then the modular Wronskian satisfies the upper bound with rate
`∑ i, C i`. Negative rates are allowed. -/
theorem isBigO_modularWronskian_exp {r : ℕ} (k : ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) (C : Fin r → ℝ)
    (hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C i * z.im)) :
    modularWronskian k F =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((∑ i, C i) * z.im) := by
  rw [funext (modularWronskian_apply k F)]
  exact isBigO_det_serreIter_exp k F hF (fun j => (j : ℕ)) C hgrowth

end TauCeti
