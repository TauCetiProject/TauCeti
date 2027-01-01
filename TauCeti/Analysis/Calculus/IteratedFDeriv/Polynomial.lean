/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Derivatives of homogeneous polynomials

A continuous `k`-multilinear map `f`, restricted to the diagonal, is the homogeneous polynomial
`x ↦ f (x, …, x)` of degree `k`. Its `N`-th iterated derivative is bounded by
`k! / (k - N)! ‖f‖ ‖x‖ ^ (k - N)`
(`ContinuousMultilinearMap.norm_iteratedFDeriv_comp_diagonal_le`), and the iterated derivatives of
every order above `k` vanish identically
(`ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal_eq_zero`). The basic example is
the product `x ↦ ∏ⱼ ℓⱼ x` of `k` continuous linear maps with values in a normed commutative
algebra (`TauCeti.iteratedFDeriv_prod_eq_zero`), such as the symbol `∏ⱼ i ⟪ξ, vⱼ⟫` of the
directional derivative `∂_{v₁} ⋯ ∂_{vₖ}`, which is a polynomial of degree `k` in the frequency `ξ`.
At its degree, the `k`-th derivative of the power `x ↦ (L x) ^ k` of a continuous linear form `L`
takes the value `k! ∏ᵢ L mᵢ` on `(m₁, …, mₖ)` (`TauCeti.iteratedFDeriv_pow_apply`).
-/

public section

open scoped ContDiff

variable {𝕜 E F A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Derivatives of a homogeneous polynomial.** The `N`-th iterated derivative of the restriction
`x ↦ f (x, …, x)` of a continuous `k`-multilinear map `f` to the diagonal is bounded by
`k! / (k - N)! ‖f‖ ‖x‖ ^ (k - N)`, where the falling factorial `k! / (k - N)!` is `0` for
`N > k`. -/
theorem ContinuousMultilinearMap.norm_iteratedFDeriv_comp_diagonal_le {k : ℕ}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin k ↦ E) F) (N : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 N (fun x ↦ f fun _ ↦ x) x‖ ≤
      k.descFactorial N * ‖f‖ * ‖x‖ ^ (k - N) := by
  -- The diagonal map `x ↦ (x, …, x)` is linear of norm at most `1`.
  let L : E →L[𝕜] (Fin k → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id 𝕜 E
  have hLx (y : E) : ‖L y‖ ≤ ‖y‖ := by
    have h : L y = fun _ ↦ y := by ext; simp [L]
    rw [h]
    exact pi_norm_const_le y
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y ↦ by simpa using hLx y
  have hf : (fun x ↦ f fun _ ↦ x) = f ∘ L := funext fun x ↦ by simp [L]
  rw [hf, L.iteratedFDeriv_comp_right f.contDiff x (i := N) (by exact_mod_cast le_top)]
  calc _ ≤ ‖iteratedFDeriv 𝕜 N f (L x)‖ * ∏ _ : Fin N, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv 𝕜 N f (L x)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) <| by
          rw [Finset.prod_const]
          exact pow_le_one₀ (norm_nonneg _) hL
    _ ≤ k.descFactorial N * ‖f‖ * ‖L x‖ ^ (k - N) := by
        simpa only [Fintype.card_fin] using f.norm_iteratedFDeriv_le N (L x)
    _ ≤ k.descFactorial N * ‖f‖ * ‖x‖ ^ (k - N) := by gcongr; exact hLx x

/-- **Derivatives of a homogeneous polynomial above its degree vanish.** The restriction
`x ↦ f (x, …, x)` of a continuous `k`-multilinear map `f` to the diagonal has vanishing iterated
derivatives of every order `N > k`. -/
theorem ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal_eq_zero {k N : ℕ}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin k ↦ E) F) (hN : k < N) :
    iteratedFDeriv 𝕜 N (fun x ↦ f fun _ ↦ x) = 0 :=
  funext fun x ↦ norm_le_zero_iff.1 <| (f.norm_iteratedFDeriv_comp_diagonal_le N x).trans_eq <| by
    simp [Nat.descFactorial_eq_zero_iff_lt.2 hN]

namespace TauCeti

variable [NormedCommRing A] [NormedAlgebra 𝕜 A]

/-- **Derivatives of a product of linear maps above its degree vanish.** The product
`x ↦ ∏ⱼ ℓⱼ x` of `k` continuous linear maps `ℓⱼ : E →L[𝕜] A` into a normed commutative algebra
has vanishing iterated derivatives of every order `N > k`. -/
theorem iteratedFDeriv_prod_eq_zero {k N : ℕ} (ℓ : Fin k → E →L[𝕜] A) (hN : k < N) :
    iteratedFDeriv 𝕜 N (fun x ↦ ∏ j, ℓ j x) = 0 := by
  have h := ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin k) A).compContinuousLinearMap
    ℓ).iteratedFDeriv_comp_diagonal_eq_zero hN
  simpa using h

/-- **The top derivative of a power of a linear form.** The `k`-th derivative of
`x ↦ (L x) ^ k`, for a continuous linear form `L`, takes the value `k! ∏ᵢ L mᵢ` on
`(m₁, …, mₖ)`, at every point. -/
theorem iteratedFDeriv_pow_apply (L : E →L[𝕜] 𝕜) (k : ℕ) (x : E) (m : Fin k → E) :
    iteratedFDeriv 𝕜 k (fun x ↦ L x ^ k) x m = k.factorial * ∏ i, L (m i) := by
  have h := L.iteratedFDeriv_comp_right (f := fun t : 𝕜 ↦ t ^ k) (n := ∞) (by fun_prop) x
    (i := k) (by exact_mod_cast le_top)
  simp only [Function.comp_def] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_pow]
  simp [Nat.descFactorial_self, mul_comm]

end TauCeti
