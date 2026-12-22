/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Second derivatives of products at a common second-order zero

Let `g` be `C²` at `a` and vanish there together with its derivative, and let `φ` be `C²` at `a`.
In the second-order product rule (`TauCeti.fderiv_fderiv_mul_apply`)

`D²(φ g) = φ D²g + g D²φ + Dφ ⊗ Dg + Dg ⊗ Dφ`

every term but the first vanishes at `a`, so `D²(φ g)(a) = φ(a) D²g(a)`. For a finite sum
`∑ₖ φₖ gₖ` of such products the second derivative at `a` is therefore `∑ₖ φₖ(a) D²gₖ(a)`
(`TauCeti.fderiv_fderiv_sum_mul_of_eq_zero`): the factors `φₖ` enter only through their values at
`a`. This is how second derivatives prescribed locally are glued by a partition of unity.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The second-order product rule at a common second-order zero.** If every `g k` is `C²` at `a`
and vanishes there together with its derivative, and every `φ k` is `C²` at `a`, then the second
derivative of `∑ₖ φₖ gₖ` at `a` is `∑ₖ φₖ(a) D²gₖ(a)`. -/
theorem fderiv_fderiv_sum_mul_of_eq_zero {ι : Type*} (s : Finset ι) {φ g : ι → E → 𝕜} {a : E}
    (hφ : ∀ k ∈ s, ContDiffAt 𝕜 2 (φ k) a) (hg : ∀ k ∈ s, ContDiffAt 𝕜 2 (g k) a)
    (hg0 : ∀ k ∈ s, g k a = 0) (hdg : ∀ k ∈ s, fderiv 𝕜 (g k) a = 0) :
    fderiv 𝕜 (fderiv 𝕜 (fun y ↦ ∑ k ∈ s, φ k y * g k y)) a =
      ∑ k ∈ s, φ k a • fderiv 𝕜 (fderiv 𝕜 (g k)) a := by
  have hfun : (fun y ↦ ∑ k ∈ s, φ k y * g k y) = ∑ k ∈ s, φ k * g k := by
    ext y
    simp
  rw [hfun, fderiv_fderiv_sum (u := fun k ↦ φ k * g k) fun k hk ↦ (hφ k hk).mul (hg k hk)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  ext v w
  rw [fderiv_fderiv_mul_apply (hφ k hk) (hg k hk), hg0 k hk, hdg k hk]
  simp

end TauCeti
