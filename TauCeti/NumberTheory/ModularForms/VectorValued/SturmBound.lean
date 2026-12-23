/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.SturmBound

/-!
# Sturm comparison of vector-valued forms with a congruence kernel

Let `Γ ≤ SL₂(ℤ)`, let `ρ : Γ → GL_ι(ℂ)` be a finite-dimensional representation and let
`F : ℍ → ℂ^ι` satisfy `F ∣[k] γ = ρ(γ) F` componentwise for `γ ∈ Γ`, with holomorphic components
of at most exponential growth at every cusp. If `ρ` is trivial on a subgroup `Γ' ≤ Γ`, each
component of `F` is a scalar weak form of weight `k` on `Γ'`
(`TauCeti.VectorValuedModularForm.isWeakForm_apply`). For `Γ' = Γ(N)` this reduces equality of
two such forms to finitely many scalar Laurent coefficients
(`TauCeti.VectorValuedModularForm.eq_of_sturm_bound`). The kernel containment is a hypothesis,
proved independently for the representation at hand.

The scalar input is the Sturm test for weak forms on `Γ(N)`,
`TauCeti.IsWeakForm.eq_zero_of_sturm_bound`, applied to each component of `F - G`. Here `Δᵐ` is a
power of the discriminant clearing the poles of the components, and
`B = ⌊max 0 ((k + 12 m) [SL₂(ℤ) : Γ(N)]) / 12⌋` is the Sturm bound in weight `k + 12 m` (so
`B = 0` when `k + 12 m < 0`).

## Main declarations

* `TauCeti.VectorValuedModularForm.isWeakForm_apply`: on a subgroup where the representation is
  trivial, the components are scalar weak forms.
* `TauCeti.VectorValuedModularForm.eq_of_sturm_bound`: two vector-valued forms for a
  representation trivial on `Γ(N)` agree once all components of their difference have their poles
  cleared by `Δᵐ` at every cusp and their Laurent coefficients at `i∞` agree from `-m N` up to
  `B - m N`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §2.
* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, Definition 7.3.1.
-/

public section

open UpperHalfPlane ModularForm CongruenceSubgroup Asymptotics Matrix
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Manifold

namespace TauCeti

variable {k : ℤ}

namespace VectorValuedModularForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)}

/-- **Components on the kernel are scalar weak forms.** Let `F : ℍ → ℂ^ι` have holomorphic
components of at most exponential growth at every cusp and satisfy `F ∣[k] γ = ρ(γ) F`
componentwise for `γ ∈ Γ`. If `ρ` is trivial on `Γ' ≤ Γ`, every component of `F` is a weak form
of weight `k` on `Γ'`. -/
theorem isWeakForm_apply {Γ' : Subgroup SL(2, ℤ)} (ρ : Γ →* GL ι ℂ) (hΓ' : Γ' ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Γ' → ρ γ = 1) {F : ℍ → ι → ℂ}
    (hhol : ∀ j, MDiff (fun τ ↦ F τ j))
    (haut : ∀ (γ : Γ) (τ : ℍ) (j : ι),
      ((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ = ((ρ γ).val *ᵥ F τ) j)
    (hgrowth : ∀ (j : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty] fun τ : ℍ ↦ Real.exp (C * τ.im))
    (j : ι) : IsWeakForm Γ' k fun τ ↦ F τ j where
  mdifferentiable := hhol j
  slash_eq γ hγ := by
    funext τ
    simpa [hker ⟨γ, hΓ' hγ⟩ hγ] using haut ⟨γ, hΓ' hγ⟩ τ j
  exists_isBigO_exp := hgrowth j

/-- **Sturm comparison of vector-valued forms with a congruence kernel.** Let `ρ : Γ → GL_ι(ℂ)` be
trivial on `Γ(N) ≤ Γ`, and let `F, G : ℍ → ℂ^ι` satisfy `F ∣[k] γ = ρ(γ) F` and
`G ∣[k] γ = ρ(γ) G` componentwise for `γ ∈ Γ`, with holomorphic components of at most
exponential growth at every cusp. Suppose that every component of `(F - G) Δᵐ` is bounded at every
cusp, and put `B = ⌊max 0 ((k + 12 m) [SL₂(ℤ) : Γ(N)]) / 12⌋`, so `B = 0` when `k + 12 m < 0`.
If the Laurent coefficients of each component of `F` and `G` at `i∞`, in `q_N = exp (2 π i τ / N)`,
agree at every index `ℓ` with `-m N ≤ ℓ ≤ B - m N`, then `F = G`. -/
theorem eq_of_sturm_bound {N : ℕ} [NeZero N] (m : ℕ) (ρ : Γ →* GL ι ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1) {F G : ℍ → ι → ℂ}
    (hFhol : ∀ j, MDiff (fun τ ↦ F τ j)) (hGhol : ∀ j, MDiff (fun τ ↦ G τ j))
    (hFaut : ∀ (γ : Γ) (τ : ℍ) (j : ι),
      ((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ = ((ρ γ).val *ᵥ F τ) j)
    (hGaut : ∀ (γ : Γ) (τ : ℍ) (j : ι),
      ((fun z ↦ G z j) ∣[k] (γ : SL(2, ℤ))) τ = ((ρ γ).val *ᵥ G τ) j)
    (hFgrowth : ∀ (j : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty] fun τ : ℍ ↦ Real.exp (C * τ.im))
    (hGgrowth : ∀ (j : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ G τ j) ∣[k] g) =O[atImInfty] fun τ : ℍ ↦ Real.exp (C * τ.im))
    (hpole : ∀ (j : ι) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ F τ j - G τ j) * discriminant ^ m) ∣[k + 12 * (m : ℤ)] g))
    (hcoeff : ∀ (j : ι) (ℓ : ℤ), -(m : ℤ) * N ≤ ℓ →
      ℓ ≤ ((((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12 : ℕ) : ℤ) - m * N →
      (laurentQExpansion N fun τ ↦ F τ j).coeff ℓ =
        (laurentQExpansion N fun τ ↦ G τ j).coeff ℓ) :
    F = G := by
  funext τ j
  have hF := isWeakForm_apply ρ hΓ hker hFhol hFaut hFgrowth j
  have hG := isWeakForm_apply ρ hΓ hker hGhol hGaut hGgrowth j
  have h0 := (hF.sub hG).eq_zero_of_sturm_bound m (hpole j) fun ℓ hℓ hℓ' ↦ by
    rw [laurentQExpansion_sub hF.meromorphicAt_cuspFunction_level
      hG.meromorphicAt_cuspFunction_level, HahnSeries.coeff_sub, hcoeff j ℓ hℓ hℓ', sub_self]
  exact sub_eq_zero.mp (congrFun h0 τ)

end VectorValuedModularForm

end TauCeti
