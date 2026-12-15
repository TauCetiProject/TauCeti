/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Testing class-sum pairings with delta forms in inner product spaces

Pointwise information about a level form `f` of unimodular character `χ` can be read from its
weighted class-sum pairings with delta forms. For an invariant inner product, the delta form of
`v` with the character `χ` itself pairs with `f` to `⟪v, f x⟫`
(`doubleCosetClassSum_inner_deltaForm`), the case `P = innerₛₗ 𝕜`, `σ = conj` of
`doubleCosetClassSum_pairing_deltaForm`. Consequently the Riesz vector of any continuous
functional `ℓ` recovers `ℓ (f x)`, in particular the coordinates of `f x` in any basis with
continuous coordinate functionals (every basis in finite dimension), even at a nonfree level,
and an orthonormal basis gives a Parseval formula for `‖f x‖²`. Invariance of the inner product
is only needed on the pairs actually tested.

## Provenance

* The delta-form pairing is the argument of `New.Data.integral_lastPathConjDelta_mul`, applied
  downstream in `New.Data.exists_span_short_lifts_eq_top`, both in
  `grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #49271](https://github.com/TauCetiProject/TauCeti/pull/49271).
-/

public section

open ComplexConjugate Module
open scoped InnerProductSpace

namespace TauCeti

variable {G 𝕜 V : Type*} [Group G] {Γ K : Subgroup G} {x : G} {f : G → V}
  [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [SMul Γ V] {χ : K →* 𝕜}

/-- **Testing with an inner product.** For an inner product `Γ`-invariant on `(v, f x)` and a
unimodular character `χ`, the weighted class sum of `⟪δ_{x,v}, f⟫` for the delta form with the
character `χ` is `⟪v, f x⟫`. -/
theorem doubleCosetClassSum_inner_deltaForm [Finite (mackeySubgroup x K Γ)] (v : V)
    (hΓ : ∀ γ : Γ, ⟪γ • v, γ • f x⟫_𝕜 = ⟪v, f x⟫_𝕜) (hχ : ∀ k, ‖χ k‖ = 1)
    (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x) :
    doubleCosetClassSum Γ K (fun g ↦ ⟪deltaForm Γ χ x v g, f g⟫_𝕜) = ⟪v, f x⟫_𝕜 :=
  doubleCosetClassSum_pairing_deltaForm (innerₛₗ 𝕜) v hΓ
    (fun k ↦ by simp [RCLike.conj_mul, hχ k]) hf

/-- Recover the value of a continuous functional `ℓ` at `f x` by testing against the delta form
of the Riesz vector of `ℓ`. For `ℓ` a continuous coordinate functional of a basis (every basis in
finite dimension) this recovers the coordinates of `f x`; the basis need not be orthonormal. -/
theorem doubleCosetClassSum_inner_deltaForm_eq_apply [Finite (mackeySubgroup x K Γ)]
    [CompleteSpace V] (ℓ : StrongDual 𝕜 V)
    (hΓ : ∀ γ : Γ, ⟪γ • (InnerProductSpace.toDual 𝕜 V).symm ℓ, γ • f x⟫_𝕜 =
      ⟪(InnerProductSpace.toDual 𝕜 V).symm ℓ, f x⟫_𝕜)
    (hχ : ∀ k, ‖χ k‖ = 1) (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x) :
    doubleCosetClassSum Γ K (fun g ↦
      ⟪deltaForm Γ χ x ((InnerProductSpace.toDual 𝕜 V).symm ℓ) g, f g⟫_𝕜) = ℓ (f x) := by
  rw [doubleCosetClassSum_inner_deltaForm _ hΓ hχ hf, InnerProductSpace.toDual_symm_apply]

/-- **Parseval** for the weighted class-sum tests at `x`: the squared norm of the value is the
sum of the squared norms of its pairings with the delta forms of an orthonormal basis. -/
theorem sum_sq_norm_doubleCosetClassSum_inner_deltaForm [Finite (mackeySubgroup x K Γ)]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 V)
    (hΓ : ∀ (i : ι) (γ : Γ), ⟪γ • b i, γ • f x⟫_𝕜 = ⟪b i, f x⟫_𝕜) (hχ : ∀ k, ‖χ k‖ = 1)
    (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x) :
    ∑ i, ‖doubleCosetClassSum Γ K (fun g ↦ ⟪deltaForm Γ χ x (b i) g, f g⟫_𝕜)‖ ^ 2 =
      ‖f x‖ ^ 2 := by
  simp only [fun i ↦ doubleCosetClassSum_inner_deltaForm (b i) (hΓ i) hχ hf]
  exact b.sum_sq_norm_inner_right (f x)

end TauCeti
