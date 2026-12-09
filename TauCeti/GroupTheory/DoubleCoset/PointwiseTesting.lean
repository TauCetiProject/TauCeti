/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Testing class-sum pairings with delta forms

Pointwise information about a level form `f` of weight `χ` can be read from its weighted class-sum
pairings with delta forms. The probes may live in their own space `W` with their own `Γ`-action.
For a `Γ`-invariant bilinear pairing `P` of probes with values, the delta form of a probe `v` with
the inverse character `χ'` (`χ' k * χ k = 1`) pairs with `f` to `P v (f x)`
(`doubleCosetClassSum_pairing_deltaForm`). For an invariant inner product
and a unimodular `χ`, the delta form of `v` in the weight `χ` itself pairs to `⟪v, f x⟫`
(`doubleCosetClassSum_inner_deltaForm`).

Consequently, probes representing the coordinate functionals of any basis recover the coordinates
of `f x`, even at a nonfree level, and an orthonormal basis gives a Parseval formula for `‖f x‖²`.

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

variable {G 𝕜 V W : Type*} [Group G] {Γ K : Subgroup G} {x : G} {f : G → V}

section Pairing

variable {R M : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] [AddCommGroup M] [Module R M] [Module ℚ M] [SMul Γ V] [SMul Γ W] {χ χ' : K →* R}

/-- **Testing with a bilinear pairing.** Let `P` be a `Γ`-invariant pairing of probes `W` with
values `V`, and `f` a form of character `χ` at `x`. The weighted class sum of `P` applied to the
delta form of a probe `v` with the inverse character `χ'` and to `f` is `P v (f x)`. -/
theorem doubleCosetClassSum_pairing_deltaForm [Finite (mackeySubgroup x K Γ)]
    (P : W →ₗ[R] V →ₗ[R] M) (hP : ∀ (γ : Γ) w u, P (γ • w) (γ • u) = P w u)
    (hχ : ∀ k, χ' k * χ k = 1) (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x)
    (v : W) :
    doubleCosetClassSum Γ K (fun g ↦ P (deltaForm Γ χ' x v g) (f g)) = P v (f x) := by
  refine doubleCosetClassSum_deltaForm x v (fun g ↦ (P.flip (f g)).toAddMonoidHom)
    fun γ k ↦ ?_
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, hf, map_smul,
    LinearMap.smul_apply, hP, smul_smul, hχ, one_smul]

end Pairing

variable [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [SMul Γ V] {χ : K →* 𝕜}

/-- **Testing with an inner product.** For a `Γ`-invariant inner product and a unimodular weight
`χ`, the weighted class sum of `⟪δ_{x,v}, f⟫` for the delta form in the weight `χ` is
`⟪v, f x⟫`. -/
theorem doubleCosetClassSum_inner_deltaForm [Finite (mackeySubgroup x K Γ)]
    (hΓ : ∀ (γ : Γ) (v w : V), ⟪γ • v, γ • w⟫_𝕜 = ⟪v, w⟫_𝕜) (hχ : ∀ k, ‖χ k‖ = 1)
    (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x) (v : V) :
    doubleCosetClassSum Γ K (fun g ↦ ⟪deltaForm Γ χ x v g, f g⟫_𝕜) = ⟪v, f x⟫_𝕜 := by
  refine doubleCosetClassSum_deltaForm x v (fun g ↦ ((innerₛₗ 𝕜).flip (f g)).toAddMonoidHom)
    fun γ k ↦ ?_
  have hunit : conj (χ k) * χ k = 1 := by simp [RCLike.conj_mul, hχ k]
  simp [hf, ← mul_assoc, hunit, hΓ]

/-- Recover a coordinate of the value at `x` by testing against the delta form of the vector
representing that coordinate functional. The basis need not be orthonormal. -/
theorem doubleCosetClassSum_inner_deltaForm_eq_repr [Finite (mackeySubgroup x K Γ)]
    [FiniteDimensional 𝕜 V]
    (hΓ : ∀ (γ : Γ) (v w : V), ⟪γ • v, γ • w⟫_𝕜 = ⟪v, w⟫_𝕜) (hχ : ∀ k, ‖χ k‖ = 1)
    (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x) {ι : Type*} (b : Basis ι 𝕜 V)
    (i : ι) :
    letI := FiniteDimensional.completeSpace 𝕜 V
    doubleCosetClassSum Γ K (fun g ↦
      ⟪deltaForm Γ χ x ((InnerProductSpace.toDual 𝕜 V).symm
        (b.coord i).toContinuousLinearMap) g, f g⟫_𝕜) = b.repr (f x) i := by
  let := FiniteDimensional.completeSpace 𝕜 V
  rw [doubleCosetClassSum_inner_deltaForm hΓ hχ hf, InnerProductSpace.toDual_symm_apply]
  simp

/-- **Parseval** for the weighted class-sum tests at `x`: the squared norm of the value is the
sum of the squared norms of its pairings with the delta forms of an orthonormal basis. -/
theorem sum_sq_norm_doubleCosetClassSum_inner_deltaForm [Finite (mackeySubgroup x K Γ)]
    (hΓ : ∀ (γ : Γ) (v w : V), ⟪γ • v, γ • w⟫_𝕜 = ⟪v, w⟫_𝕜) (hχ : ∀ k, ‖χ k‖ = 1)
    (hf : ∀ (γ : Γ) (k : K), f (γ * x * k) = χ k • γ • f x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 V) :
    ∑ i, ‖doubleCosetClassSum Γ K (fun g ↦ ⟪deltaForm Γ χ x (b i) g, f g⟫_𝕜)‖ ^ 2 =
      ‖f x‖ ^ 2 := by
  simp only [doubleCosetClassSum_inner_deltaForm hΓ hχ hf]
  exact b.sum_sq_norm_inner_right (f x)

end TauCeti
