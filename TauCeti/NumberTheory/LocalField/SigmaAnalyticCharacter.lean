/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AdditiveCharacter
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Locally `σ`-analytic additive characters of a `p`-adic field

Let `K` be a finite extension of `ℚ_p` of degree `d`, `E` a field containing `ℚ_p` as in
`TauCeti.NumberTheory.LocalField.AdditiveCharacter`, and `σ : K → E` an embedding over `ℚ_p`. A
continuous additive character `ψ : Kˣ → E` is, near `1`, the composite of the logarithm with its
logarithmic derivative `addLogDeriv ψ : K → E`, a `ℚ_p`-linear map
(`TauCeti.addLogDeriv_eq_of_forall`). It is *locally `σ`-analytic* when this derivative factors
through `σ`, that is, through `Lie(Kˣ) ⊗_{K,σ} E = E`: when `addLogDeriv ψ = c • σ` for some
`c ∈ E`, equivalently when `addLogDeriv ψ (a x) = σ(a) addLogDeriv ψ (x)` for all `a, x ∈ K`.
These characters form the space `Hom_σ(Kˣ, E)` (`TauCeti.sigmaAnalyticAddHom σ`), which contains
the smooth characters, and

```text
dim_E Hom_σ(Kˣ, E) = 2,
```

spanned by the valuation and by a character that is `σ ∘ log` near `1`
(`TauCeti.finrank_sigmaAnalyticAddHom`).
Distinct embeddings give spaces meeting exactly in the smooth characters, and the images of the
`Hom_σ(Kˣ, E)` in `Hom(Kˣ, E) / Hom_sm(Kˣ, E) ≅ Hom_{ℚ_p}(K, E)` are independent, because distinct
embeddings are `E`-linearly independent. When `E` receives all `d` embeddings of `K`, these
embeddings form an `E`-basis of `Hom_{ℚ_p}(K, E)` and the `Hom_σ(Kˣ, E)` span `Hom(Kˣ, E)`:

```text
Hom(Kˣ, E) / Hom_sm(Kˣ, E) ≅ ⊕_σ Hom_σ(Kˣ, E) / Hom_sm(Kˣ, E).
```

For `K = ℚ_p` every continuous character is locally `σ`-analytic, and conversely `Hom_σ(Kˣ, E)`
is everything only when `d = 1`. Through `ψ ↦ δ (1 + ε ψ)`, these spaces parametrize the
first-order deformations of a locally algebraic character `δ` that stay locally algebraic at every
embedding other than `σ`; through them extension groups of locally analytic representations of
`GL_n(K)` and deformation spaces of `(φ, Γ)`-modules decompose over the embeddings of `K`. As in
`TauCeti.NumberTheory.LocalField.AdditiveCharacter`, analyticity itself is not formalized: the
condition on the logarithmic derivative is taken as the definition.

## Main definitions

* `TauCeti.sigmaAnalyticAddHom σ`: the space `Hom_σ(Kˣ, E)` of locally `σ`-analytic continuous
  additive characters.

## Main results

* `TauCeti.mem_sigmaAnalyticAddHom_iff`, `TauCeti.mem_sigmaAnalyticAddHom_iff_map_mul`: the two
  forms of the defining condition.
* `TauCeti.finrank_comap_addLogDeriv`: the characters whose logarithmic derivative lies in a
  subspace `V` of `Hom_{ℚ_p}(K, E)` form a space of dimension `1 + dim V`.
* `TauCeti.finrank_sigmaAnalyticAddHom`: `dim_E Hom_σ(Kˣ, E) = 2`.
* `TauCeti.sigmaAnalyticAddHom_eq_top_iff`: every continuous character is locally `σ`-analytic
  exactly when `[K : ℚ_p] = 1`.
* `TauCeti.sigmaAnalyticAddHom_inf_sigmaAnalyticAddHom`,
  `TauCeti.sigmaAnalyticAddHom_le_sigmaAnalyticAddHom_iff`: for distinct embeddings the spaces meet
  in the smooth characters, and neither contains the other.
* `TauCeti.iSupIndep_map_addLogDeriv_sigmaAnalyticAddHom`, `TauCeti.iSup_sigmaAnalyticAddHom`: the
  decomposition of `Hom(Kˣ, E)` modulo smooth characters over the embeddings.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.1 and §3.1.4.
-/

public section

noncomputable section

open Module

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
  {E : Type*} [Field E] [Algebra ℚ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]
  [ContinuousSMul ℚ_[p] E] [T2Space E]

variable (p K E) in
/-- The continuous characters of `Kˣ` whose logarithmic derivative lies in a subspace `V` of
`Hom_{ℚ_p}(K, E)` form a space of dimension `1 + dim V`: the smooth line together with a lift of
`V`. -/
theorem finrank_comap_addLogDeriv (V : Submodule E (K →ₗ[ℚ_[p]] E)) :
    finrank E (V.comap (addLogDeriv p K E)) = 1 + finrank E V := by
  have := finite_continuousAddHom_units p K E
  have h := LinearMap.finrank_range_add_finrank_ker (K := E) (V := V.comap (addLogDeriv p K E))
    ((addLogDeriv p K E).domRestrict (V.comap (addLogDeriv p K E)))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective
      (addLogDeriv_surjective K E), LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe (LinearMap.ker_le_comap _)).finrank_eq,
    finrank_ker_addLogDeriv] at h
  omega

/-- **Locally `σ`-analytic characters.** The space `Hom_σ(Kˣ, E)` of continuous additive
characters `ψ : Kˣ → E` whose logarithmic derivative factors through the embedding `σ : K → E`,
that is, is an `E`-multiple of `σ`. Near `1` such a character is `c • σ ∘ log`. -/
def sigmaAnalyticAddHom (σ : K →ₐ[ℚ_[p]] E) : Submodule E (continuousAddHom (Additive Kˣ) E E) :=
  (E ∙ σ.toLinearMap).comap (addLogDeriv p K E)

variable {σ τ : K →ₐ[ℚ_[p]] E} {ψ : continuousAddHom (Additive Kˣ) E E}

/-- A continuous character is locally `σ`-analytic exactly when its logarithmic derivative is an
`E`-multiple of `σ`. -/
theorem mem_sigmaAnalyticAddHom_iff :
    ψ ∈ sigmaAnalyticAddHom σ ↔ ∃ c : E, addLogDeriv p K E ψ = c • σ.toLinearMap := by
  rw [sigmaAnalyticAddHom, Submodule.mem_comap, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- A continuous character is locally `σ`-analytic exactly when its logarithmic derivative is
`σ`-semilinear, `addLogDeriv ψ (a x) = σ(a) addLogDeriv ψ (x)`: when it factors through
`K ⊗_{K,σ} E`. -/
theorem mem_sigmaAnalyticAddHom_iff_map_mul :
    ψ ∈ sigmaAnalyticAddHom σ ↔
      ∀ a x : K, addLogDeriv p K E ψ (a * x) = σ a * addLogDeriv p K E ψ x := by
  rw [mem_sigmaAnalyticAddHom_iff]
  refine ⟨fun ⟨c, hc⟩ a x ↦ ?_, fun h ↦ ⟨addLogDeriv p K E ψ 1, LinearMap.ext fun a ↦ ?_⟩⟩
  · simp only [hc, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul, smul_eq_mul]
    ring
  · simpa [mul_comm] using h a 1

variable (σ) in
/-- Smooth characters are locally `σ`-analytic. -/
theorem ker_addLogDeriv_le_sigmaAnalyticAddHom :
    LinearMap.ker (addLogDeriv p K E) ≤ sigmaAnalyticAddHom σ :=
  LinearMap.ker_le_comap _

variable (σ) in
/-- The logarithmic derivatives of the locally `σ`-analytic characters are exactly the
`E`-multiples of `σ`. -/
@[simp]
theorem map_addLogDeriv_sigmaAnalyticAddHom :
    (sigmaAnalyticAddHom σ).map (addLogDeriv p K E) = E ∙ σ.toLinearMap :=
  Submodule.map_comap_eq_of_surjective (addLogDeriv_surjective K E) _

variable (σ) in
/-- **`dim_E Hom_σ(Kˣ, E) = 2`.** The locally `σ`-analytic characters form a plane, spanned by the
valuation and a character that is `σ ∘ log` near `1`. -/
theorem finrank_sigmaAnalyticAddHom : finrank E (sigmaAnalyticAddHom σ) = 2 := by
  have hσ : σ.toLinearMap ≠ 0 := fun h ↦ one_ne_zero (α := E) <| by
    simpa using LinearMap.congr_fun h (1 : K)
  rw [sigmaAnalyticAddHom, finrank_comap_addLogDeriv, finrank_span_singleton hσ]

variable (σ) in
/-- Every continuous character of `Kˣ` is locally `σ`-analytic exactly when `K = ℚ_p`, that is,
when `[K : ℚ_p] = 1`. -/
theorem sigmaAnalyticAddHom_eq_top_iff : sigmaAnalyticAddHom σ = ⊤ ↔ finrank ℚ_[p] K = 1 := by
  have := finite_continuousAddHom_units p K E
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq ?_⟩
  · have h₂ := finrank_sigmaAnalyticAddHom σ
    rw [h, finrank_top, finrank_continuousAddHom_units p K E] at h₂
    omega
  · rw [finrank_sigmaAnalyticAddHom, finrank_continuousAddHom_units p K E, h]

/-- For distinct embeddings `σ ≠ τ`, the characters that are both locally `σ`-analytic and locally
`τ`-analytic are the smooth ones. -/
theorem sigmaAnalyticAddHom_inf_sigmaAnalyticAddHom (h : σ ≠ τ) :
    sigmaAnalyticAddHom σ ⊓ sigmaAnalyticAddHom τ = LinearMap.ker (addLogDeriv p K E) := by
  rw [sigmaAnalyticAddHom, sigmaAnalyticAddHom, ← Submodule.comap_inf,
    disjoint_iff.mp ((linearIndependent_algHom_toLinearMap ℚ_[p] K E).iSupIndep_span_singleton
      |>.pairwiseDisjoint h), Submodule.comap_bot]

/-- The locally `σ`-analytic characters are locally `τ`-analytic only for `σ = τ`: for `σ ≠ τ` a
character that is `σ ∘ log` near `1` is not locally `τ`-analytic. -/
@[simp]
theorem sigmaAnalyticAddHom_le_sigmaAnalyticAddHom_iff :
    sigmaAnalyticAddHom σ ≤ sigmaAnalyticAddHom τ ↔ σ = τ := by
  refine ⟨fun hle ↦ by_contra fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have h₂ := finrank_sigmaAnalyticAddHom σ
  rw [← inf_eq_left.mpr hle, sigmaAnalyticAddHom_inf_sigmaAnalyticAddHom h,
    finrank_ker_addLogDeriv] at h₂
  omega

variable (p K E) in
/-- **Directness modulo smooth characters.** The logarithmic derivatives of the locally
`σ`-analytic characters, for the different embeddings `σ`, form independent subspaces of
`Hom_{ℚ_p}(K, E) ≅ Hom(Kˣ, E) / Hom_sm(Kˣ, E)`. -/
theorem iSupIndep_map_addLogDeriv_sigmaAnalyticAddHom :
    iSupIndep fun σ : K →ₐ[ℚ_[p]] E ↦ (sigmaAnalyticAddHom σ).map (addLogDeriv p K E) := by
  simp_rw [map_addLogDeriv_sigmaAnalyticAddHom]
  exact (linearIndependent_algHom_toLinearMap ℚ_[p] K E).iSupIndep_span_singleton

/-- **Decomposition over the embeddings.** When `E` receives all `[K : ℚ_p]` embeddings of `K`,
every continuous character of `Kˣ` is a sum of locally `σ`-analytic characters for the various
`σ`. -/
theorem iSup_sigmaAnalyticAddHom (hE : Nat.card (K →ₐ[ℚ_[p]] E) = finrank ℚ_[p] K) :
    ⨆ σ : K →ₐ[ℚ_[p]] E, sigmaAnalyticAddHom σ = ⊤ := by
  have := Fintype.ofFinite (K →ₐ[ℚ_[p]] E)
  have hne : Nonempty (K →ₐ[ℚ_[p]] E) := Nat.card_pos_iff.mp (hE ▸ finrank_pos) |>.1
  -- The embeddings span `Hom_{ℚ_p}(K, E)`, and every `Hom_σ` contains the kernel of `addLogDeriv`.
  have htop : ⨆ σ : K →ₐ[ℚ_[p]] E, E ∙ σ.toLinearMap = ⊤ := by
    rw [← Submodule.span_range_eq_iSup]
    exact (linearIndependent_algHom_toLinearMap ℚ_[p] K E).span_eq_top_of_card_eq_finrank
      (by rw [← Nat.card_eq_fintype_card, hE, finrank_linearMap_self])
  rw [eq_top_iff, ← Submodule.comap_top (addLogDeriv p K E), ← htop]
  simp_rw [← map_addLogDeriv_sigmaAnalyticAddHom]
  rw [← Submodule.map_iSup, Submodule.comap_map_eq, sup_eq_left.mpr
    ((ker_addLogDeriv_le_sigmaAnalyticAddHom hne.some).trans (le_iSup _ hne.some))]

end TauCeti
