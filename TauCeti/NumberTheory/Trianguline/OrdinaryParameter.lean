/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.NumberTheory.LocalField.Units.ContinuousHom

/-!
# Ordinary parameters of trianguline representations

Let `K` and `E` be nonarchimedean local fields, in practice a finite extension `K` of `ℚ_p` and a
coefficient field `E` containing the images of its embeddings. Newton and Thorne call an ordered
tuple `δ = (δ_i)` of continuous characters `δ_i : Kˣ → Eˣ` **ordinary** if each `δ_i(ϖ_K)` is a
`p`-adic unit, that is has valuation zero, for a uniformizer `ϖ_K` of `K`. For an ordinary
parameter the rank-one `(φ, Γ)`-modules `R(δ_i)` are étale, so a triangulation of parameter `δ`
is a `G_K`-stable flag whose graded pieces are the Galois characters attached to the `δ_i`.

A continuous character `χ : Kˣ → Eˣ` sends the compact group `𝒪[K]ˣ` into `𝒪[E]ˣ`
(`TauCeti.valuation_apply_eq_one_of_mem_unitFiltration_zero`), so the valuation of `χ(x)` is
`v_K(x)` times that of `χ(ϖ_K)`. Hence ordinarity does not depend on the choice of uniformizer
(`TauCeti.isOrdinaryTriangulineParameter_iff_of_isUniformizer`), and it says exactly that every
`δ_i` takes values in `𝒪[E]ˣ`
(`TauCeti.isOrdinaryTriangulineParameter_iff_forall_valuation_apply_eq_one`).

Ordinarity is a condition on each `δ_i` separately, not on their product: for a uniformizer `ϖ`
of `E` the pair of unramified characters `(μ_ϖ, μ_{ϖ⁻¹})` is not ordinary, although
`μ_ϖ μ_{ϖ⁻¹}` is trivial (`TauCeti.not_isOrdinaryTriangulineParameter_unramifiedCharacter_pair`).

## Main definitions

* `TauCeti.IsOrdinaryTriangulineParameter δ`: each `δ_i` sends every uniformizer of `K` to an
  element of valuation `1`.

## Main results

* `TauCeti.isOrdinaryTriangulineParameter_iff_of_isUniformizer`: it suffices to test one
  uniformizer.
* `TauCeti.isOrdinaryTriangulineParameter_iff_forall_valuation_apply_eq_one`: a parameter is
  ordinary exactly when its characters take values in `𝒪[E]ˣ`.
* `TauCeti.isOrdinaryTriangulineParameter_unramifiedCharacter_iff`: the unramified characters
  `(μ_{a_i})` form an ordinary parameter exactly when every `a_i` is a unit of `𝒪[E]`.

## References

* J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*,
  Publ. Math. IHÉS 134 (2021), §2.3.1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [ValuativeRel E] [TopologicalSpace E] {ι : Type*}

/-- A tuple `δ = (δ_i)` of continuous characters `δ_i : Kˣ → Eˣ` is an **ordinary parameter**, in
the sense of Newton and Thorne, if each `δ_i` sends a uniformizer of `K` to a unit of `𝒪[E]`.
The condition is imposed at every uniformizer; by
`TauCeti.isOrdinaryTriangulineParameter_iff_of_isUniformizer` one of them suffices. -/
def IsOrdinaryTriangulineParameter (δ : ι → Kˣ →ₜ* Eˣ) : Prop :=
  ∀ i, ∀ π : Kˣ, IsUniformizer K π → valuation E (δ i π : E) = 1

variable {δ : ι → Kˣ →ₜ* Eˣ}

/-- Unfolds `IsOrdinaryTriangulineParameter`: each `δ_i` sends every uniformizer to a unit of
`𝒪[E]`. -/
theorem isOrdinaryTriangulineParameter_iff :
    IsOrdinaryTriangulineParameter δ ↔
      ∀ i, ∀ π : Kˣ, IsUniformizer K π → valuation E (δ i π : E) = 1 :=
  Iff.rfl

/-- Ordinarity passes to every reindexing, in particular to subfamilies and permutations. -/
theorem IsOrdinaryTriangulineParameter.comp (h : IsOrdinaryTriangulineParameter δ)
    {ι' : Type*} (f : ι' → ι) : IsOrdinaryTriangulineParameter (δ ∘ f) :=
  fun i ↦ h (f i)

variable [IsNonarchimedeanLocalField E]

/-- **Ordinarity at one uniformizer.** A tuple of continuous characters is ordinary exactly when
each of them sends one fixed uniformizer `π` of `K` to a unit of `𝒪[E]`. -/
theorem isOrdinaryTriangulineParameter_iff_of_isUniformizer {π : Kˣ} (hπ : IsUniformizer K π) :
    IsOrdinaryTriangulineParameter δ ↔ ∀ i, valuation E (δ i π : E) = 1 :=
  ⟨fun h i ↦ h i π hπ, fun h i _ _ ↦
    (valuation_apply_eq_one_iff_forall_of_isUniformizer (δ i) hπ).1 (h i) _⟩

/-- **Ordinary parameters are the unit-valued ones.** A tuple of continuous characters is ordinary
exactly when every `δ_i` takes values in `𝒪[E]ˣ`. -/
theorem isOrdinaryTriangulineParameter_iff_forall_valuation_apply_eq_one :
    IsOrdinaryTriangulineParameter δ ↔ ∀ i, ∀ x : Kˣ, valuation E (δ i x : E) = 1 := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  rw [isOrdinaryTriangulineParameter_iff_of_isUniformizer hπ]
  exact forall_congr' fun i ↦ valuation_apply_eq_one_iff_forall_of_isUniformizer (δ i) hπ

/-- The characters of an ordinary parameter take values in `𝒪[E]ˣ`. -/
theorem IsOrdinaryTriangulineParameter.valuation_apply_eq_one
    (h : IsOrdinaryTriangulineParameter δ) (i : ι) (x : Kˣ) : valuation E (δ i x : E) = 1 :=
  isOrdinaryTriangulineParameter_iff_forall_valuation_apply_eq_one.1 h i x

/-- The entrywise product of two ordinary parameters is ordinary. -/
theorem IsOrdinaryTriangulineParameter.mul {δ' : ι → Kˣ →ₜ* Eˣ}
    (h : IsOrdinaryTriangulineParameter δ) (h' : IsOrdinaryTriangulineParameter δ') :
    IsOrdinaryTriangulineParameter (δ * δ') := fun i π hπ ↦ by
  simp [h i π hπ, h' i π hπ]

section Unramified

/-- **Ordinary unramified parameters.** The unramified characters `μ_{a_i} : x ↦ a_i ^ v_K(x)`
form an ordinary parameter exactly when every `a_i` is a unit of `𝒪[E]`. -/
theorem isOrdinaryTriangulineParameter_unramifiedCharacter_iff (a : ι → Eˣ) :
    IsOrdinaryTriangulineParameter (fun i ↦ unramifiedCharacter K (a i)) ↔
      ∀ i, valuation E (a i : E) = 1 := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  rw [isOrdinaryTriangulineParameter_iff_of_isUniformizer hπ]
  simp only [unramifiedCharacter_apply_of_isUniformizer _ hπ]

/-- **Ordinarity is not a condition on the product.** For a uniformizer `ϖ` of `E`, the pair
`(μ_ϖ, μ_{ϖ⁻¹})` of unramified characters of `Kˣ` is not ordinary, although its product
`μ_ϖ μ_{ϖ⁻¹}` is the trivial character. -/
theorem not_isOrdinaryTriangulineParameter_unramifiedCharacter_pair {ϖ : Eˣ}
    (hϖ : IsUniformizer E ϖ) :
    ¬IsOrdinaryTriangulineParameter ![unramifiedCharacter K ϖ, unramifiedCharacter K ϖ⁻¹] := by
  intro h
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  have h0 := h 0 π hπ
  rw [Matrix.cons_val_zero, unramifiedCharacter_apply_of_isUniformizer _ hπ,
    ← normalizedValuation_eq_one_iff, (isUniformizer_def ϖ).1 hϖ] at h0
  exact absurd h0 (by decide)

end Unramified

end TauCeti
