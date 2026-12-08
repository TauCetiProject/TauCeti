/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Purity
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.End.Prod

/-!
# Weight–monodromy purity of direct sums and stable direct summands

Let `D` be a local monodromy datum on a profinite group `H`, and let `ρ₁`, `ρ₂` be
finite-dimensional representations of `H` over a field `E` over `ℚ_ℓ`. Their direct sum
`ρ₁ ⊕ ρ₂` is weight–monodromy pure of weight `w` relative to `D` exactly when both summands are.
Consequently, if `ρ` is the direct sum of two complementary `H`-stable subspaces, then `ρ` is pure
of weight `w` exactly when both subrepresentations are; in particular an `H`-stable direct summand
of a pure representation is pure of the same weight. A stable subspace without a stable complement
need not inherit the weight: in the Tate-curve string `N e₁ = e₀`, pure of weight `1`, the line
`ker N = E e₀` is pure of weight `0`.

The proof uses no semisimplicity. If `N₁` and `N₂` are monodromy operators of the summands, then
`N₁ ⊕ N₂` is one for the sum, on the intersection of the two open subgroups of inertia, because the
exponential of a block-diagonal nilpotent endomorphism is computed blockwise. Conversely the
monodromy operator of the sum is `a⁻¹ log ρ(σ)` for an inertia element `σ` with tame value
`a ≠ 0`, and the finite logarithm of the block-diagonal unipotent `ρ(σ)` is block diagonal. The
monodromy filtration of `N₁ ⊕ N₂` is the product of the two monodromy filtrations, and each of its
graded pieces is an extension of that of the second summand by that of the first, so the Frobenius
eigenvalues on it are those of the two summands together.

Purity is also invariant under an equivalence of representations `V ≃ W`, which conjugates the
monodromy operator and carries its filtration along; this moves the statement about `ρ₁ ⊕ ρ₂` to
an internal direct sum of subrepresentations.

## Main results

* `TauCeti.LocalMonodromyDatum.isMonodromyOperator_conj_iff`: monodromy operators are transported
  along an equivalence of representations.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_congr`: purity is invariant under an
  equivalence of representations.
* `TauCeti.LocalMonodromyDatum.isMonodromyOperator_prod_prodMap_iff`: `N₁ ⊕ N₂` is a monodromy
  operator of `ρ₁ ⊕ ρ₂` exactly when each `Nᵢ` is one of `ρᵢ`.
* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.exists_eq_prodMap`: every monodromy operator of
  `ρ₁ ⊕ ρ₂` is of this form.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_prod_iff`: `ρ₁ ⊕ ρ₂` is pure of weight `w`
  exactly when `ρ₁` and `ρ₂` are.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_iff_of_isCompl`: for complementary
  subrepresentations `ρ₁`, `ρ₂` of `ρ`, `ρ` is pure of weight `w` exactly when `ρ₁` and `ρ₂` are.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §9, conclusion of the proof of
  Theorem 9.6.
-/

public section

open Module

namespace TauCeti

namespace LocalMonodromyDatum

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H] {D : LocalMonodromyDatum ℓ H} {E : Type*} [Field E]
  [Algebra ℚ_[ℓ] E]

/-! ### Equivalences of representations -/

section Equiv

variable {V W : Type*} [AddCommGroup V] [Module E V] [Module ℚ V] [AddCommGroup W] [Module E W]
  [Module ℚ W] {ρ : Representation E H V} {ρ' : Representation E H W}

/-- **Monodromy operators are transported along an equivalence of representations** `φ : V ≃ W`:
`φ N φ⁻¹` is a monodromy operator of `ρ'` exactly when `N` is one of `ρ`. -/
theorem isMonodromyOperator_conj_iff (φ : ρ.Equiv ρ') {N : End E V} :
    D.IsMonodromyOperator ρ' (φ.conj N) ↔ D.IsMonodromyOperator ρ N := by
  let e : V ≃ₗ[E] W := φ.toLinearEquiv
  have hc (f : End E V) : e.conjRingEquiv f = e.conj f := by
    ext
    simp [LinearEquiv.conj_apply_apply]
  have hnil : IsNilpotent (e.conj N) ↔ IsNilpotent N := by
    rw [← hc, IsNilpotent.map_iff e.conjRingEquiv.injective]
  -- On inertia, `ρ' σ = φ (ρ σ) φ⁻¹` and `exp (a φ N φ⁻¹) = φ exp (a N) φ⁻¹`.
  have hexp (hN : IsNilpotent N) (σ : D.inertia) (a : E) :
      ρ' σ = IsNilpotent.exp (a • e.conj N) ↔ ρ σ = IsNilpotent.exp (a • N) := by
    have hconj : e.conj (IsNilpotent.exp (a • N)) = IsNilpotent.exp (a • e.conj N) := by
      rw [← hc, IsNilpotent.map_exp (hN.smul a), hc, map_smul]
    rw [← Representation.Equiv.conj_apply_self _ φ, ← hconj]
    exact e.conj.injective.eq_iff
  exact ⟨fun ⟨hN, U, hU, hρ⟩ ↦ ⟨hnil.1 hN, U, hU, fun σ hσ ↦ (hexp (hnil.1 hN) σ _).1 (hρ σ hσ)⟩,
    fun ⟨hN, U, hU, hρ⟩ ↦ ⟨hnil.2 hN, U, hU, fun σ hσ ↦ (hexp hN σ _).2 (hρ σ hσ)⟩⟩

variable [CharZero E] [FiniteDimensional E V] [FiniteDimensional E W] {w : ℤ}

/-- **Purity is invariant under an equivalence of representations.** -/
theorem isWeightMonodromyPure_congr (φ : ρ.Equiv ρ') :
    D.IsWeightMonodromyPure ρ' w ↔ D.IsWeightMonodromyPure ρ w := by
  let e : V ≃ₗ[E] W := φ.toLinearEquiv
  have hM (N : End E V) :
      (e.conj N).monodromyFiltration = fun a ↦ (N.monodromyFiltration a).map (e : V →ₗ[E] W) :=
    funext (Module.End.monodromyFiltration_conj N e)
  simp only [isWeightMonodromyPure_iff]
  refine ⟨fun ⟨N', hN', hp⟩ ↦ ?_, fun ⟨N, hN, hp⟩ ↦ ⟨e.conj N,
    (isMonodromyOperator_conj_iff φ).2 hN, fun Φ hΦ ↦ ?_⟩⟩
  · obtain ⟨N, rfl⟩ : ∃ N, e.conj N = N' := e.conj.surjective N'
    refine ⟨N, (isMonodromyOperator_conj_iff φ).1 hN', fun Φ hΦ ↦ ?_⟩
    have h := hp Φ hΦ
    rwa [hM, ← Representation.Equiv.conj_apply_self _ φ, isGradedPure_conj_iff] at h
  · rw [hM, ← Representation.Equiv.conj_apply_self _ φ]
    exact (hp Φ hΦ).conj e

end Equiv

/-! ### Direct sums -/

section Prod

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [Module ℚ V₁] [AddCommGroup V₂]
  [Module E V₂] [Module ℚ V₂] {ρ₁ : Representation E H V₁} {ρ₂ : Representation E H V₂}
  {N : End E (V₁ × V₂)} {N₁ : End E V₁} {N₂ : End E V₂}

/-- `N₁ ⊕ N₂` is a monodromy operator of `ρ₁ ⊕ ρ₂` exactly when `N₁` is one of `ρ₁` and `N₂` is
one of `ρ₂`. -/
theorem isMonodromyOperator_prod_prodMap_iff :
    D.IsMonodromyOperator (ρ₁.prod ρ₂) (N₁.prodMap N₂) ↔
      D.IsMonodromyOperator ρ₁ N₁ ∧ D.IsMonodromyOperator ρ₂ N₂ := by
  have hexp (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂) (σ : D.inertia) (a : E) :
      ρ₁.prod ρ₂ σ = IsNilpotent.exp (a • N₁.prodMap N₂) ↔
        ρ₁ σ = IsNilpotent.exp (a • N₁) ∧ ρ₂ σ = IsNilpotent.exp (a • N₂) := by
    -- `ρ₁.prod ρ₂` acts by `prodMap` by definition; Mathlib states only the applied form
    -- `Representation.prod_apply_apply`.
    rw [show ρ₁.prod ρ₂ σ = (ρ₁ σ).prodMap (ρ₂ σ) from rfl, ← LinearMap.prodMap_smul,
      IsNilpotent.exp_prodMap (hN₁.smul a) (hN₂.smul a), LinearMap.prodMap_inj]
  constructor
  · rintro ⟨hN, U, hU, hρ⟩
    obtain ⟨hN₁, hN₂⟩ := Module.End.isNilpotent_prodMap_iff.1 hN
    exact ⟨⟨hN₁, U, hU, fun σ hσ ↦ ((hexp hN₁ hN₂ σ _).1 (hρ σ hσ)).1⟩,
      ⟨hN₂, U, hU, fun σ hσ ↦ ((hexp hN₁ hN₂ σ _).1 (hρ σ hσ)).2⟩⟩
  · rintro ⟨⟨hN₁, U₁, hU₁, hρ₁⟩, ⟨hN₂, U₂, hU₂, hρ₂⟩⟩
    exact ⟨hN₁.prodMap hN₂, U₁ ⊓ U₂, hU₁.inter hU₂,
      fun σ hσ ↦ (hexp hN₁ hN₂ σ _).2 ⟨hρ₁ σ hσ.1, hρ₂ σ hσ.2⟩⟩

/-- **The monodromy operator of a direct sum is block diagonal**: every monodromy operator of
`ρ₁ ⊕ ρ₂` is `N₁ ⊕ N₂` for monodromy operators `N₁` of `ρ₁` and `N₂` of `ρ₂`. -/
theorem IsMonodromyOperator.exists_eq_prodMap (h : D.IsMonodromyOperator (ρ₁.prod ρ₂) N) :
    ∃ (N₁ : End E V₁) (N₂ : End E V₂), N = N₁.prodMap N₂ ∧
      D.IsMonodromyOperator ρ₁ N₁ ∧ D.IsMonodromyOperator ρ₂ N₂ := by
  -- Take `σ` in the open subgroup with `a = t(σ) ≠ 0`; then `N = a⁻¹ log ρ(σ)`, and the
  -- logarithm of the block-diagonal unipotent `ρ(σ)` is block diagonal.
  obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
  obtain ⟨σ, hσ, ha⟩ := D.exists_algebraMap_tame_ne_zero_of_isOpen (E := E) U hU
  set a := algebraMap ℚ_[ℓ] E (D.tame σ).toAdd
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] E).injective
  have haN : IsNilpotent (a • N) := h.isNilpotent.smul a
  have hu : IsNilpotent ((ρ₁ σ - 1).prodMap (ρ₂ σ - 1)) := by
    obtain ⟨n, hn⟩ := haN
    refine ⟨n, ?_⟩
    rw [show (ρ₁ σ - 1).prodMap (ρ₂ σ - 1) = ρ₁.prod ρ₂ σ - 1 by ext <;> simp, hρ σ hσ]
    exact IsNilpotent.pow_exp_sub_one_eq_zero hn
  obtain ⟨hu₁, hu₂⟩ := Module.End.isNilpotent_prodMap_iff.1 hu
  have hlog : a • N = (IsNilpotent.log (ρ₁ σ)).prodMap (IsNilpotent.log (ρ₂ σ)) := by
    -- `ρ₁.prod ρ₂` acts by `prodMap` by definition, as in `isMonodromyOperator_prod_prodMap_iff`.
    rw [← IsNilpotent.log_prodMap hu₁ hu₂, show (ρ₁ σ).prodMap (ρ₂ σ) = ρ₁.prod ρ₂ σ from rfl,
      hρ σ hσ,
      IsNilpotent.log_exp haN]
  have hN : N = (a⁻¹ • IsNilpotent.log (ρ₁ σ)).prodMap (a⁻¹ • IsNilpotent.log (ρ₂ σ)) := by
    rw [LinearMap.prodMap_smul, ← hlog, smul_smul, inv_mul_cancel₀ ha, one_smul]
  exact ⟨_, _, hN, isMonodromyOperator_prod_prodMap_iff.1 (hN ▸ h)⟩

variable [CharZero E] [FiniteDimensional E V₁] [FiniteDimensional E V₂] {w : ℤ}

/-- **Purity of a direct sum is purity of both summands**: `ρ₁ ⊕ ρ₂` is weight–monodromy pure of
weight `w` exactly when `ρ₁` and `ρ₂` are. -/
theorem isWeightMonodromyPure_prod_iff :
    D.IsWeightMonodromyPure (ρ₁.prod ρ₂) w ↔
      D.IsWeightMonodromyPure ρ₁ w ∧ D.IsWeightMonodromyPure ρ₂ w := by
  -- The monodromy filtration of `N₁ ⊕ N₂` is the product filtration, on which `ρ₁(Φ) ⊕ ρ₂(Φ)` is
  -- graded pure exactly when both factors are.
  have key (N₁ : End E V₁) (N₂ : End E V₂) (Φ : H) :
      IsGradedPure (D.q : ℝ) w (Module.End.monodromyFiltration (N₁.prodMap N₂)) (ρ₁.prod ρ₂ Φ) ↔
        IsGradedPure (D.q : ℝ) w N₁.monodromyFiltration (ρ₁ Φ) ∧
          IsGradedPure (D.q : ℝ) w N₂.monodromyFiltration (ρ₂ Φ) := by
    -- `ρ₁.prod ρ₂` acts by `prodMap` by definition, as in `isMonodromyOperator_prod_prodMap_iff`.
    rw [show ρ₁.prod ρ₂ Φ = (ρ₁ Φ).prodMap (ρ₂ Φ) from rfl,
      funext (Module.End.monodromyFiltration_prodMap N₁ N₂), isGradedPure_prodMap_iff]
  simp only [isWeightMonodromyPure_iff]
  constructor
  · rintro ⟨N, hN, hp⟩
    obtain ⟨N₁, N₂, rfl, h₁, h₂⟩ := hN.exists_eq_prodMap
    exact ⟨⟨N₁, h₁, fun Φ hΦ ↦ ((key N₁ N₂ Φ).1 (hp Φ hΦ)).1⟩,
      ⟨N₂, h₂, fun Φ hΦ ↦ ((key N₁ N₂ Φ).1 (hp Φ hΦ)).2⟩⟩
  · rintro ⟨⟨N₁, h₁, p₁⟩, ⟨N₂, h₂, p₂⟩⟩
    exact ⟨N₁.prodMap N₂, isMonodromyOperator_prod_prodMap_iff.2 ⟨h₁, h₂⟩,
      fun Φ hΦ ↦ (key N₁ N₂ Φ).2 ⟨p₁ Φ hΦ, p₂ Φ hΦ⟩⟩

end Prod

/-! ### Stable direct summands -/

variable {V : Type*} [AddCommGroup V] [Module E V] [Module ℚ V] [CharZero E]
  [FiniteDimensional E V] {ρ : Representation E H V} {w : ℤ}

/-- **Purity passes to stable direct summands**: if `ρ` is the direct sum of complementary
subrepresentations `ρ₁` and `ρ₂`, then `ρ` is weight–monodromy pure of weight `w` exactly when
`ρ₁` and `ρ₂` are. A subrepresentation without a stable complement need not inherit the weight. -/
theorem isWeightMonodromyPure_iff_of_isCompl {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂) :
    D.IsWeightMonodromyPure ρ w ↔
      D.IsWeightMonodromyPure ρ₁.toRepresentation w ∧
        D.IsWeightMonodromyPure ρ₂.toRepresentation w := by
  rw [← isWeightMonodromyPure_prod_iff,
    isWeightMonodromyPure_congr (Subrepresentation.equivProdOfIsCompl h)]

end LocalMonodromyDatum

end TauCeti
