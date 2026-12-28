/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Relative

/-!
# Positivity relative to an elliptic family

Let `H` be a family of linear maps `E_x → F_x` over the cotangent bundle of `M`, with values in a
Hermitian bundle `F`, bijective at nonzero covectors. A family `S` is *positive relative to* `H` if

`0 < re ⟪H (x, ξ) v, S (x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`.

Unlike closeness in the chart readings, this condition does not refer to charts or frames, so it
is preserved by changes of coordinates such as the action of a group. It holds when `S` is closer to
`H` than the size of `H`, `‖S (x, ξ) v - H (x, ξ) v‖ < ‖H (x, ξ) v‖` for `v ≠ 0`
(`TauCeti.re_inner_pos_of_norm_sub_lt`), and symbols that close to a continuous homotopy are found
from their readings in charts
(`TauCeti.exists_forall_dist_chartFrameReading_lt_norm_sub_le_of_abs_sub_lt`). This file collects
the facts that let positivity replace closeness in homotopy arguments.

* **Positivity is convex.** If `S₀` and `S₁` are positive relative to `G`, every point
  `(1 - τ) S₀ + τ S₁` of the segment between them is bijective at nonzero covectors
  (`TauCeti.bijective_smul_add_smul_of_forall_re_inner_pos`).
* **Positivity gives ellipticity.** A classical pseudodifferential operator whose principal symbol
  is positive relative to a family bijective at nonzero covectors is elliptic
  (`TauCeti.isSectionClassicalElliptic_of_re_inner_pos`); in particular so is one whose principal
  symbol is positive definite (`TauCeti.isSectionClassicalElliptic_of_re_inner_apply_self_pos`).
-/

public section

open Bundle Set
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {m : ℝ}

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F]

variable [T2Space M]

omit [∀ x, TopologicalSpace (E x)] [T2Space M] in
/-- **Straight lines of maps positive relative to a bijective family.** If `G` is bijective at
nonzero covectors and the families `S₀`, `S₁` are positive relative to `G`,
`0 < re ⟪G (x, ξ) v, Sᵢ (x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`, then
`(1 - τ) S₀ + τ S₁` is bijective at every nonzero covector for `τ ∈ [0, 1]`. -/
theorem bijective_smul_add_smul_of_forall_re_inner_pos [∀ x, FiniteDimensional ℂ (F x)]
    {G S₀ S₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG : ∀ x ξ, ξ ≠ 0 → Function.Bijective (G x ξ))
    (h₀ : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪G x ξ v, S₀ x ξ v⟫_ℂ)
    (h₁ : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪G x ξ v, S₁ x ξ v⟫_ℂ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective ((1 - τ : ℂ) • S₀ x ξ + (τ : ℂ) • S₁ x ξ) := by
  refine bijective_of_re_inner_pos (hG x ξ hξ) fun v hv ↦ ?_
  -- Positivity relative to `G` is convex.
  have h₀v := h₀ x ξ hξ v hv
  have h₁v := h₁ x ξ hξ v hv
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
    map_add, ← Complex.ofReal_one, ← Complex.ofReal_sub, RCLike.re_to_complex,
    Complex.re_ofReal_mul] at h₀v h₁v ⊢
  rcases hτ.2.lt_or_eq with hlt | rfl
  · nlinarith [mul_pos (sub_pos.2 hlt) h₀v, mul_nonneg hτ.1 h₁v.le]
  · simpa using h₁v

/-- **Positivity relative to a bijective family gives ellipticity.** If `S` is bijective at
nonzero covectors and the principal symbol of `P : Γ(E) → Γ(F)` of order `m` is positive relative
to `S`, `0 < re ⟪S (x, ξ) v, σ_m(P)(x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`, then
`P` is elliptic of order `m`. -/
theorem isSectionClassicalElliptic_of_re_inner_pos [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {S : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hS : ∀ x ξ, ξ ≠ 0 → Function.Bijective (S x ξ))
    (hP : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
      0 < RCLike.re ⟪S x ξ v, sectionClassicalPrincipalSymbol m P x ξ v⟫_ℂ) :
    IsSectionClassicalElliptic m P :=
  isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦
    have : FiniteDimensional ℂ (F x) := VectorBundle.finiteDimensional ℂ W F x
    bijective_of_re_inner_pos (hS x ξ hξ) (hP x ξ hξ)

/-- **A positive definite principal symbol is elliptic.** If the principal symbol of
`P : Γ(F) → Γ(F)` of order `m` satisfies `0 < re ⟪σ_m(P)(x, ξ) v, v⟫` for every nonzero covector
`ξ` and every `v ≠ 0`, then `P` is elliptic of order `m`. This is positivity relative to the
identity. -/
theorem isSectionClassicalElliptic_of_re_inner_apply_self_pos
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ W F]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ x ξ, ξ ≠ 0 → ∀ v : F x, v ≠ 0 →
      0 < RCLike.re ⟪sectionClassicalPrincipalSymbol m P x ξ v, v⟫_ℂ) :
    IsSectionClassicalElliptic m P :=
  isSectionClassicalElliptic_of_re_inner_pos (S := fun _ _ ↦ LinearMap.id)
    (fun _ _ _ ↦ Function.bijective_id) fun x ξ hξ v hv ↦ by
      simpa only [LinearMap.id_apply, inner_re_symm] using hP x ξ hξ v hv

end TauCeti
