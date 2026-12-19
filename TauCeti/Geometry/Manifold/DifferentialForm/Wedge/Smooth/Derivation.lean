/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Derivation
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Wedging smooth forms along a derivation pairing

If continuous bilinear actions `σ`, `σ₁`, `σ₂` of a coefficient space `𝔨` act on a pairing `μ` by
derivations, `σ a (μ u w) = μ (σ₁ a u) w + μ u (σ₂ a w)`, then wedging with a `𝔨`-valued smooth
`j`-form `α` is a derivation of degree `j` of the paired wedge of smooth forms
(`TauCeti.SmoothForm.wedgeWith_wedgeWith_of_derivation`):

`σ (α ∧ μ (φ ∧ ψ)) = μ (σ₁ (α ∧ φ) ∧ ψ) + (-1) ^ (j k) μ (φ ∧ σ₂ (α ∧ ψ))`,

the two terms on the right transported to the degree `j + (k + l)` of the left side. This is the
smooth-form version of `ContinuousAlternatingMap.pairedWedge_pairedWedge_of_derivation`. With the
adjoint action of a Lie algebra it gives the bracket terms of the graded Leibniz rule of a
covariant exterior derivative `d_A = d + [A ∧ ·]`.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M 𝔨 F₁ F₂ G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {j k l : ℕ}

/-- **Wedging along a derivation pairing is a graded derivation.** If every `σ a` acts on the
pairing `μ` as a derivation, `σ a (μ u w) = μ (σ₁ a u) w + μ u (σ₂ a w)`, then for smooth forms
`α`, `φ`, `ψ` of degrees `j`, `k`, `l`,
`σ (α ∧ μ (φ ∧ ψ)) = μ (σ₁ (α ∧ φ) ∧ ψ) + (-1) ^ (j k) μ (φ ∧ σ₂ (α ∧ ψ))`, the two terms on the
right transported to degree `j + (k + l)`. -/
theorem wedgeWith_wedgeWith_of_derivation (σ : 𝔨 →L[ℝ] G →L[ℝ] G)
    (σ₁ : 𝔨 →L[ℝ] F₁ →L[ℝ] F₁) (σ₂ : 𝔨 →L[ℝ] F₂ →L[ℝ] F₂) (μ : F₁ →L[ℝ] F₂ →L[ℝ] G)
    (h : ∀ a u w, σ a (μ u w) = μ (σ₁ a u) w + μ u (σ₂ a w))
    (α : SmoothForm I M 𝔨 j) (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₂ l) :
    wedgeWith σ α (wedgeWith μ φ ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M G q) (Nat.add_assoc j k l)
          (wedgeWith μ (wedgeWith σ₁ α φ) ψ) +
        (-1 : ℝ) ^ (j * k) •
          LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M G q)
            (show k + (j + l) = j + (k + l) by omega) (wedgeWith μ φ (wedgeWith σ₂ α ψ)) := by
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    _root_.add_apply, _root_.smul_apply, cast_apply, coe_wedgeWith, RoughForm.wedgeWith_apply']
  exact ContinuousAlternatingMap.pairedWedge_pairedWedge_of_derivation σ σ₁ σ₂ μ h _ _ _ v

end SmoothForm

end TauCeti
