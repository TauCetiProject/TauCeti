/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary
public import TauCeti.Analysis.InnerProductSpace.Projection.Filtration

/-!
# Orthogonality from compact Casimir bounds on the successive layers

A spectral lower bound at each layer propagates orthogonality from one step to every step
for an ambient compact Casimir eigenvector below the next threshold.
-/

public section

namespace TauCeti

open Matrix Finset Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool}

/-- A compact Casimir spectral bound on each successive orthogonal layer propagates
orthogonality of ambient eigenvectors below the next threshold. -/
theorem mem_orthogonal_glBlockFiltration_of_layer_bound {x a : H} {θ : ℝ} {s : ℕ}
    {threshold : ℕ → ℝ}
    (h : IsSignatureAdjointOn ρ ε (fun i j ↦ ε i = ε j))
    (hcomplete : ∀ j, (glBlockFiltration ρ ε x (j + 1)).HasOrthogonalProjection)
    (hmono : Monotone threshold)
    (hlayer : ∀ (j : ℕ) (b : H),
      b ∈ glBlockFiltration ρ ε x (j + 1) ⊓ (glBlockFiltration ρ ε x j)ᗮ →
      b ≠ 0 → glBlockCasimir ρ ε b = (θ : ℂ) • b → threshold j ≤ θ)
    (ha : glBlockCasimir ρ ε a = (θ : ℂ) • a) (hθ : θ < threshold s)
    (hperp : a ∈ (glBlockFiltration ρ ε x s)ᗮ) (t : ℕ) :
    a ∈ (glBlockFiltration ρ ε x t)ᗮ := by
  exact Submodule.mem_orthogonal_of_layer_bound (fun _ _ hst ↦ glBlockFiltration_mono ρ ε x hst)
    (glBlockCasimir_isSymmetric h) (fun _ _ hb ↦ glBlockCasimir_mem_glBlockFiltration hb)
    hcomplete hmono hlayer ha hθ hperp t

end TauCeti
