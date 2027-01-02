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
# Orthogonality of compact Casimir eigenvectors to the block filtration

If a compact Casimir eigenvalue does not occur in the successive orthogonal layers from step `s` on,
an eigenvector for it that is orthogonal to step `s` is orthogonal to every step. A lower bound for
the eigenvalues in those layers excludes every smaller eigenvalue.
-/

public section

namespace TauCeti

open Matrix Finset Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝕜 n H : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}

/-- Let the signed adjoint identity hold on the compact pairs, and let `c` be a scalar that is not a
compact Casimir eigenvalue on any orthogonal layer from step `s` on. Then a `c`-eigenvector
orthogonal to step `s` is orthogonal to every step. -/
theorem mem_orthogonal_glBlockFiltration_of_layer_eigenvector_eq_zero {x a : H} {c : 𝕜} {s : ℕ}
    (h : IsSignatureAdjointOn ρ ε (fun i j ↦ ε i = ε j))
    (hcomplete : ∀ j, (glBlockFiltration ρ ε x (j + 1)).HasOrthogonalProjection)
    (hlayer : ∀ j ≥ s, ∀ b ∈ glBlockFiltration ρ ε x (j + 1) ⊓ (glBlockFiltration ρ ε x j)ᗮ,
      glBlockCasimir ρ ε b = c • b → b = 0)
    (ha : glBlockCasimir ρ ε a = c • a)
    (hperp : a ∈ (glBlockFiltration ρ ε x s)ᗮ) (t : ℕ) :
    a ∈ (glBlockFiltration ρ ε x t)ᗮ :=
  Submodule.mem_orthogonal_of_layer_eigenvector_eq_zero (glBlockFiltration_mono ρ ε x)
    (isSymmetric_glBlockCasimir h) (fun _ _ hb ↦ glBlockCasimir_mem_glBlockFiltration hb)
    hcomplete hlayer ha hperp t

end TauCeti
