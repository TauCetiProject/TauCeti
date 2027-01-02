/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
public import TauCeti.LinearAlgebra.TensorSquare

/-!
# Norms on the symmetric and exterior squares

Let `V` be a finite-dimensional normed space over a complete nontrivially normed field
in which two is invertible. The symmetrizer
and antisymmetrizer realize the two squares inside the binary tensor product. Give them
the induced projective tensor norm. This lets us use the algebraic quotient spaces as
carriers of continuous representations without choosing bases or inner products.

As for the binary tensor product, use `open scoped TensorProduct.Norms.Projective` to
enable these instances. The norms here come from the embeddings, with the factor of
one half in each embedding. We make no identification with quotient norms.
-/

public section

noncomputable section

open scoped TensorProduct TensorProduct.Norms.Projective

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Invertible (2 : 𝕜)]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

namespace SymmetricPower

/-- The norm on the symmetric square induced by inclusion as symmetric tensors. -/
abbrev projectiveNormedAddCommGroup : NormedAddCommGroup (Sym[𝕜]^2V) :=
  NormedAddCommGroup.induced _ _ (TauCeti.symmetricTensorsEquivSymmetricPower 𝕜 V).symm
    (TauCeti.symmetricTensorsEquivSymmetricPower 𝕜 V).symm.injective

attribute [local instance] projectiveNormedAddCommGroup

/-- Scalar multiplication for the norm induced by the symmetrizer. -/
abbrev projectiveNormedSpace : NormedSpace 𝕜 (Sym[𝕜]^2V) :=
  NormedSpace.induced 𝕜 _ _ (TauCeti.symmetricTensorsEquivSymmetricPower 𝕜 V).symm

/-- The norm of a symmetric class is the projective norm of its symmetric representative. -/
theorem projective_norm_def (x : Sym[𝕜]^2V) :
    ‖x‖ = ‖((TauCeti.symmetricTensorsEquivSymmetricPower 𝕜 V).symm x : V ⊗[𝕜] V)‖ :=
  (rfl)

end SymmetricPower

namespace exteriorPower

/-- The norm on the exterior square induced by inclusion as antisymmetric tensors. -/
abbrev projectiveNormedAddCommGroup : NormedAddCommGroup (⋀[𝕜]^2 V) :=
  NormedAddCommGroup.induced _ _ (TauCeti.antisymmetricTensorsEquivExteriorPower 𝕜 V).symm
    (TauCeti.antisymmetricTensorsEquivExteriorPower 𝕜 V).symm.injective

attribute [local instance] projectiveNormedAddCommGroup

/-- Scalar multiplication for the norm induced by the antisymmetrizer. -/
abbrev projectiveNormedSpace : NormedSpace 𝕜 (⋀[𝕜]^2 V) :=
  NormedSpace.induced 𝕜 _ _ (TauCeti.antisymmetricTensorsEquivExteriorPower 𝕜 V).symm

/-- The norm of an exterior class is the projective norm of its antisymmetric representative. -/
theorem projective_norm_def (x : ⋀[𝕜]^2 V) :
    ‖x‖ = ‖((TauCeti.antisymmetricTensorsEquivExteriorPower 𝕜 V).symm x : V ⊗[𝕜] V)‖ :=
  (rfl)

end exteriorPower

namespace TensorProduct.Norms.Projective

attribute [scoped instance] SymmetricPower.projectiveNormedAddCommGroup
  SymmetricPower.projectiveNormedSpace exteriorPower.projectiveNormedAddCommGroup
  exteriorPower.projectiveNormedSpace

end TensorProduct.Norms.Projective
