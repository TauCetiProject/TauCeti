/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points

/-!
# Integral points of a diagonalizable group

For a commutative group `G` and an algebra map `O → K`, the `K`-points of the base change
`K ⊗[O] O[G]` of the diagonalizable group `D(G)` are the characters `G →* Kˣ`
(`TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv`). This file identifies the integral points
among them: they are the characters that factor through `Oˣ → Kˣ`.

## Main declarations

* `TauCeti.IntegralModel.mem_integralPoints_monoidAlgebra_iff`: an integral point of the group
  algebra `O[G]` is a point whose character factors through `Oˣ → Kˣ`.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.IntegralModel

variable {O K : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K] {G : Type*} [CommGroup G]

/-- **Integral points of a diagonalizable group.** A point of `K ⊗[O] O[G]` over `K` is integral
exactly when its character `G →* Kˣ` factors through `Oˣ → Kˣ`. -/
theorem mem_integralPoints_monoidAlgebra_iff (φ : WithConv (K ⊗[O] MonoidAlgebra O G →ₐ[K] K)) :
    φ ∈ integralPoints O K (MonoidAlgebra O G) ↔
      ∃ χ : G →* Oˣ, (Units.map (algebraMap O K : O →* K)).comp χ =
        DiagonalizableGroup.baseChangePointsMulEquiv φ := by
  rw [mem_integralPoints_iff_exists]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, (DiagonalizableGroup.baseChangePointsMulEquiv_pointsBaseChange f).symm⟩
  · rintro ⟨χ, hχ⟩
    refine ⟨DiagonalizableGroup.pointsMulEquiv.symm χ,
      DiagonalizableGroup.baseChangePointsMulEquiv.injective ?_⟩
    rw [DiagonalizableGroup.baseChangePointsMulEquiv_pointsBaseChange, MulEquiv.apply_symm_apply,
      hχ]

end TauCeti.IntegralModel
