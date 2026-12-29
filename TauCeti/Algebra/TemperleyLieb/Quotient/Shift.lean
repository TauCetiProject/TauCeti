/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Quotient.WeakClosure
public import TauCeti.Analysis.CStarAlgebra.GNS.Endomorphism
public import TauCeti.Analysis.VonNeumannAlgebra.Factor
import TauCeti.Algebra.TemperleyLieb.Quotient.Factor

/-!
# The first-strand shift on the Jones von Neumann algebra

The first-strand shift preserves the Jones trace and induces an isometry of its GNS space.
Compression to the range of this isometry identifies the shifted weak closure with the full
weak closure via `PositiveContinuousLinearMap.gnsEndomorphismClosureEquiv`. The general
equivalence preserves the vector trace, and its Jones specialization transfers factoriality
at the discrete Jones parameters.

## References

* (V). F. R. Jones and (V). S. Sunder, *Introduction to Subfactors*, §§5.1–5.3, 5.7.
-/

public section

noncomputable section

open scoped ComplexOrder CStarAlgebra
open ContinuousLinearMap

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}
  (htr : IsMarkovTrace ℂ (δ : ℂ) tr) [Fact (δ ∈ jonesLoopParameters)]

/-- The isometry of the Jones trace Hilbert space induced by the first-strand shift. -/
abbrev jonesShiftIsometry : htr.jonesTrace.GNS →ₗᵢ[ℂ] htr.jonesTrace.GNS :=
  htr.jonesTrace.gnsEndomorphismIsometry htr.jonesShift htr.jonesTrace_jonesShift

/-- The first-strand shift extends to an isomorphism from the full Jones von Neumann algebra
onto the shifted weak closure. Its inverse is compression along the shift isometry. -/
abbrev jonesShiftClosureEquiv :
    htr.jonesTrace.gnsVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ]
      htr.jonesShiftClosure.toStarSubalgebra :=
  htr.jonesTrace.gnsEndomorphismClosureEquiv htr.jonesShift htr.jonesTrace_jonesShift
    htr.jonesTrace_mul_comm

/-- The inverse of the extended Jones shift acts by compression along the shift isometry. -/
theorem jonesShiftClosureEquiv_symm_apply_apply (x : htr.jonesShiftClosure.toStarSubalgebra)
    (ξ : htr.jonesTrace.GNS) :
    (htr.jonesShiftClosureEquiv.symm x : htr.jonesTrace.GNS →L[ℂ] htr.jonesTrace.GNS) ξ =
      htr.jonesShiftIsometry.toContinuousLinearMap.adjoint
        ((x : htr.jonesTrace.GNS →L[ℂ] htr.jonesTrace.GNS) (htr.jonesShiftIsometry ξ)) :=
  htr.jonesTrace.gnsEndomorphismClosureEquiv_symm_apply_apply htr.jonesShift
    htr.jonesTrace_jonesShift htr.jonesTrace_mul_comm x ξ

/-- On represented elements in the shifted row, the inverse recovers the original
Jones representation. -/
@[simp↓]
theorem jonesShiftClosureEquiv_symm_gnsStarAlgHom (a : htr.JonesAlgebra) :
    htr.jonesShiftClosureEquiv.symm
        ⟨htr.jonesTrace.gnsStarAlgHom (htr.jonesShift a),
          htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩ =
      ⟨htr.jonesTrace.gnsStarAlgHom a, by
        rw [PositiveLinearMap.gnsStarAlgHom_apply]
        exact htr.jonesTrace.gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ :=
  htr.jonesTrace.gnsEndomorphismClosureEquiv_symm_gnsStarAlgHom htr.jonesShift
    htr.jonesTrace_jonesShift htr.jonesTrace_mul_comm a

/-- On represented elements, the extension agrees with the first-strand shift. -/
@[simp↓]
theorem jonesShiftClosureEquiv_gnsStarAlgHom (a : htr.JonesAlgebra) :
    htr.jonesShiftClosureEquiv
        ⟨htr.jonesTrace.gnsStarAlgHom a, by
          rw [PositiveLinearMap.gnsStarAlgHom_apply]
          exact htr.jonesTrace.gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ =
      ⟨htr.jonesTrace.gnsStarAlgHom (htr.jonesShift a),
        htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩ :=
  htr.jonesTrace.gnsEndomorphismClosureEquiv_gnsStarAlgHom htr.jonesShift
    htr.jonesTrace_jonesShift htr.jonesTrace_mul_comm a

/-- At each discrete Jones parameter the shifted weak closure is a factor. -/
theorem isFactor_jonesShiftClosure {m : ℕ} (hm : 2 ≤ m)
    (hmδ : δ = 2 * Real.cos (Real.pi / m)) : htr.jonesShiftClosure.IsFactor :=
  (htr.isFactor_gnsVonNeumannAlgebra_jonesTrace hm hmδ).of_algEquiv
    htr.jonesShiftClosureEquiv.toAlgEquiv

end TauCeti.TemperleyLieb.IsMarkovTrace
