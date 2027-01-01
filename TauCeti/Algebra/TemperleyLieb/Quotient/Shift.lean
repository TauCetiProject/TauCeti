/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Quotient.WeakClosure
public import TauCeti.Analysis.CStarAlgebra.GNS.Homomorphism
public import TauCeti.Analysis.VonNeumannAlgebra.Factor
import TauCeti.Algebra.TemperleyLieb.Quotient.Factor

/-!
# The first-strand shift on the Jones von Neumann algebra

The first-strand shift preserves the Jones trace and induces an isometry of its GNS space.
Compression to the range of this isometry identifies the shifted weak closure with the full
weak closure via `PositiveContinuousLinearMap.gnsHomClosureEquiv`. The general
equivalence preserves the vector trace, and its Jones specialization transfers factoriality
at the discrete Jones parameters.

## References

* V. F. R. Jones and V. S. Sunder, *Introduction to Subfactors*, §§5.1–5.3, 5.7.
-/

public section

noncomputable section

open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}
  (htr : IsMarkovTrace ℂ (δ : ℂ) tr) [Fact (δ ∈ jonesLoopParameters)]

local notation "H" => htr.jonesTrace.GNS
local notation "Ω" => htr.jonesTrace.toPositiveLinearMap.gnsVector
local notation "V" =>
  (htr.jonesTrace.gnsHomIsometry htr.jonesTrace htr.jonesShift htr.jonesTrace_jonesShift)

/-- The first-strand shift extends to an isomorphism from the full Jones von Neumann algebra
onto the shifted weak closure. Its inverse is compression along the shift isometry. -/
def jonesShiftClosureEquiv :
    htr.jonesTrace.gnsVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ]
      htr.jonesShiftClosure.toStarSubalgebra :=
  (htr.jonesTrace.gnsHomClosureEquiv htr.jonesTrace htr.jonesShift
    htr.jonesTrace_jonesShift htr.jonesTrace_mul_comm).trans
      (VonNeumannAlgebra.equivOfEq htr.jonesShiftClosure_def.symm)

/-- The extended shift intertwines the operator actions along the GNS shift isometry. -/
theorem jonesShiftClosureEquiv_apply_apply
    (x : htr.jonesTrace.gnsVonNeumannAlgebra.toStarSubalgebra) (ξ : H) :
    (htr.jonesShiftClosureEquiv x : H →L[ℂ] H) (V ξ) = V ((x : H →L[ℂ] H) ξ) := by
  unfold jonesShiftClosureEquiv
  rw [StarAlgEquiv.trans_apply,
    VonNeumannAlgebra.coe_equivOfEq_apply htr.jonesShiftClosure_def.symm]
  exact htr.jonesTrace.gnsHomClosureEquiv_apply_apply htr.jonesTrace htr.jonesShift
    htr.jonesTrace_jonesShift htr.jonesTrace_mul_comm x ξ

/-- The inverse of the extended shift compresses an operator along the GNS shift isometry. -/
theorem jonesShiftClosureEquiv_symm_apply_apply
    (x : htr.jonesShiftClosure.toStarSubalgebra) (ξ : H) :
    (htr.jonesShiftClosureEquiv.symm x : H →L[ℂ] H) ξ =
      (V).toContinuousLinearMap.adjoint ((x : H →L[ℂ] H) (V ξ)) := by
  unfold jonesShiftClosureEquiv
  rw [StarAlgEquiv.symm_trans_apply, VonNeumannAlgebra.equivOfEq_symm]
  have h := htr.jonesTrace.gnsHomClosureEquiv_symm_apply_apply htr.jonesTrace htr.jonesShift
    htr.jonesTrace_jonesShift htr.jonesTrace_mul_comm
    (VonNeumannAlgebra.equivOfEq htr.jonesShiftClosure_def x) ξ
  rw [VonNeumannAlgebra.coe_equivOfEq_apply htr.jonesShiftClosure_def x] at h
  exact h

/-- The extended shift preserves the vector trace given by the Jones GNS vector. -/
theorem inner_gnsVector_jonesShiftClosureEquiv
    (x : htr.jonesTrace.gnsVonNeumannAlgebra.toStarSubalgebra) :
    ⟪Ω, (htr.jonesShiftClosureEquiv x : H →L[ℂ] H) Ω⟫_ℂ =
      htr.jonesTrace.toPositiveLinearMap.gnsVectorState x := by
  unfold jonesShiftClosureEquiv
  rw [StarAlgEquiv.trans_apply,
    VonNeumannAlgebra.coe_equivOfEq_apply htr.jonesShiftClosure_def.symm]
  exact htr.jonesTrace.inner_gnsVector_gnsHomClosureEquiv htr.jonesTrace htr.jonesShift
    htr.jonesTrace_jonesShift htr.jonesTrace_mul_comm x

/-- On represented elements, the extension agrees with the first-strand shift. -/
@[simp↓]
theorem jonesShiftClosureEquiv_gnsStarAlgHom (a : htr.JonesAlgebra) :
    htr.jonesShiftClosureEquiv
        ⟨htr.jonesTrace.gnsStarAlgHom a, by
          rw [PositiveLinearMap.gnsStarAlgHom_apply]
          exact htr.jonesTrace.gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ =
      ⟨htr.jonesTrace.gnsStarAlgHom (htr.jonesShift a),
        htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩ := by
  apply Subtype.ext
  unfold jonesShiftClosureEquiv
  rw [StarAlgEquiv.trans_apply,
    VonNeumannAlgebra.coe_equivOfEq_apply htr.jonesShiftClosure_def.symm]
  exact congrArg Subtype.val
    (htr.jonesTrace.gnsHomClosureEquiv_gnsStarAlgHom htr.jonesTrace htr.jonesShift
      htr.jonesTrace_jonesShift htr.jonesTrace_mul_comm a)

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
  (htr.jonesShiftClosureEquiv.eq_symm_apply.mpr
    (htr.jonesShiftClosureEquiv_gnsStarAlgHom a)).symm

/-- At each discrete Jones parameter the shifted weak closure is a factor. -/
theorem isFactor_jonesShiftClosure {m : ℕ} (hm : 2 ≤ m)
    (hmδ : δ = 2 * Real.cos (Real.pi / m)) : htr.jonesShiftClosure.IsFactor :=
  (htr.isFactor_gnsVonNeumannAlgebra_jonesTrace hm hmδ).of_algEquiv
    htr.jonesShiftClosureEquiv.toAlgEquiv

end TauCeti.TemperleyLieb.IsMarkovTrace
