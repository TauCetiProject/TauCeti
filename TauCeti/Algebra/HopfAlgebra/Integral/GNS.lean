/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.CompactType
public import TauCeti.Analysis.StarAlgebra.GNS.UnitaryMatrix
import TauCeti.Analysis.StarAlgebra.GNS.Hopf

/-!
# The Haar GNS representation of a compact-type Hopf star algebra

When unitary coefficients span the algebra, left multiplication is bounded in the GNS space
of every positive functional. The resulting bounded representation of the Haar functional
is faithful on the algebraic core.
-/

public noncomputable section

namespace TauCeti.AlgebraicHaar

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A]

variable (h : AlgebraicHaar A)

include h in
/-- Each core element acts continuously by left multiplication on the algebraic GNS space
of a positive functional. -/
theorem continuous_leftMul (φ : StarPositiveFunctional A) (a : A) :
    Continuous (φ.leftMul a) := by
  have hspan : Submodule.span ℂ (unitaryCoefficientSet A) ≤ φ.boundedSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨n, ρ, hU, i, j, rfl⟩ := mem_unitaryCoefficientSet_iff.mp hx
    let := ρ
    apply φ.mem_boundedSubalgebra.mpr
    apply AddMonoidHomClass.continuous_of_bound _ 1
    intro b
    simpa only [one_mul] using
      φ.norm_leftMul_matrix_apply_le (Unitary.star_mul_self_of_mem hU) i j b
  exact φ.mem_boundedSubalgebra.mp (hspan (by simp [h.span_unitaryCoefficientSet_eq_top]))

/-- The Haar GNS representation of the algebraic core by bounded operators. -/
def gnsRepresentation :
    A →⋆ₐ[ℂ] (h.toStarPositiveFunctional.HilbertGNS →L[ℂ] h.toStarPositiveFunctional.HilbertGNS) :=
  h.toStarPositiveFunctional.boundedRepresentation (h.continuous_leftMul h.toStarPositiveFunctional)

/-- The Haar GNS representation is the bounded representation of the Haar functional. -/
theorem gnsRepresentation_def :
    h.gnsRepresentation =
      h.toStarPositiveFunctional.boundedRepresentation
        (h.continuous_leftMul h.toStarPositiveFunctional) := (rfl)

/-- The Haar GNS representation sends the cyclic vector to the class of the acting element. -/
@[simp]
theorem gnsRepresentation_hilbertCyclicVector (a : A) :
    h.gnsRepresentation a h.toStarPositiveFunctional.hilbertCyclicVector =
      h.toStarPositiveFunctional.hilbertClassMap a :=
  h.toStarPositiveFunctional.boundedRepresentation_hilbertCyclicVector
    (h.continuous_leftMul h.toStarPositiveFunctional) a

/-- The Haar GNS representation acts by left multiplication on core vectors. -/
@[simp]
theorem gnsRepresentation_hilbertClassMap (a b : A) :
    h.gnsRepresentation a (h.toStarPositiveFunctional.hilbertClassMap b) =
      h.toStarPositiveFunctional.hilbertClassMap (a * b) :=
  h.toStarPositiveFunctional.boundedRepresentation_hilbertClassMap
    (h.continuous_leftMul h.toStarPositiveFunctional) a b

/-- The bounded Haar GNS representation is faithful on the core. -/
theorem gnsRepresentation_injective : Function.Injective h.gnsRepresentation := by
  apply h.toStarPositiveFunctional.boundedRepresentation_injective_of_nullSubmodule_eq_bot
  exact h.toStarPositiveFunctional.nullSubmodule_eq_bot_of_isLeftInvariantIntegral
    (by simpa using h.isLeftInvariantIntegral) (by simpa using h.toLinearMap_ne_zero)

end TauCeti.AlgebraicHaar
