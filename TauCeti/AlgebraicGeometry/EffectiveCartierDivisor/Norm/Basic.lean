/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Norm.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.Algebra.Regular.SMul

/-!
# The norm of an effective Cartier divisor

Along a finite locally free morphism, regular principal equations above an affine cover give an
effective Cartier norm.

## References

* The Stacks Project, Tag 0BD2.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y) [IsFinite f]

/-- Along a finite locally free morphism, the norm ideal is effective Cartier if the source
ideal has regular principal equations above an affine cover of the target. -/
theorem isEffectiveCartier_normIdeal_of_cover [Flat f] [LocallyOfFinitePresentation f]
    (hcover : ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.val ∧
      ∃ a : Γ(X, f ⁻¹ᵁ U.val), IsSMulRegular Γ(X, f ⁻¹ᵁ U.val) a ∧
        I.ideal ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩ = Ideal.span {a}) :
    (I.normIdeal f).IsEffectiveCartier := by
  refine (isEffectiveCartier_iff _).mpr fun y ↦ ?_
  obtain ⟨U, hy, a, hreg, ha⟩ := hcover y
  let := (f.app U.val).hom.toAlgebra
  let : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U.val) := f.finite_app U.val U.property
  have hp : Module.Projective Γ(Y, U) Γ(X, f ⁻¹ᵁ U.val) := f.projective_app U
  have hN := (Algebra.projectiveNorm_mem_nonZeroDivisors_iff Γ(Y, U) a).mpr
    ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors _).mp hreg)
  exact ⟨U, hy, Algebra.projectiveNorm Γ(Y, U) a,
    (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors _).mpr hN,
    I.normIdeal_ideal_eq_span_projectiveNorm f U hp a ha⟩

end AlgebraicGeometry.Scheme.IdealSheafData
