/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Descent
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Coarse quotients of conjugate Fuchsian groups

Let `Γ ≤ PSL(2, ℝ)`, `g ∈ PSL(2, ℝ)`, and let `Γ' = g Γ g⁻¹`, written
`ConjAct.toConjAct g • Γ = Γ'`. The biholomorphism `z ↦ g • z` of the upper half-plane carries
`Γ`-orbits onto `Γ'`-orbits, so it descends to a homeomorphism `Γ \ ℍ ≃ₜ Γ' \ ℍ` of the coarse
quotients, sending the orbit of `z` to the orbit of `g • z`. This is the case `X = ℍ` of
`TauCeti.MulAction.orbitRelQuotientSMulHomeomorph`, which is functorial in `g`. For properly
discontinuous (equivalently, discrete) groups it is holomorphic, including at elliptic orbits, by
holomorphic descent through the orbit projection
(`Subgroup.mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk`). Its inverse is the
same construction for `g⁻¹` (`TauCeti.MulAction.orbitRelQuotientSMulHomeomorph_symm`), so it is
holomorphic in both directions.

The conjugate is passed as a subgroup `Γ'` together with the equation
`ConjAct.toConjAct g • Γ = Γ'`, so that the inverse is again of this form and an element of the
normalizer of `Γ` acts on `Γ \ ℍ` itself.

## Main declarations

* `Subgroup.mdifferentiable_orbitRelQuotientSMulHomeomorph` and
  `Subgroup.mdifferentiable_orbitRelQuotientSMulHomeomorph_symm`: the homeomorphism
  `Γ \ ℍ ≃ₜ Γ' \ ℍ` induced by `g` and its inverse are holomorphic.

## References

* Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §2.2.
-/

public noncomputable section

open MulAction UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Pointwise

namespace Subgroup

variable {Γ Γ' : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}

/-- **The homeomorphism of coarse quotients induced by conjugation is holomorphic**, also at the
elliptic orbits: its pullback to the upper half-plane is the orbit projection of `Γ'` composed with
the biholomorphism `z ↦ g • z`. Proper discontinuity of `Γ'` follows from that of `Γ`. -/
theorem mdifferentiable_orbitRelQuotientSMulHomeomorph [ProperlyDiscontinuousSMul Γ ℍ]
    (h : ConjAct.toConjAct g • Γ = Γ') :
    letI := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ) h
      (continuous_const_smul g⁻¹)
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (TauCeti.MulAction.orbitRelQuotientSMulHomeomorph (X := ℍ) g h) := fun p ↦ by
  have := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ) h
      (continuous_const_smul g⁻¹)
  induction p using Quotient.inductionOn with | h z => ?_
  refine mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk
    (.of_forall fun w ↦ ?_)
  have hcomp : TauCeti.MulAction.orbitRelQuotientSMulHomeomorph (X := ℍ) g h ∘ Quotient.mk _ =
      Quotient.mk (orbitRel Γ' ℍ) ∘ (g • ·) :=
    funext (TauCeti.MulAction.orbitRelQuotientSMulHomeomorph_mk g h)
  rw [hcomp]
  exact (mdifferentiable_quotientMk Γ' _).comp w
    ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ∞) (M := ℍ) g).mdifferentiable (by simp) w)

/-- **The inverse of the homeomorphism of coarse quotients induced by conjugation is
holomorphic**: it is the homeomorphism induced by `g⁻¹`
(`TauCeti.MulAction.orbitRelQuotientSMulHomeomorph_symm`). -/
theorem mdifferentiable_orbitRelQuotientSMulHomeomorph_symm [ProperlyDiscontinuousSMul Γ ℍ]
    (h : ConjAct.toConjAct g • Γ = Γ') :
    letI := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ) h
      (continuous_const_smul g⁻¹)
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (TauCeti.MulAction.orbitRelQuotientSMulHomeomorph (X := ℍ) g h).symm := by
  have := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ) h
      (continuous_const_smul g⁻¹)
  rw [TauCeti.MulAction.orbitRelQuotientSMulHomeomorph_symm g h
    (by rw [← h, map_inv, inv_smul_smul])]
  exact mdifferentiable_orbitRelQuotientSMulHomeomorph _

end Subgroup
