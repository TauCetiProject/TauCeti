/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.Pi.Bounds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Cohomology.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Quadratic
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Cohomology
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Maximum

/-!
# The unit of the pair-of-pants product for a quadratic maximum

Let `F` be a complex inner product space of finite dimension, with the symplectic form
`ω = Im ⟪·, ·⟫` and the complex structure `i`. Put on all three ends of the pair of pants the
Hamiltonian `(c / 2) ‖y‖²`, for `-2π < c < 0`, and let `B` be a compact subset of `F`. The only
one-periodic orbit of this Hamiltonian is its maximum, the origin. So the Floer differential
vanishes (`TauCeti.SymplecticForm.floerMatrix_mul_norm_sq_eq_zero`), the pair-of-pants product
satisfies the Leibniz rule for trivial reasons
(`TauCeti.SymplecticForm.floerMatrix_mulVec_pairOfPantsProduct_div_two_mul_norm_sq`), and the unit
chain is a cycle.

Let the almost complex structures `J` on the plane which define the unit chain be of class `C²` and
tamed by `ω` on `B`. This file proves that the class of the unit chain is then a two-sided unit for
the product on Floer cohomology
(`TauCeti.SymplecticForm.pairOfPantsCohomologyProduct_div_two_mul_norm_sq_pssUnitClass_left`,
`TauCeti.SymplecticForm.pairOfPantsCohomologyProduct_div_two_mul_norm_sq_pssUnitClass_right`). If
`B` also contains the origin, this class is not zero
(`TauCeti.SymplecticForm.pssUnitClass_mul_norm_sq_ne_zero`), so the product on Floer cohomology is
not zero either.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  pair-of-pants product and its unit.
-/

public section

noncomputable section

open Function Matrix Set TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {c : ℝ} {B : Set F} {Je : ℝ → F → AlmostComplexStructure F}
  {J : ℝ × ℝ → F → AlmostComplexStructure F}

attribute [local instance] InnerProductSpace.complexToReal

variable [Fintype ((imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ c / 2 * ‖y‖ ^ 2) B)]

/-- The Leibniz rule for the product of the quadratic Hamiltonian `(c / 2) ‖y‖²`, whose Floer
differential vanishes if `c / 2` is not a multiple of `π`. -/
theorem floerMatrix_mulVec_pairOfPantsProduct_div_two_mul_norm_sq
    (hk : ∀ k : ℤ, c / 2 ≠ k * Real.pi)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2))
    (a b : (imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ c / 2 * ‖y‖ ^ 2) B → ZMod 2) :
    (imInnerSymplecticForm F).floerMatrix Je B hH *ᵥ
        (imInnerSymplecticForm F).pairOfPantsProduct (H := fun _ _ y ↦ c / 2 * ‖y‖ ^ 2)
          (pairOfPantsPerturbation fun _ _ y ↦ c / 2 * ‖y‖ ^ 2)
          (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) positiveEndChart B (fun _ ↦ hH) a b =
      (imInnerSymplecticForm F).pairOfPantsProduct (H := fun _ _ y ↦ c / 2 * ‖y‖ ^ 2)
          (pairOfPantsPerturbation fun _ _ y ↦ c / 2 * ‖y‖ ^ 2)
          (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) positiveEndChart B (fun _ ↦ hH)
          ((imInnerSymplecticForm F).floerMatrix Je B hH *ᵥ a) b +
        (imInnerSymplecticForm F).pairOfPantsProduct (H := fun _ _ y ↦ c / 2 * ‖y‖ ^ 2)
          (pairOfPantsPerturbation fun _ _ y ↦ c / 2 * ‖y‖ ^ 2)
          (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) positiveEndChart B (fun _ ↦ hH) a
          ((imInnerSymplecticForm F).floerMatrix Je B hH *ᵥ b) :=
  floerMatrix_mulVec_pairOfPantsProduct_of_floerMatrix_eq_zero (H := fun _ _ y ↦ c / 2 * ‖y‖ ^ 2)
    (hH := fun _ ↦ hH) (Je := fun _ ↦ Je) (fun _ ↦ floerMatrix_mul_norm_sq_eq_zero hk hH) a b

variable (hc : c ∈ Ioo (-(2 * Real.pi)) 0)
  (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2))
  (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJt : ∀ z, ∀ y ∈ B, (imInnerSymplecticForm F).Tames (J z y))
  {j : ℤ} (x : (imInnerSymplecticForm F).floerCohomology Je B hH j)

include hJ hJt

/-- **The unit class is a left unit in the quadratic model.** For the Hamiltonian `(c / 2) ‖y‖²`
with `-2π < c < 0` on the three ends and a compact set `B`, the pair-of-pants product of the class
of the unit chain with a class `x` in Floer cohomology is `x`. The structures `J` on the plane which
define the unit chain may be any structures of class `C²` tamed by `ω` on `B`. -/
theorem pairOfPantsCohomologyProduct_div_two_mul_norm_sq_pssUnitClass_left (hB : IsCompact B) :
    pairOfPantsCohomologyProduct (H := fun _ _ y ↦ c / 2 * ‖y‖ ^ 2) (hH := fun _ ↦ hH)
      (Je := fun _ ↦ Je) (floerMatrix_mulVec_pairOfPantsProduct_div_two_mul_norm_sq
        (Real.ne_intCast_mul_pi_of_mem_Ioo_neg_pi_zero (Real.div_two_mem_Ioo_neg_pi_zero hc)) hH)
      (zero_add j)
      (pssUnitClass (floerMatrix_mulVec_pssUnitChain_mul_norm_sq_eq_zero (J := J)
        (Real.ne_intCast_mul_pi_of_mem_Ioo_neg_pi_zero (Real.div_two_mem_Ioo_neg_pi_zero hc))
        hH)) x = x := by
  induction x using Submodule.Quotient.induction_on with | H b => ?_
  rw [pssUnitClass_def, pairOfPantsCohomologyProduct_mk]
  refine congrArg _ (Subtype.ext ?_)
  simp only [pssUnitChain_mul_norm_sq_eq_one (Real.div_two_mem_Ioo_neg_pi_zero hc) hJ hJt hH]
  exact funext fun z ↦
    pairOfPantsProduct_div_two_mul_norm_sq_one_left hB (fun _ ↦ hc) (fun _ ↦ hH) b z z

/-- **The unit class is a right unit in the quadratic model.** For the Hamiltonian `(c / 2) ‖y‖²`
with `-2π < c < 0` on the three ends and a compact set `B`, the pair-of-pants product of a class `x`
in Floer cohomology with the class of the unit chain is `x`. The structures `J` on the plane which
define the unit chain may be any structures of class `C²` tamed by `ω` on `B`. -/
theorem pairOfPantsCohomologyProduct_div_two_mul_norm_sq_pssUnitClass_right (hB : IsCompact B) :
    pairOfPantsCohomologyProduct (H := fun _ _ y ↦ c / 2 * ‖y‖ ^ 2) (hH := fun _ ↦ hH)
      (Je := fun _ ↦ Je) (floerMatrix_mulVec_pairOfPantsProduct_div_two_mul_norm_sq
        (Real.ne_intCast_mul_pi_of_mem_Ioo_neg_pi_zero (Real.div_two_mem_Ioo_neg_pi_zero hc)) hH)
      (add_zero j) x
      (pssUnitClass (floerMatrix_mulVec_pssUnitChain_mul_norm_sq_eq_zero (J := J)
        (Real.ne_intCast_mul_pi_of_mem_Ioo_neg_pi_zero (Real.div_two_mem_Ioo_neg_pi_zero hc))
        hH)) = x := by
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  rw [pssUnitClass_def, pairOfPantsCohomologyProduct_mk]
  refine congrArg _ (Subtype.ext ?_)
  simp only [pssUnitChain_mul_norm_sq_eq_one (Real.div_two_mem_Ioo_neg_pi_zero hc) hJ hJt hH]
  exact funext fun z ↦
    pairOfPantsProduct_div_two_mul_norm_sq_one_right hB (fun _ ↦ hc) (fun _ ↦ hH) a z z

end TauCeti.SymplecticForm
