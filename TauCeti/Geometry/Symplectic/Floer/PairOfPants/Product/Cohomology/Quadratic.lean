/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Cohomology.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Quadratic
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Cohomology
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Maximum
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian

/-!
# The unit of the pair-of-pants product for a quadratic maximum

Let `F` be a complex inner product space of finite dimension, with the symplectic form
`ω = Im ⟪·, ·⟫` and the complex structure `i`. Put on all three ends of the pair of pants the
Hamiltonian `(c / 2) ‖y‖²`, for `-2π < c < 0`, and let `B` be a compact subset of `F`. The only
one-periodic orbit of this Hamiltonian is its maximum, the origin. So the Floer differential
vanishes, the pair-of-pants product satisfies the Leibniz rule for trivial reasons
(`TauCeti.SymplecticForm.floerMatrix_mulVec_pairOfPantsProduct_div_two_mul_norm_sq`), and the unit
chain is a cycle.

This file proves that the class of the unit chain is a two-sided unit for the product on Floer
cohomology (`TauCeti.SymplecticForm.pairOfPantsCohomologyProduct_pssUnitClass_left`,
`TauCeti.SymplecticForm.pairOfPantsCohomologyProduct_pssUnitClass_right`). If `B` contains the
origin, this class is not zero (`TauCeti.SymplecticForm.pssUnitClass_div_two_mul_norm_sq_ne_zero`),
so the product on Floer cohomology is not zero either.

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

/-- The slope `c / 2` of a quadratic maximum with `-2π < c < 0` is not a multiple of `π`. -/
private theorem div_two_ne_intCast_mul_pi (hc : c ∈ Ioo (-(2 * Real.pi)) 0) (k : ℤ) :
    c / 2 ≠ k * Real.pi := fun hk ↦
  ne_mul_intCast_of_mem_Ioo Real.two_pi_pos (m := -1) (by simpa using hc) k (by linarith)

/-- The slope `c / 2` of a quadratic maximum with `-2π < c < 0` lies in the range of
`TauCeti.SymplecticForm.pssUnitChain_mul_norm_sq_eq_one`. -/
private theorem div_two_mem_Ioo (hc : c ∈ Ioo (-(2 * Real.pi)) 0) : c / 2 ∈ Ioo (-Real.pi) 0 :=
  ⟨by linarith [hc.1], by linarith [hc.2]⟩

variable [Fintype ((imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ c / 2 * ‖y‖ ^ 2) B)]

/-- The Leibniz rule for the product of the quadratic Hamiltonian `(c / 2) ‖y‖²`, `-2π < c < 0`,
whose Floer differential vanishes. -/
theorem floerMatrix_mulVec_pairOfPantsProduct_div_two_mul_norm_sq
    (hc : c ∈ Ioo (-(2 * Real.pi)) 0)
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
          ((imInnerSymplecticForm F).floerMatrix Je B hH *ᵥ b) := by
  simp only [floerMatrix_mul_norm_sq_eq_zero (div_two_ne_intCast_mul_pi hc) hH, zero_mulVec,
    map_zero, LinearMap.zero_apply, add_zero]

/-- The unit chain of the quadratic Hamiltonian `(c / 2) ‖y‖²`, `-2π < c < 0`, is a cycle, as the
Floer differential vanishes. -/
theorem floerMatrix_mulVec_pssUnitChain_div_two_mul_norm_sq (hc : c ∈ Ioo (-(2 * Real.pi)) 0)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm F).floerMatrix Je B hH *ᵥ
      (imInnerSymplecticForm F).pssUnitChain J B hH = 0 := by
  rw [floerMatrix_mul_norm_sq_eq_zero (div_two_ne_intCast_mul_pi hc) hH, zero_mulVec]

variable (hc : c ∈ Ioo (-(2 * Real.pi)) 0)
  (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2))
  (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJt : ∀ z, ∀ y ∈ B, (imInnerSymplecticForm F).Tames (J z y))

include hJ hJt in
/-- **The unit class of a quadratic maximum is not zero.** For the Hamiltonian `(c / 2) ‖y‖²` with
`-2π < c < 0`, and a set `B` containing the origin, the class of the unit chain in the Floer
cohomology of degree zero is not zero. -/
theorem pssUnitClass_div_two_mul_norm_sq_ne_zero (h0 : (0 : F) ∈ B) :
    pssUnitClass (floerMatrix_mulVec_pssUnitChain_div_two_mul_norm_sq (Je := Je) (J := J) (B := B)
      hc hH) ≠ 0 := by
  rw [pssUnitClass_def, Ne, floerCohomology_mk_eq_zero_iff_of_floerMatrix_eq_zero
    (floerMatrix_mul_norm_sq_eq_zero (div_two_ne_intCast_mul_pi hc) hH), Submodule.mk_eq_zero,
    pssUnitChain_mul_norm_sq_eq_one (div_two_mem_Ioo hc) hJ hJt hH]
  have hx : (0 : ℝ → F) ∈
      (imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ c / 2 * ‖y‖ ^ 2) B := by
    rw [periodicOrbitsIn_mul_norm_sq (div_two_ne_intCast_mul_pi hc) h0]
    exact mem_singleton _
  exact fun h ↦ one_ne_zero (congrFun h ⟨0, hx⟩)

variable {j : ℤ} (x : (imInnerSymplecticForm F).floerCohomology Je B hH j)

include hJ hJt

/-- **The unit class is a left unit in the quadratic model.** For the Hamiltonian `(c / 2) ‖y‖²`
with `-2π < c < 0` on the three ends and a compact set `B`, the pair-of-pants product of the class
of the unit chain with a class `x` in Floer cohomology is `x`. The structures `J` on the plane which
define the unit chain may be any structures tamed by `ω` on `B`. -/
theorem pairOfPantsCohomologyProduct_pssUnitClass_left (hB : IsCompact B) :
    pairOfPantsCohomologyProduct (H := fun _ _ y ↦ c / 2 * ‖y‖ ^ 2) (hH := fun _ ↦ hH)
      (Je := fun _ ↦ Je) (floerMatrix_mulVec_pairOfPantsProduct_div_two_mul_norm_sq hc hH)
      (zero_add j)
      (pssUnitClass (floerMatrix_mulVec_pssUnitChain_div_two_mul_norm_sq (J := J) hc hH)) x =
      x := by
  induction x using Submodule.Quotient.induction_on with | H b => ?_
  rw [pssUnitClass_def, pairOfPantsCohomologyProduct_mk]
  refine congrArg _ (Subtype.ext (funext fun z ↦ ?_))
  refine (pairOfPantsProduct_div_two_mul_norm_sq_apply hB (fun _ ↦ hc) (fun _ ↦ hH) _ _
    z z z).trans ?_
  exact (congrArg (· * _) (congrFun (pssUnitChain_mul_norm_sq_eq_one (div_two_mem_Ioo hc) hJ hJt hH)
    z)).trans (one_mul _)

/-- **The unit class is a right unit in the quadratic model.** For the Hamiltonian `(c / 2) ‖y‖²`
with `-2π < c < 0` on the three ends and a compact set `B`, the pair-of-pants product of a class `x`
in Floer cohomology with the class of the unit chain is `x`. -/
theorem pairOfPantsCohomologyProduct_pssUnitClass_right (hB : IsCompact B) :
    pairOfPantsCohomologyProduct (H := fun _ _ y ↦ c / 2 * ‖y‖ ^ 2) (hH := fun _ ↦ hH)
      (Je := fun _ ↦ Je) (floerMatrix_mulVec_pairOfPantsProduct_div_two_mul_norm_sq hc hH)
      (add_zero j) x
      (pssUnitClass (floerMatrix_mulVec_pssUnitChain_div_two_mul_norm_sq (J := J) hc hH)) = x := by
  induction x using Submodule.Quotient.induction_on with | H b => ?_
  rw [pssUnitClass_def, pairOfPantsCohomologyProduct_mk]
  refine congrArg _ (Subtype.ext (funext fun z ↦ ?_))
  refine (pairOfPantsProduct_div_two_mul_norm_sq_apply hB (fun _ ↦ hc) (fun _ ↦ hH) _ _
    z z z).trans ?_
  exact (congrArg (_ * ·) (congrFun (pssUnitChain_mul_norm_sq_eq_one (div_two_mem_Ioo hc) hJ hJt hH)
    z)).trans (mul_one _)

end TauCeti.SymplecticForm
