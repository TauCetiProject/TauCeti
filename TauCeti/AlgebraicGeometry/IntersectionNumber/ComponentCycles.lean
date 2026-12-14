/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Matrix
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Vertical
public import TauCeti.AlgebraicGeometry.SpecialFiber.Vertical

/-!
# Vertical cycles and the special-fibre intersection matrix

Let an integral Noetherian scheme over a local ring of dimension at most one have generic
point outside the special fibre. Its special-fibre components are indexed by codimension-one
points of the total space. When their reduced closures have dimension one, they also define
one-cycles on the special fibre.
`AlgebraicGeometry.Scheme.Hom.specialFiberComponentCycleLinear` sends an integer coefficient
vector to this cycle, including negative coefficients.

The vertical-cycle pairing with the line bundle of another vertical divisor is computed by
the special-fibre intersection matrix. Thus the matrix's negative semidefiniteness and its
description of isotropic vectors apply to actual intersections of vertical divisors and cycles.
The total space need not be a scheme over the residue field.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1.
* The Stacks Project, Section 55.9, Tag 0C5Y.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open scoped Matrix

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X]
  (hη : toBase (genericPoint X) ≠ closedPoint R)

/-- The prime one-cycle on the special fibre associated to a one-dimensional component,
indexed by its codimension-one generic point in the total space. -/
def specialFiberComponentCycle
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset)
    (hdim : topologicalKrullDim
      (vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)},
        isClosed_closure⟩).subscheme = 1) :
    cyclesOfDimension (specialFiber R toBase).left 1 := by
  classical
  let hI := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
    ((Set.Finite.mem_toFinset _).mp i.property)
  let I := vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩
  let x := subschemeToSpecialFiber hI (genericPoint I.subscheme)
  have := isClosedImmersion_subschemeToSpecialFiber hI
  have hx : x ∈ pointsOfDimension (specialFiber R toBase).left 1 := by
    refine mem_pointsOfDimension.mpr ⟨1, ?_, rfl⟩
    rw [(subschemeToSpecialFiber hI).height_apply_eq_height,
      ← WithBot.coe_inj, (genericPoint_spec I.subscheme).height_eq_topologicalKrullDim, hdim]
    norm_num
  exact ⟨Function.locallyFinsuppWithin.single x 1, single_mem_cyclesOfDimension hx 1⟩

open scoped Classical in
/-- The component cycle has coefficient one at the image in the special fibre of its generic
point, and coefficient zero elsewhere. -/
@[simp]
theorem coe_specialFiberComponentCycle (i) (hdim) :
    (toBase.specialFiberComponentCycle hη i hdim : AlgebraicCycle (specialFiber R toBase).left ℤ) =
      Function.locallyFinsuppWithin.single
        (subschemeToSpecialFiber (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
          ((Set.Finite.mem_toFinset _).mp i.property))
          (genericPoint (vanishingIdeal
            ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme)) 1 := by
  rw [specialFiberComponentCycle]

variable (hdim : ∀ i : (toBase.finite_setOf_base_eq_closedPoint
    (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset,
  topologicalKrullDim (vanishingIdeal
    ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme = 1)

/-- Integer combinations of the components as one-cycles on the special fibre. -/
def specialFiberComponentCycleLinear :
    ((toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ) →ₗ[ℤ]
      cyclesOfDimension (specialFiber R toBase).left 1 :=
  (Pi.basisFun ℤ _).constr ℤ fun i ↦ toBase.specialFiberComponentCycle hη i (hdim i)

/-- The cycle of a coefficient vector is the sum of the component cycles with those
integer multiplicities. -/
theorem specialFiberComponentCycleLinear_apply (v) :
    toBase.specialFiberComponentCycleLinear hη hdim v =
      ∑ i, v i • toBase.specialFiberComponentCycle hη i (hdim i) := by
  rw [specialFiberComponentCycleLinear, Module.Basis.constr_apply_fintype]
  simp

open scoped Classical in
/-- A coordinate vector gives the corresponding component cycle. -/
theorem specialFiberComponentCycleLinear_single (i) :
    toBase.specialFiberComponentCycleLinear hη hdim (Pi.single i 1) =
      toBase.specialFiberComponentCycle hη i (hdim i) := by
  classical
  rw [specialFiberComponentCycleLinear_apply]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The coefficient of a component in the cycle of a vector is its coordinate in that vector. -/
theorem specialFiberComponentCycleLinear_coeff (v)
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    (toBase.specialFiberComponentCycleLinear hη hdim v :
        AlgebraicCycle (specialFiber R toBase).left ℤ)
      (subschemeToSpecialFiber (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        ((Set.Finite.mem_toFinset _).mp i.property))
        (genericPoint (vanishingIdeal
          ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme)) = v i := by
  classical
  let p := fun j : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset ↦
    subschemeToSpecialFiber (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
      ((Set.Finite.mem_toFinset _).mp j.property))
      (genericPoint (vanishingIdeal
        ⟨closure {((j : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme)
  have hp : Function.Injective p := by
    intro j k hjk
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg (specialFiberι R toBase) hjk
    simpa only [p, ← Scheme.Hom.comp_apply, subschemeToSpecialFiber_specialFiberι,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton] using h
  rw [specialFiberComponentCycleLinear_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul,
    Function.locallyFinsuppWithin.coe_sum, Function.locallyFinsuppWithin.coe_zsmul,
    Finset.sum_apply, Pi.smul_apply, coe_specialFiberComponentCycle,
    Function.locallyFinsuppWithin.single_apply]
  have hpeq (j k) : p j = p k ↔ j = k := hp.eq_iff
  simp only [p] at hpeq
  simp only [hpeq, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Distinct integer coefficient vectors define distinct vertical cycles. -/
theorem specialFiberComponentCycleLinear_injective :
    Function.Injective (toBase.specialFiberComponentCycleLinear hη hdim) := by
  intro v w h
  funext i
  have hcoeff := congrArg (fun α : cyclesOfDimension (specialFiber R toBase).left 1 ↦
    (α : AlgebraicCycle (specialFiber R toBase).left ℤ)
      (subschemeToSpecialFiber (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        ((Set.Finite.mem_toFinset _).mp i.property))
        (genericPoint (vanishingIdeal
          ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme))) h
  simpa only [specialFiberComponentCycleLinear_coeff] using hcoeff

variable [IsProper ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))]

omit hdim in
/-- Pairing with a component cycle recovers the degree on its reduced closure in the total
space, with the canonical residue-field structure. -/
theorem verticalCycleIntersectionNumber_specialFiberComponentCycle (a : LineBundleClass X)
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset)
    (hi : topologicalKrullDim (vanishingIdeal
      ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme = 1) :
    toBase.verticalCycleIntersectionNumber (Additive.ofMul a)
        (toBase.specialFiberComponentCycle hη i hi) =
      letI := subschemeOverResidueField
        (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
          ((Set.Finite.mem_toFinset _).mp i.property))
      LineBundleClass.intersectionNumber (ResidueField R)
        (vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)},
          isClosed_closure⟩).subschemeι a := by
  classical
  let : CompactSpace (specialFiber R toBase).left :=
    QuasiCompact.compactSpace_of_compactSpace
      ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))
  let hI := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
    ((Set.Finite.mem_toFinset _).mp i.property)
  let I := vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩
  let := subschemeOverResidueField hI
  have : (subschemeToSpecialFiber hI).IsOver (Spec (.of (ResidueField R))) :=
    ⟨by rw [OverClass.fromOver_over, subschemeOverResidueField_over]⟩
  let x := subschemeToSpecialFiber hI (genericPoint I.subscheme)
  have := isClosedImmersion_subschemeToSpecialFiber hI
  have hx : x ∈ pointsOfDimension (specialFiber R toBase).left 1 := by
    refine mem_pointsOfDimension.mpr ⟨1, ?_, rfl⟩
    rw [(subschemeToSpecialFiber hI).height_apply_eq_height,
      ← WithBot.coe_inj, (genericPoint_spec I.subscheme).height_eq_topologicalKrullDim, hi]
    norm_num
  have h := LineBundleClass.cycleIntersectionNumber_basis_of_isClosedImmersion
    (ResidueField R) _ (subschemeToSpecialFiber hI) ⟨x, hx⟩ rfl
    (LineBundleClass.pullback (specialFiberι R toBase) a)
  have hcycle : toBase.specialFiberComponentCycle hη i hi =
      cyclesOfDimensionBasis (specialFiber R toBase).left 1 ⟨x, hx⟩ := by
    apply Subtype.ext
    rw [coe_specialFiberComponentCycle, coe_cyclesOfDimensionBasis]
  rw [verticalCycleIntersectionNumber_apply, hcycle, h,
    LineBundleClass.intersectionNumber_pullback, subschemeToSpecialFiber_specialFiberι]

variable [TauCeti.AlgebraicGeometry.IsRegular X]

/-- The matrix computes the pairing of any two integer combinations of vertical components:
the first vector specifies the cycle, and the second specifies the divisor's line bundle. -/
theorem verticalCycleIntersectionNumber_eq_dotProduct (v w) :
    toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη w)
        (toBase.specialFiberComponentCycleLinear hη hdim v) =
      v ⬝ᵥ toBase.specialFiberIntersectionMatrix hη *ᵥ w := by
  rw [specialFiberComponentCycleLinear_apply, map_sum]
  simp only [map_zsmul, zsmul_eq_mul, Int.cast_id, dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ofMul_toMul (toBase.verticalLineBundleLinear hη w),
    verticalCycleIntersectionNumber_specialFiberComponentCycle]
  let := subschemeOverResidueField
    (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
      ((Set.Finite.mem_toFinset _).mp i.property))
  have : IsProper ((vanishingIdeal
      ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme ↘
        Spec (.of (ResidueField R))) := by
    have := isClosedImmersion_subschemeToSpecialFiber
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        ((Set.Finite.mem_toFinset _).mp i.property))
    rw [subschemeOverResidueField_over]
    exact inferInstanceAs (IsProper (_ ≫ (specialFiber R toBase).left ↘
      Spec (.of (ResidueField R))))
  have : RelativeDimensionLE 1 ((vanishingIdeal
      ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme ↘
        Spec (.of (ResidueField R))) :=
    (relativeDimensionLE_iff_of_field _).mpr (hdim i).le
  rw [toMul_verticalLineBundleLinear_apply, LineBundleClass.intersectionNumber_prod_of_isIntegral]
  simp only [LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    specialFiberIntersectionMatrix_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end AlgebraicGeometry.Scheme.Hom
