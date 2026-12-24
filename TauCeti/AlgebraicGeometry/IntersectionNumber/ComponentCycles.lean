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
vector to this cycle, including negative coefficients. The vector of multiplicities gives the
fundamental cycle `[X_s] = Σᵢ mᵢ [Cᵢ]` of the special fibre,
`AlgebraicGeometry.Scheme.Hom.specialFiberCycle`, with which a line-bundle class pairs to its
degree on the special fibre.

The vertical-cycle pairing with the line bundle of another vertical divisor is computed by
the special-fibre intersection matrix. The total space need not be a scheme over the residue field.
On a proper regular model this makes the pairing of vertical divisors with vertical one-cycles a
symmetric bilinear form whose self-intersections `D²` are nonpositive. When the special fibre is
connected, `D² = 0` exactly for the rational multiples of the special fibre, and these are also
exactly the vertical divisors pairing to zero with every vertical one-cycle.

## Main results

* `AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_eq_dotProduct`: the pairing of the
  divisor `Σⱼ wⱼ Cⱼ` with the cycle `Σᵢ vᵢ Cᵢ` is `vᵀ A w` for the intersection matrix `A`.
* `AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_comm`: the pairing of vertical
  divisors is symmetric.
* `AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_self_nonpos`: `D² ≤ 0`.
* `AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_self_eq_zero_iff`: for a connected
  special fibre, `D² = 0` exactly when `D` is a rational multiple of the special fibre.
* `AlgebraicGeometry.Scheme.Hom.forall_verticalCycleIntersectionNumber_eq_zero_iff`: for a
  connected special fibre, the radical of the pairing consists of the rational multiples of the
  special fibre.
* `AlgebraicGeometry.Scheme.Hom.specialFiberCycle`: the fundamental cycle `[X_s] = Σᵢ mᵢ [Cᵢ]` of
  the special fibre.
* `AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_specialFiberCycle`: on a proper
  regular model, `(a · [X_s]) = deg_κ (a|_{X_s})`.
* `AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_specialFiberCycle_eq_zero`:
  vertical prime divisors pair to zero with `[X_s]`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1, Theorem 9.1.23.
* The Stacks Project, Section 55.9, Tags 0C5Y and 0C5X.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal
  isEffectiveCartier_vanishingIdeal_closure_singleton)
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

/-- The one-cycle `Σᵢ ord_{Cᵢ}(π) [Cᵢ]` of the special fibre: its components `Cᵢ` weighted by the
orders of vanishing of `π` along them. When `π` generates the maximal ideal of `R`, these orders
are the multiplicities `mᵢ` of the components, and this is the **fundamental cycle**
`[X_s] = Σᵢ mᵢ [Cᵢ]` of the special fibre. -/
def specialFiberCycle (π : R) : cyclesOfDimension (specialFiber R toBase).left 1 :=
  toBase.specialFiberComponentCycleLinear hη hdim fun i ↦ (toBase.specialFiberMultiplicity π i : ℤ)

/-- The cycle `specialFiberCycle π` is `Σᵢ ord_{Cᵢ}(π) [Cᵢ]`. -/
theorem specialFiberCycle_eq_sum (π : R) :
    toBase.specialFiberCycle hη hdim π =
      ∑ i : (toBase.finite_setOf_base_eq_closedPoint
          (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset,
        (toBase.specialFiberMultiplicity π i : ℤ) •
        toBase.specialFiberComponentCycle hη i (hdim i) := by
  rw [specialFiberCycle, specialFiberComponentCycleLinear_apply]

/-- The coefficient of `specialFiberCycle π` at a component is the order of vanishing of `π`
along it. -/
theorem specialFiberCycle_coeff (π : R)
    (i : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    (toBase.specialFiberCycle hη hdim π : AlgebraicCycle (specialFiber R toBase).left ℤ)
      (subschemeToSpecialFiber (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        ((Set.Finite.mem_toFinset _).mp i.property))
        (genericPoint (vanishingIdeal
          ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subscheme)) =
      toBase.specialFiberMultiplicity π i := by
  rw [specialFiberCycle, specialFiberComponentCycleLinear_coeff]

section ProperSpecialFiber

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
  let hI := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
    ((Set.Finite.mem_toFinset _).mp i.property)
  let I := vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩
  let x := subschemeToSpecialFiber hI (genericPoint I.subscheme)
  have := isClosedImmersion_subschemeToSpecialFiber hI
  have hx : x ∈ pointsOfDimension (specialFiber R toBase).left 1 := by
    refine mem_pointsOfDimension.mpr ⟨1, ?_, rfl⟩
    rw [(subschemeToSpecialFiber hI).height_apply_eq_height,
      ← WithBot.coe_inj, (genericPoint_spec I.subscheme).height_eq_topologicalKrullDim, hi]
    norm_num
  have hximage : specialFiberι R toBase x = ((i : CodimensionOnePoint X) : X) := by
    rw [← Scheme.Hom.comp_apply, subschemeToSpecialFiber_specialFiberι,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]
  have h : ∀ hJ : (specialFiberι R toBase).ker ≤
      vanishingIdeal ⟨closure {specialFiberι R toBase x}, isClosed_closure⟩,
      letI := subschemeOverResidueField hJ
      toBase.verticalCycleIntersectionNumber (Additive.ofMul a)
          (toBase.specialFiberComponentCycle hη i hi) =
        LineBundleClass.intersectionNumber (ResidueField R)
          (vanishingIdeal ⟨closure {specialFiberι R toBase x}, isClosed_closure⟩).subschemeι a := by
    intro hJ
    simpa only [one_mul, specialFiberComponentCycle] using
      toBase.verticalCycleIntersectionNumber_single a ⟨x, hx⟩ 1
  rw [hximage] at h
  exact h hI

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

end ProperSpecialFiber

variable [TauCeti.AlgebraicGeometry.IsRegular X]

/-- Over the integers, the intersection matrix is its own integer cast. -/
private theorem specialFiberIntersectionMatrix_map_intCast :
    (toBase.specialFiberIntersectionMatrix hη).map (Int.cast : ℤ → ℤ) =
      toBase.specialFiberIntersectionMatrix hη :=
  Matrix.ext fun _ _ ↦ Int.cast_id

section Pairing

variable [IsProper toBase] (hX : ∀ x : X, coheight x ≤ 2)
include hX

/-- **The intersection pairing of vertical divisors is symmetric.** Let `X` be a regular
Noetherian integral scheme, proper over a local ring `R` of dimension at most one, with all points
of codimension at most two, generic point away from the closed point, and one-dimensional
special-fibre components `Cᵢ`. For vertical
divisors `D = Σᵢ vᵢ Cᵢ` and `E = Σᵢ wᵢ Cᵢ`, pairing the line bundle `𝒪_X(E)` with the one-cycle
of `D` gives the same integer as pairing `𝒪_X(D)` with the one-cycle of `E`: `(E · D) = (D · E)`.
-/
theorem verticalCycleIntersectionNumber_comm (v w) :
    toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη w)
        (toBase.specialFiberComponentCycleLinear hη hdim v) =
      toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη v)
        (toBase.specialFiberComponentCycleLinear hη hdim w) := by
  have h₁ := toBase.finiteDimensional_cohomology_one_subscheme_closure_singleton hX
  rw [verticalCycleIntersectionNumber_eq_dotProduct, verticalCycleIntersectionNumber_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (toBase.specialFiberIntersectionMatrix_isSymm hX hη h₁).eq, dotProduct_comm]

variable [Flat toBase] {π : R} (hπ : maximalIdeal R = Ideal.span {π})
include hπ

/-- **Vertical divisors have nonpositive self-intersection.** Under the hypotheses of
`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_comm`, if moreover `X` is flat over
`R` and the maximal ideal of `R` is principal, then every vertical divisor `D = Σᵢ vᵢ Cᵢ`, with
integer coefficients of either sign, has `D² = (𝒪_X(D) · D) ≤ 0`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X); Liu, Theorem 9.1.23). -/
theorem verticalCycleIntersectionNumber_self_nonpos (v) :
    toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη v)
        (toBase.specialFiberComponentCycleLinear hη hdim v) ≤ 0 := by
  have h₁ := toBase.finiteDimensional_cohomology_one_subscheme_closure_singleton hX
  rw [verticalCycleIntersectionNumber_eq_dotProduct,
    ← toBase.specialFiberIntersectionMatrix_map_intCast hη]
  exact toBase.dotProduct_mulVec_specialFiberIntersectionMatrix_nonpos hX hη h₁ hπ v

/-- **The vertical divisors of self-intersection zero.** Under the hypotheses of
`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_self_nonpos`, if the special fibre
is connected then a vertical divisor `D = Σᵢ vᵢ Cᵢ` has `D² = 0` exactly when its coefficients are
proportional to the multiplicities `mᵢ` of the components, `mⱼ vᵢ = mᵢ vⱼ` for all `i` and `j`,
that is, when `D` is a rational multiple of the special fibre `Σᵢ mᵢ Cᵢ`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X); Liu, Theorem 9.1.23). -/
theorem verticalCycleIntersectionNumber_self_eq_zero_iff
    (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint R})) (v) :
    toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη v)
        (toBase.specialFiberComponentCycleLinear hη hdim v) = 0 ↔
      ∀ i j : (toBase.finite_setOf_base_eq_closedPoint
          (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset,
        (toBase.specialFiberMultiplicity π j : ℤ) * v i =
          toBase.specialFiberMultiplicity π i * v j := by
  have h₁ := toBase.finiteDimensional_cohomology_one_subscheme_closure_singleton hX
  rw [verticalCycleIntersectionNumber_eq_dotProduct,
    ← toBase.specialFiberIntersectionMatrix_map_intCast hη]
  simpa only [Int.cast_natCast] using
    toBase.dotProduct_mulVec_specialFiberIntersectionMatrix_eq_zero_iff hX hη h₁ hπ hconn v

/-- **The radical of the intersection pairing on vertical divisors.** Under the hypotheses of
`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_self_nonpos`, if the special fibre
is connected then a vertical divisor `D = Σᵢ vᵢ Cᵢ` meets every vertical one-cycle `Σᵢ wᵢ Cᵢ` with
intersection number zero exactly when it is a rational multiple of the special fibre: its
coefficients satisfy `mⱼ vᵢ = mᵢ vⱼ` for all `i` and `j`. By
`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_comm`, the same holds with the roles
of the divisor and the cycle exchanged. -/
theorem forall_verticalCycleIntersectionNumber_eq_zero_iff
    (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint R})) (v) :
    (∀ w, toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη v)
        (toBase.specialFiberComponentCycleLinear hη hdim w) = 0) ↔
      ∀ i j : (toBase.finite_setOf_base_eq_closedPoint
          (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset,
        (toBase.specialFiberMultiplicity π j : ℤ) * v i =
          toBase.specialFiberMultiplicity π i * v j := by
  have h := toBase.specialFiberIntersectionMatrix_mulVec_eq_zero_iff hX hη hπ hconn v
  simp only [specialFiberIntersectionMatrix_map_intCast] at h
  simp only [verticalCycleIntersectionNumber_eq_dotProduct, ← h]
  refine ⟨fun hw ↦ funext fun i ↦ ?_, fun hv w ↦ by rw [hv, dotProduct_zero]⟩
  classical
  simpa using hw (Pi.single i 1)

end Pairing

section FundamentalCycle

variable [IsProper toBase] (hX : ∀ x : X, coheight x ≤ 2) {π : R}
  (hπ : maximalIdeal R = Ideal.span {π})
include hX hπ

/-- **The pairing with the special fibre is the degree on the special fibre.** Let `X` be a regular
Noetherian integral scheme, proper over a local ring `R` of dimension at most one whose maximal
ideal is generated by `π`, with all points of codimension at most two, generic point away from the
closed point, and one-dimensional special-fibre components. Then a line-bundle class `a` pairs with
the fundamental cycle `[X_s]` to its degree over the residue field on the special fibre:
`(a · [X_s]) = Σᵢ mᵢ (a · Cᵢ) = deg_κ (a|_{X_s})`. -/
theorem verticalCycleIntersectionNumber_specialFiberCycle (a : LineBundleClass X) :
    toBase.verticalCycleIntersectionNumber (Additive.ofMul a) (toBase.specialFiberCycle hη hdim π) =
      LineBundleClass.intersectionNumber (ResidueField R) (specialFiberι R toBase) a := by
  rw [specialFiberCycle_eq_sum, map_sum, toBase.intersectionNumber_specialFiberι_eq_sum hX hη hπ a]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, verticalCycleIntersectionNumber_specialFiberComponentCycle, smul_eq_mul]

/-- **Vertical divisors pair to zero with the special fibre.** Under the hypotheses of
`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_specialFiberCycle`, if `X` is
moreover flat over `R`, then every vertical prime divisor `C`, a component of the special fibre,
has `(C · [X_s]) = Σᵢ mᵢ (C · Cᵢ) = 0`. -/
theorem verticalCycleIntersectionNumber_specialFiberCycle_eq_zero [Flat toBase]
    {η : CodimensionOnePoint X} (hc : toBase η = closedPoint R) :
    toBase.verticalCycleIntersectionNumber (Additive.ofMul (LineBundleClass.mk
        (isEffectiveCartier_vanishingIdeal_closure_singleton η.property).toInvertibleSheaf)⁻¹)
      (toBase.specialFiberCycle hη hdim π) = 0 := by
  have h₁ := toBase.finiteDimensional_cohomology_one_subscheme_closure_singleton hX
  let j : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset :=
    ⟨η, (Set.Finite.mem_toFinset _).mpr hc⟩
  -- By symmetry of the intersection matrix `A`, the pairing is the `j`-th entry of `A m = 0`.
  have hA : (toBase.specialFiberIntersectionMatrix hη *ᵥ
      fun i ↦ (toBase.specialFiberMultiplicity π i : ℤ)) j = 0 := by
    rw [toBase.specialFiberIntersectionMatrix_mulVec_specialFiberMultiplicity hX hη h₁ hπ,
      Pi.zero_apply]
  have hsymm := toBase.specialFiberIntersectionMatrix_isSymm hX hη h₁
  rw [verticalCycleIntersectionNumber_specialFiberCycle toBase hη hdim hX hπ,
    toBase.intersectionNumber_specialFiberι_eq_sum hX hη hπ, ← hA, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsymm.apply i j, specialFiberIntersectionMatrix_apply, mul_comm]

end FundamentalCycle

end AlgebraicGeometry.Scheme.Hom
