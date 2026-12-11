/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Multiplicities
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.DiscreteValuationRing.Length

/-!
# Effective Cartier divisors on smooth curves

On a quasi-compact smooth curve over a field, an effective Cartier divisor is determined
by the lengths of the local rings of its subscheme at the closed points. A finite family of
multiplicities determines the divisor whose ideal is the product of the corresponding powers
of the closed point ideals. The length multiplicities are defined in relative dimension at most
one without smoothness.

## References

* The Stacks Project, Tag 0B9D, effective Cartier divisors on smooth curves.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order TopologicalSpace IsLocalRing
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

open Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

section LengthMultiplicities

variable [LocallyOfFiniteType f] [RelativeDimensionLE 1 f] [QuasiCompact f]

include f in
/-- The multiplicity of an effective Cartier divisor at each codimension-one point is the
length of the quotient of the local ring by the stalk of its ideal. -/
def multiplicities {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    CodimensionOnePoint X →₀ ℕ := by
  refine Finsupp.ofSupportFinite (fun x : CodimensionOnePoint X ↦
      (Module.length (X.presheaf.stalk (x : X))
        (X.presheaf.stalk (x : X) ⧸ I.stalkIdeal x)).toNat) ?_
  apply ((hI.finite_support_of_relativeDimensionLE_one f).preimage
    Subtype.val_injective.injOn).subset
  intro x hx
  by_contra h
  exact hx (by simp [I.stalkIdeal_eq_top_of_notMem_support h])

/-- Each coefficient is the colength of the corresponding stalk ideal. -/
@[simp]
theorem multiplicities_apply {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (x : CodimensionOnePoint X) :
    multiplicities f hI x =
      (Module.length (X.presheaf.stalk (x : X))
        (X.presheaf.stalk (x : X) ⧸ I.stalkIdeal x)).toNat :=
  congrFun Finsupp.ofSupportFinite_coe x

/-- The unit ideal has zero multiplicity at every point. -/
@[simp]
theorem multiplicities_top : multiplicities f (isEffectiveCartier_top X) = 0 := by
  ext x
  simp

end LengthMultiplicities

variable [QuasiCompact f] [SmoothOfRelativeDimension 1 f]

local instance : Smooth f := SmoothOfRelativeDimension.smooth 1 f

/-- The divisor multiplicity is `n` exactly when the stalk ideal is the `n`th power of its
maximal ideal. -/
theorem multiplicities_apply_eq_iff {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (x : CodimensionOnePoint X) (n : ℕ) :
    multiplicities f hI x = n ↔ I.stalkIdeal x = maximalIdeal (X.presheaf.stalk (x : X)) ^ n := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 f
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k)) (x : X)
  have : IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
    isDiscreteValuationRing_stalk_of_smooth k x
  rw [multiplicities_apply]
  constructor
  · rintro rfl
    exact Ideal.eq_maximalIdeal_pow_length_quotient _ (hI.stalkIdeal_ne_bot x)
  · intro hn
    rw [hn, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_natCast]

/-- The stalk ideal at a codimension-one point is the indicated power of its maximal ideal. -/
theorem stalkIdeal_eq_maximalIdeal_pow_multiplicities {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier)
    (x : CodimensionOnePoint X) :
    I.stalkIdeal x = maximalIdeal (X.presheaf.stalk (x : X)) ^ multiplicities f hI x :=
  (multiplicities_apply_eq_iff f hI x _).mp rfl

/-- The nonzero coefficients are exactly the codimension-one points in the divisor support. -/
theorem mem_support_multiplicities_iff {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (x : CodimensionOnePoint X) :
    x ∈ (multiplicities f hI).support ↔ (x : X) ∈ I.support := by
  rw [Finsupp.mem_support_iff, I.mem_support_iff_stalkIdeal_ne_top, ne_eq,
    multiplicities_apply_eq_iff, pow_zero, Ideal.one_eq_top]

/-- The product of the powers reconstructed from the local colengths recovers the divisor. -/
@[simp]
theorem idealSheafOfMultiplicities_multiplicities {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : idealSheafOfMultiplicities (multiplicities f hI) = I := by
  have hdim : topologicalKrullDim X ≤ 1 :=
    (relativeDimensionLE_iff_of_field f).mp inferInstance
  have hstalk (x : X) :
      (idealSheafOfMultiplicities (multiplicities f hI)).stalkIdeal x = I.stalkIdeal x := by
    by_cases hx : coheight x = 1
    · let y : CodimensionOnePoint X := ⟨x, hx⟩
      have h := stalkIdeal_idealSheafOfMultiplicities_apply (multiplicities f hI)
        (multiplicities f hI).hasFiniteSupport y
      rw [← stalkIdeal_eq_maximalIdeal_pow_multiplicities f hI] at h
      simpa only [y] using h
    · have hne (y : CodimensionOnePoint X) : (y : X) ≠ x := fun h ↦ hx (h ▸ y.property)
      rw [stalkIdeal_idealSheafOfMultiplicities_eq_top _ (x := x) (fun y _ ↦
            y.not_specializes_of_ne_of_relativeDimensionLE f (hne y)),
          hI.stalkIdeal_eq_top_of_coheight_ne_one hdim hx]
  exact le_antisymm (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (hstalk x).le)
    (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (hstalk x).ge)

/-- The closed point powers have the prescribed colengths. -/
@[simp]
theorem multiplicities_idealSheafOfMultiplicities (D : CodimensionOnePoint X →₀ ℕ) :
    multiplicities f
      (isEffectiveCartier_idealSheafOfMultiplicities_of_smooth f
        (hSmooth := SmoothOfRelativeDimension.smooth 1 f) D) = D := by
  ext x
  exact (multiplicities_apply_eq_iff f _ x _).mpr
    (stalkIdeal_idealSheafOfMultiplicities_apply D D.hasFiniteSupport x)

/-- Effective Cartier divisors on `X` correspond to finitely supported natural multiplicities
on the codimension-one points of `X`. -/
def equivMultiplicities : {I : X.IdealSheafData // I.IsEffectiveCartier} ≃
    (CodimensionOnePoint X →₀ ℕ) where
  toFun I := multiplicities f I.property
  invFun D := ⟨idealSheafOfMultiplicities D,
    isEffectiveCartier_idealSheafOfMultiplicities_of_smooth f
      (hSmooth := SmoothOfRelativeDimension.smooth 1 f) D⟩
  left_inv I := Subtype.ext (idealSheafOfMultiplicities_multiplicities f I.property)
  right_inv := multiplicities_idealSheafOfMultiplicities f

/-- The equivalence reads the multiplicities of the effective Cartier ideal. -/
@[simp]
theorem equivMultiplicities_apply (I : {I : X.IdealSheafData // I.IsEffectiveCartier}) :
    equivMultiplicities f I = multiplicities f I.property :=
  (rfl)

/-- The inverse equivalence forms the product of the prescribed point ideal powers. -/
@[simp]
theorem equivMultiplicities_symm_apply_coe (D : CodimensionOnePoint X →₀ ℕ) :
    ((equivMultiplicities f).symm D).val = idealSheafOfMultiplicities D :=
  (rfl)

/-- Multiplication of divisor ideals adds their multiplicities. -/
@[simp]
theorem multiplicities_mul {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) :
    multiplicities f (isEffectiveCartier_mul hI hJ) =
      multiplicities f hI + multiplicities f hJ := by
  ext x
  rw [Finsupp.add_apply, multiplicities_apply_eq_iff]
  rw [stalkIdeal_mul, stalkIdeal_eq_maximalIdeal_pow_multiplicities f hI,
    stalkIdeal_eq_maximalIdeal_pow_multiplicities f hJ, pow_add]

end TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

end
