/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# Effective Cartier divisors on smooth curves

On a quasi-compact smooth curve over a field, an effective Cartier divisor is determined
by the lengths of the local rings of its subscheme at the closed points. A finite family of
multiplicities determines the divisor whose ideal is the product of the corresponding powers
of the closed point ideals. The degree weights each multiplicity by the residue degree of
its point.

## References

* The Stacks Project, Tag 0B9D, effective Cartier divisors on smooth curves.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order TopologicalSpace IsLocalRing
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f]

private abbrev colength (I : X.IdealSheafData) (x : X) : ℕ :=
  (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x)).toNat

include f in
private theorem isRegularLocalRing_stalk_curve (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) :=
  haveI : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  isRegularLocalRing_stalk_of_smooth f x

include f in
private theorem exists_isDiscreteValuationRing_stalk_curve (x : CodimensionOnePoint X) :
    ∃ h : IsDomain (X.presheaf.stalk (x : X)),
      letI := h
      IsDiscreteValuationRing (X.presheaf.stalk (x : X)) := by
  have := isRegularLocalRing_stalk_curve f (x : X)
  exact ⟨inferInstance, inferInstance⟩

omit [SmoothOfRelativeDimension 1 f] in
/-- Away from codimension-one points of a scheme of dimension at most one over a field,
the divisor ideal has unit stalk. -/
theorem IsEffectiveCartier.stalkIdeal_eq_top_of_coheight_ne_one [RelativeDimensionLE 1 f]
    {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {x : X} (hx : coheight x ≠ 1) : I.stalkIdeal x = ⊤ := by
  have hzero : coheight x = 0 := Order.lt_one_iff.mp
    (lt_of_le_of_ne (coheight_le_of_relativeDimensionLE_of_field (d := 1) f x) hx)
  have : Ring.KrullDimLE 0 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr (by
    simp [ringKrullDim_stalk_eq_coheight, hzero])
  obtain ⟨a, ha, hIa⟩ := hI.exists_stalkIdeal_eq_span_singleton x
  rw [hIa, Ideal.span_singleton_eq_top]
  by_contra hnu
  obtain ⟨n, hn⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.mpr hnu
  exact zero_ne_one ((ha.pow n) (by simp [hn] : a ^ n • (0 : X.presheaf.stalk x) = a ^ n • 1))

omit [SmoothOfRelativeDimension 1 f] in
private theorem coheight_eq_one_of_mem_support [RelativeDimensionLE 1 f] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {x : X} (hx : x ∈ I.support) : coheight x = 1 := by
  by_contra h
  exact (I.mem_support_iff_stalkIdeal_ne_top x).mp hx
    (hI.stalkIdeal_eq_top_of_coheight_ne_one f h)

omit [SmoothOfRelativeDimension 1 f] in
private theorem isClosed_singleton_of_mem_support [RelativeDimensionLE 1 f] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {x : X} (hx : x ∈ I.support) : IsClosed {x} :=
  CodimensionOnePoint.isClosed_singleton_of_relativeDimensionLE
    ⟨x, coheight_eq_one_of_mem_support f hI hx⟩ f

section QuasiCompact

variable [QuasiCompact f]

include f in
/-- An effective Cartier divisor on a quasi-compact smooth curve has finite support. -/
theorem IsEffectiveCartier.finite_support_of_smoothOfRelativeDimension_one {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : (I.support : Set X).Finite := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  have : NoetherianSpace I.subscheme :=
    I.subschemeι.isClosedEmbedding.isEmbedding.isInducing.noetherianSpace
  have : T1Space I.subscheme := ⟨fun z ↦ by
    have hz : I.subschemeι z ∈ I.support := by
      rw [← SetLike.mem_coe, ← I.range_subschemeι]
      exact Set.mem_range_self z
    have hclosed := isClosed_singleton_of_mem_support f hI hz
    simpa only [← Set.image_singleton, Set.preimage_image_eq _
      I.subschemeι.isClosedEmbedding.injective] using hclosed.preimage I.subschemeι.continuous⟩
  have : Finite I.subscheme := NoetherianSpace.finite_of_t1Space
  rw [← I.range_subschemeι]
  exact Set.finite_range _

include f in
/-- An effective Cartier divisor on a quasi-compact smooth curve is finite over the field. -/
theorem IsEffectiveCartier.isFinite_subschemeι_comp_of_smoothOfRelativeDimension_one
    {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : IsFinite (I.subschemeι ≫ f) :=
  letI : X.Over (Spec (.of k)) := ⟨f⟩
  haveI : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  haveI : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  I.isFinite_subschemeι_comp_of_finite_support k
    (hI.finite_support_of_smoothOfRelativeDimension_one f)

end QuasiCompact

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

open Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f]

section QuasiCompact

variable [QuasiCompact f]

include f in
/-- The multiplicity of an effective Cartier divisor at each codimension-one point is the
length of the quotient of the local ring by the stalk of its ideal. -/
def multiplicities {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    CodimensionOnePoint X →₀ ℕ :=
  haveI : IsFinite (I.subschemeι ≫ f) :=
    hI.isFinite_subschemeι_comp_of_smoothOfRelativeDimension_one f
  Finsupp.ofSupportFinite (fun x ↦ colength I x)
    ((I.finite_support_length_stalkIdeal f).preimage Subtype.val_injective.injOn)

/-- Each coefficient is the colength of the corresponding stalk ideal. -/
@[simp]
theorem multiplicities_apply {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (x : CodimensionOnePoint X) :
    multiplicities f hI x =
      (Module.length (X.presheaf.stalk (x : X))
        (X.presheaf.stalk (x : X) ⧸ I.stalkIdeal x)).toNat :=
  congrFun Finsupp.ofSupportFinite_coe x

private theorem multiplicities_apply_colength {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (x : CodimensionOnePoint X) : multiplicities f hI x = colength I x :=
  multiplicities_apply f hI x

/-- The stalk ideal at a codimension-one point is the indicated power of its maximal ideal. -/
theorem stalkIdeal_eq_maximalIdeal_pow_multiplicities {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier)
    (x : CodimensionOnePoint X) :
    I.stalkIdeal x = maximalIdeal (X.presheaf.stalk (x : X)) ^ multiplicities f hI x := by
  obtain ⟨_, _⟩ := exists_isDiscreteValuationRing_stalk_curve f x
  rw [multiplicities_apply_colength]
  exact Ideal.eq_maximalIdeal_pow_length_quotient _ (hI.stalkIdeal_ne_bot x)

/-- The unit ideal has zero multiplicity at every point. -/
@[simp]
theorem multiplicities_top : multiplicities f (isEffectiveCartier_top X) = 0 := by
  ext x
  simp

end QuasiCompact
omit [SmoothOfRelativeDimension 1 f] in
/-- Outside codimension one the constructed ideal has unit stalk in relative dimension at most
one over a field. -/
theorem stalkIdeal_idealSheafOfMultiplicities_eq_top [RelativeDimensionLE 1 f]
    (D : CodimensionOnePoint X →₀ ℕ)
    {x : X} (hx : coheight x ≠ 1) : (idealSheafOfMultiplicities D).stalkIdeal x = ⊤ := by
  rw [stalkIdeal_idealSheafOfMultiplicities, ← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro y _
  have h : (y : X) ≠ x := fun h ↦ hx (h ▸ y.property)
  rw [Scheme.IdealSheafData.stalkIdeal_vanishingIdeal_closure_singleton_of_not_specializes
    (y.not_specializes_of_ne_of_relativeDimensionLE f h), Ideal.top_pow,
    Ideal.one_eq_top]
include f in
/-- Prescribed codimension-one multiplicities on a smooth curve give an effective Cartier
divisor. -/
theorem isEffectiveCartier_idealSheafOfMultiplicities_of_smoothOfRelativeDimension_one
    (D : CodimensionOnePoint X →₀ ℕ) :
    (idealSheafOfMultiplicities D).IsEffectiveCartier := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_curve f
  have : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x ↦ inferInstance
  have : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    fun x ↦ IsRegularLocalRing.uniqueFactorizationMonoid
  exact isEffectiveCartier_idealSheafOfMultiplicities D

variable [QuasiCompact f]

/-- The product of the powers reconstructed from the local colengths recovers the divisor. -/
@[simp]
theorem idealSheafOfMultiplicities_multiplicities {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : idealSheafOfMultiplicities (multiplicities f hI) = I := by
  have hstalk (x : X) :
      (idealSheafOfMultiplicities (multiplicities f hI)).stalkIdeal x = I.stalkIdeal x := by
    by_cases hx : coheight x = 1
    · let y : CodimensionOnePoint X := ⟨x, hx⟩
      have h := stalkIdeal_idealSheafOfMultiplicities_apply (multiplicities f hI) y
      rw [← stalkIdeal_eq_maximalIdeal_pow_multiplicities f hI] at h
      simpa only [y] using h
    · rw [stalkIdeal_idealSheafOfMultiplicities_eq_top f _ hx,
        hI.stalkIdeal_eq_top_of_coheight_ne_one f hx]
  exact le_antisymm (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (hstalk x).le)
    (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (hstalk x).ge)

/-- The closed point powers have the prescribed colengths. -/
@[simp]
theorem multiplicities_idealSheafOfMultiplicities (D : CodimensionOnePoint X →₀ ℕ) :
    multiplicities f
      (isEffectiveCartier_idealSheafOfMultiplicities_of_smoothOfRelativeDimension_one f D) = D := by
  ext x
  obtain ⟨_, _⟩ := exists_isDiscreteValuationRing_stalk_curve f x
  rw [multiplicities_apply, stalkIdeal_idealSheafOfMultiplicities_apply,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_natCast]

/-- Effective Cartier divisors on `X` correspond to finitely supported natural multiplicities
on the codimension-one points of `X`. -/
def equivMultiplicities : {I : X.IdealSheafData // I.IsEffectiveCartier} ≃
    (CodimensionOnePoint X →₀ ℕ) where
  toFun I := multiplicities f I.property
  invFun D := ⟨idealSheafOfMultiplicities D,
    isEffectiveCartier_idealSheafOfMultiplicities_of_smoothOfRelativeDimension_one f D⟩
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

/-- The rank of the subscheme of a divisor is its residue-degree-weighted multiplicity sum. -/
theorem finrank_eq_sum_multiplicities {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (s : Spec (.of k)) :
    (I.subschemeι ≫ f).finrank s = (multiplicities f hI).sum (fun x n ↦ f.residueDegree x * n) := by
  have : IsFinite (I.subschemeι ≫ f) :=
    hI.isFinite_subschemeι_comp_of_smoothOfRelativeDimension_one f
  rw [Scheme.Hom.finrank_comp_eq_finsum_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
  rw [← TauCeti.finsum_comp_eq_of_injective (g := Subtype.val (p := fun x : X ↦ coheight x = 1))
    Subtype.val_injective _ (fun x hx ↦ by
      have hout : x ∉ I.support := fun h ↦ hx ⟨⟨x, coheight_eq_one_of_mem_support f hI h⟩, rfl⟩
      have htop : I.stalkIdeal x = ⊤ := not_not.mp fun h ↦
        hout ((I.mem_support_iff_stalkIdeal_ne_top x).mpr h)
      simp [htop])]
  simp_rw [← multiplicities_apply f hI]
  rw [Finsupp.sum]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra h
  have hzero := Finsupp.notMem_support_iff.mp h
  apply hx
  exact mul_eq_zero_of_right _ hzero

/-- Multiplication of divisor ideals adds their multiplicities. -/
@[simp]
theorem multiplicities_mul {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) :
    multiplicities f (isEffectiveCartier_mul hI hJ) =
      multiplicities f hI + multiplicities f hJ := by
  ext x
  obtain ⟨_, _⟩ := exists_isDiscreteValuationRing_stalk_curve f x
  have hprod : (I * J).stalkIdeal x =
      maximalIdeal (X.presheaf.stalk (x : X)) ^
        (multiplicities f hI x + multiplicities f hJ x) := by
    rw [stalkIdeal_mul, stalkIdeal_eq_maximalIdeal_pow_multiplicities f hI,
      stalkIdeal_eq_maximalIdeal_pow_multiplicities f hJ, pow_add]
  rw [multiplicities_apply, hprod, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.toNat_natCast, Finsupp.add_apply]

/-- The effective Weil divisor with these multiplicities has degree equal to the rank of the
divisor subscheme over the field. -/
theorem relativeDegree_ofFinsupp_multiplicities {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (s : Spec (.of k)) :
    SchemeWeilDivisor.relativeDegree f (WeilDivisor.ofFinsupp (multiplicities f hI)) =
      ((I.subschemeι ≫ f).finrank s : ℤ) := by
  rw [finrank_eq_sum_multiplicities f hI, SchemeWeilDivisor.relativeDegree_apply]
  simp only [Finsupp.sum, WeilDivisor.support_ofFinsupp, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_ofFinsupp, mul_comm]

end TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

end
