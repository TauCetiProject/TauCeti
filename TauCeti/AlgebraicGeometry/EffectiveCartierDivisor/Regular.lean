/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
import TauCeti.RingTheory.RegularLocalRing.OfQuotient

/-!
# Regular immersions and ambient regularity for effective Cartier divisors

An effective Cartier divisor is a regular immersion of codimension one.
If an effective Cartier divisor on a locally Noetherian scheme has regular local rings,
then the ambient local rings at points of the divisor are regular. No regularity is required
away from the divisor. A regular effective Cartier divisor has stalk order one everywhere
on its support. This supplies the local regularity condition needed to extend covers
across a regular divisor. More generally, a closed subscheme that is regular at a point where the
ambient scheme is regular, and whose ideal does not vanish there, has stalk order one at that point
(`AlgebraicGeometry.Scheme.Hom.stalkOrder_ker_apply_eq_one_of_isRegularLocalRing`).

On an affine chart with equation `a`, the divisor has coordinate ring `A/(a)`. Regularity of
the divisor makes this quotient regular, and regularity lifts at primes containing `a`
because `a` is a nonzerodivisor.

## References

* [Stacks Project, Lemma 58.31.3](https://stacks.math.columbia.edu/tag/0EYE).
* [Stacks Project, Lemma 10.106.7](https://stacks.math.columbia.edu/tag/00NU).
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- The closed immersion of an effective Cartier divisor is regular of codimension one. -/
theorem IsEffectiveCartier.isRegularImmersion_subschemeι (hI : I.IsEffectiveCartier) :
    I.subschemeι.IsRegularImmersion 1 := by
  rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion, ker_subschemeι, isLocallyRegular_iff]
  intro x hx
  obtain ⟨U, hxU, a, ha, hspan⟩ := (isEffectiveCartier_iff I).mp hI x
  refine ⟨U, hxU, [a], rfl, ?_, ?_⟩
  · rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨?_, ?_⟩
    · exact ha.isLeftRegular.isSMulRegular
    · rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_singleton, ← hspan]
      exact fun he ↦ by
        have hmem := (mem_support_iff_of_mem hxU).mp hx
        rw [← he, Submodule.top_coe, Scheme.zeroLocus_univ] at hmem
        exact hmem hxU
  · simpa only [Ideal.ofList_singleton] using hspan

variable [IsLocallyNoetherian X]

/-- If an effective Cartier divisor has regular local rings, then the ambient local rings
at all points of its support are regular. The ambient scheme need not be regular off the
divisor. -/
theorem IsEffectiveCartier.isRegularLocalRing_stalk_of_mem_support
    (hI : I.IsEffectiveCartier)
    (hD : ∀ y : I.subscheme, IsRegularLocalRing (I.subscheme.presheaf.stalk y))
    {x : X} (hx : x ∈ I.support) : IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hxU, a, ha, hUa⟩ := (isEffectiveCartier_iff I).mp hI x
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  have hV : IsAffineOpen (I.subschemeι ⁻¹ᵁ U.val) := U.property.preimage I.subschemeι
  have : IsNoetherianRing Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.val) :=
    IsLocallyNoetherian.component_noetherian ⟨_, hV⟩
  have : IsRegularRing Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.val) :=
    (TauCeti.AlgebraicGeometry.isRegularRing_iff_isRegularLocalRing_stalk hV).mpr
      fun y _ ↦ hD y
  have : IsRegularRing (Γ(X, U) ⧸ I.ideal U) :=
    .of_ringEquiv (I.subschemeObjIso U).commRingCatIsoToRingEquiv
  have : IsRegularRing (Γ(X, U) ⧸ Ideal.span {a}) := hUa ▸ ‹IsRegularRing _›
  let P := (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have := U.property.isLocalization_stalk ⟨x, hxU⟩
  have haP : a ∈ P := by
    by_contra haP
    have hunit := (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) P a).mpr haP
    have hz := (mem_support_iff_of_mem hxU).mp hx
    exact (X.mem_zeroLocus_iff _ x).mp hz a
      (hUa ▸ Ideal.mem_span_singleton_self a) ((X.mem_basicOpen a x hxU).mpr hunit)
  have := TauCeti.IsRegularLocalRing.localization_of_isRegularRing_quotient
    (isLeftRegular_iff_isRegular.mp ha.isLeftRegular).mem_nonZeroDivisors P haP
  exact .of_ringEquiv (IsLocalization.algEquiv P.primeCompl
    (Localization.AtPrime P) (X.presheaf.stalk x)).toRingEquiv

/-- An effective Cartier divisor has order one at the image of a point where its local ring
is regular. -/
@[simp]
theorem IsEffectiveCartier.stalkOrder_subschemeι_eq_one_of_isRegularLocalRing
    (hI : I.IsEffectiveCartier) (z : I.subscheme)
    [IsRegularLocalRing (I.subscheme.presheaf.stalk z)] :
    I.stalkOrder (I.subschemeι z) = 1 := by
  have hx : I.subschemeι z ∈ I.support := I.range_subschemeι.le (Set.mem_range_self z)
  have : IsRegularLocalRing (X.presheaf.stalk (I.subschemeι z) ⧸
      I.stalkIdeal (I.subschemeι z)) :=
    .of_ringEquiv (I.stalkQuotientStalkIdealEquiv z).symm
  obtain ⟨a, ha, heq⟩ := hI.exists_stalkIdeal_eq_span_singleton (I.subschemeι z)
  have : IsRegularLocalRing (X.presheaf.stalk (I.subschemeι z) ⧸ Ideal.span {a}) :=
    heq ▸ ‹IsRegularLocalRing (X.presheaf.stalk (I.subschemeι z) ⧸ _)›
  have ham : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (I.subschemeι z)) :=
    IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top _).mp hx)
      (heq ▸ Ideal.mem_span_singleton_self a)
  have := TauCeti.IsRegularLocalRing.of_quotient_nonZeroDivisor _ ham
    (isLeftRegular_iff_isRegular.mp ha.isLeftRegular).mem_nonZeroDivisors
  have hne : I.stalkIdeal (I.subschemeι z) ≠ ⊥ := by
    rw [heq, ne_eq, Ideal.span_singleton_eq_bot]
    exact ha.isLeftRegular.ne_zero
  obtain ⟨b, hb, hb₂⟩ :=
    (I.stalkIdeal (I.subschemeι z)).exists_mem_notMem_maximalIdeal_sq_of_quotient hne
  have hlt : I.stalkOrder (I.subschemeι z) < 2 :=
    lt_of_not_ge fun h ↦ hb₂ (((I.natCast_le_stalkOrder_iff _ 2).mp h) hb)
  have hle := (I.one_le_stalkOrder_iff _).mpr hx
  exact le_antisymm (Order.le_of_lt_add_one hlt) hle

/-- A regular effective Cartier divisor has order one at every point of its support. -/
@[simp]
theorem IsEffectiveCartier.stalkOrder_eq_one_of_isRegular (hI : I.IsEffectiveCartier)
    [TauCeti.AlgebraicGeometry.IsRegular I.subscheme] {x : X} (hx : x ∈ I.support) :
    I.stalkOrder x = 1 := by
  obtain ⟨z, rfl⟩ := (I.range_subschemeι ▸ hx : x ∈ Set.range I.subschemeι)
  exact hI.stalkOrder_subschemeι_eq_one_of_isRegularLocalRing z

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}}

/-- **A regular closed subscheme of a regular scheme has order one.** Let `f : Z ⟶ X` be a closed
immersion and `z` a point of `Z` at which both `Z` and `X` have regular local rings. If the ideal
sheaf of `f` does not vanish at `f z`, it has order one there: its stalk lies in the maximal ideal
of `𝒪_{X,f z}` but not in its square. No effective Cartier hypothesis is needed. -/
theorem stalkOrder_ker_apply_eq_one_of_isRegularLocalRing (f : Z ⟶ X) [IsClosedImmersion f]
    (z : Z) [IsRegularLocalRing (X.presheaf.stalk (f z))]
    [IsRegularLocalRing (Z.presheaf.stalk z)] (hne : f.ker.stalkIdeal (f z) ≠ ⊥) :
    f.ker.stalkOrder (f z) = 1 := by
  -- The quotient of `𝒪_{X,f z}` by the stalk of the ideal sheaf is the local ring `𝒪_{Z,z}`.
  have : IsRegularLocalRing (X.presheaf.stalk (f z) ⧸ f.ker.stalkIdeal (f z)) :=
    .of_ringEquiv ((Ideal.quotEquivOfEq (f.ker_stalkMap_of_isClosedImmersion z).symm).trans
      (RingHom.quotientKerEquivOfSurjective (f.stalkMap_surjective z))).symm
  obtain ⟨b, hb, hb₂⟩ := (f.ker.stalkIdeal (f z)).exists_mem_notMem_maximalIdeal_sq_of_quotient hne
  have hlt : f.ker.stalkOrder (f z) < 2 :=
    lt_of_not_ge fun h ↦ hb₂ (((f.ker.natCast_le_stalkOrder_iff _ 2).mp h) hb)
  have hle : 1 ≤ f.ker.stalkOrder (f z) := by
    rw [IdealSheafData.one_le_stalkOrder_iff, ← SetLike.mem_coe, support_ker]
    exact subset_closure (Set.mem_range_self z)
  exact le_antisymm (Order.le_of_lt_add_one hlt) hle

end AlgebraicGeometry.Scheme.Hom
