/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Stalk.MinimalPrimes
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.SerreCondition.Localization
import TauCeti.RingTheory.SerreCondition.Normal
import TauCeti.RingTheory.SerreCondition.Quotient

/-!
# Principal closed subschemes, normality and reducedness

Let `Z` be a closed subscheme of a locally Noetherian scheme `X`. If the ideal sheaf of `Z` is an
effective Cartier divisor, the local ring of `Z` at a point is the quotient of that of `X` by a
nonzerodivisor, so Serre's conditions pass between `X` and `Z` with a shift by one
(`TauCeti.RingTheory.SerreCondition.Quotient`). This has two consequences.

* If `Z` is reduced and `X` is normal at the points outside `Z`, then `X` is normal: `(R₀)` and
  `(S₁)` for `Z` give `(R₁)` and `(S₂)` for `X`.
* If `X` is normal, then `Z` satisfies `(S₁)`, that is, it has no embedded points. So `Z` is reduced
  as soon as it is reduced at the generic points of its irreducible components, for instance if it
  has a reduced dense open subscheme. Here it is enough that the ideal of `Z` in each local ring of
  `X` is principal: that local ring is a domain, so a generator is zero or a nonzerodivisor.

The second statement does not say that `Z` is reduced: the normal surface `x ^ 2 = t y` contains the
non-reduced divisor `t = 0`. When `X` is integral with factorial local rings and `Z` is the zero
scheme of a function, the condition at the generic points is a bound on orders of vanishing, in
`TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Reduced`.

## Main results

* `IsEffectiveCartier.isNormalScheme_of_isReduced_subscheme`, in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`: a locally Noetherian scheme which is normal outside a
  reduced effective Cartier divisor is normal.
* `AlgebraicGeometry.Scheme.Hom.isReduced_iff_forall_mem_genericPoints_of_isPrincipal`: a locally
  principal closed subscheme of a locally Noetherian normal scheme is reduced if and only if it is
  reduced at its generic points.
* `AlgebraicGeometry.Scheme.Hom.isReduced_of_dense_of_isPrincipal`: such a closed subscheme is
  reduced if a dense open subscheme of it is.

## References

* [Stacks Project, Lemma 10.157.3](https://stacks.math.columbia.edu/tag/031R) and
  [Lemma 10.157.4](https://stacks.math.columbia.edu/tag/031S), Serre's criteria for reducedness and
  normality.
-/

public section

universe u

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- **Normality from a reduced divisor.** Let `I` be the ideal sheaf of an effective Cartier divisor
on a locally Noetherian scheme `X`. If the divisor is reduced and the local rings of `X` at the
points outside it are integrally closed domains, then `X` is normal. -/
theorem IdealSheafData.IsEffectiveCartier.isNormalScheme_of_isReduced_subscheme
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) [IsReduced I.subscheme]
    (h : ∀ x ∉ I.support, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsNormalScheme X := by
  -- On an affine chart `U` where the divisor has equation `a`, apply the criterion to `Γ(X, U)`.
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  obtain ⟨U, hxU, a, ha, hUa⟩ := (IdealSheafData.isEffectiveCartier_iff I).mp hI x
  refine ⟨U, hxU, (isNormalScheme_Spec_iff_forall_localization _).mpr ?_⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  have : _root_.IsReduced (Γ(X, U) ⧸ Ideal.span {a}) := hUa ▸
    isReduced_of_injective _ (I.subschemeObjIso U).commRingCatIsoToRingEquiv.symm.injective
  refine TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isReduced_quotient
    (isLeftRegular_iff_isRegular.mp ha.isLeftRegular).mem_nonZeroDivisors fun p _ hap ↦ ?_
  -- A prime `p` not containing `a` is a point of `U` outside the divisor.
  let q : Spec Γ(X, U) := ⟨p, ‹_›⟩
  have hq : U.property.fromSpec q ∉ I.support := fun hmem ↦ by
    have hz : q ∈ U.property.fromSpec ⁻¹' X.zeroLocus (I.ideal U : Set Γ(X, U)) :=
      (IdealSheafData.mem_support_iff_of_mem
        (U.property.range_fromSpec.le (Set.mem_range_self q))).mp hmem
    rw [U.property.fromSpec_preimage_zeroLocus] at hz
    exact hap (hz (hUa ▸ Ideal.mem_span_singleton_self a))
  have := U.property.isOpenImmersion_fromSpec
  obtain ⟨_, _⟩ := (U.property.fromSpec.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion
    q).mp (h _ hq)
  let e := (Spec.stalkIso Γ(X, U) q).commRingCatIsoToRingEquiv
  exact ⟨e.symm.toMulEquiv.isDomain _, .of_equiv e⟩

namespace Hom

variable [IsNormalScheme X] {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι]

/-- **Reducedness of a locally principal closed subscheme is generic.** Let `ι : Z ⟶ X` be a closed
immersion into a locally Noetherian normal scheme whose ideal is principal in the local ring of `X`
at every point of `Z`. Then `Z` is reduced if and only if its local rings at the generic points of
its irreducible components are reduced. -/
theorem isReduced_iff_forall_mem_genericPoints_of_isPrincipal
    (h : ∀ z, (ι.ker.stalkIdeal (ι z)).IsPrincipal) :
    IsReduced Z ↔ ∀ z ∈ genericPoints Z, _root_.IsReduced (Z.presheaf.stalk z) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian ι
  refine Scheme.isReduced_iff_forall_mem_genericPoints_of_satisfiesSerreS_one fun z ↦ ?_
  -- The local ring of `Z` at `z` is the quotient of `A = 𝒪_{X,ι(z)}` by a principal ideal `(a)`.
  obtain ⟨a, hspan⟩ := h z
  rw [← ker_stalkMap_of_isClosedImmersion, Ideal.submodule_span_eq] at hspan
  let e := (Ideal.quotEquivOfEq hspan.symm).trans
    (RingHom.quotientKerEquivOfSurjective (ι.stalkMap_surjective z))
  have hS := TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed
      (X.presheaf.stalk (ι z)))
  by_cases ha : a = 0
  · exact (hS.mono one_le_two).of_ringEquiv ((RingEquiv.quotientBot _).symm.trans
      ((Ideal.quotEquivOfEq (by simp [ha])).trans e))
  · exact (hS.quotient_span_singleton (n := 1) (mem_nonZeroDivisors_of_ne_zero ha)).of_ringEquiv e

/-- Let `ι : Z ⟶ X` be a closed immersion into a locally Noetherian normal scheme whose ideal is
principal in the local ring of `X` at every point of `Z`. If a dense open subscheme of `Z` is
reduced, so is `Z`. -/
theorem isReduced_of_dense_of_isPrincipal (h : ∀ z, (ι.ker.stalkIdeal (ι z)).IsPrincipal)
    (V : Z.Opens) (hV : Dense (V : Set Z)) [IsReduced V] : IsReduced Z :=
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian ι
  (ι.isReduced_iff_forall_mem_genericPoints_of_isPrincipal h).mpr fun z hz ↦
    let y : V.toScheme := ⟨z, V.genericPoints_subset_of_dense hV hz⟩
    isReduced_of_injective _ (V.stalkIso y).commRingCatIsoToRingEquiv.symm.injective

end Hom

end AlgebraicGeometry.Scheme
