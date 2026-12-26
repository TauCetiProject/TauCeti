/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Infinity
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular
public import TauCeti.AlgebraicGeometry.SpecialFiber.Irreducible
public import TauCeti.AlgebraicGeometry.SpecialFiber.Reduced
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Regular

/-!
# The special fibre of the projective line over a local ring

Let `R` be a local ring with residue field `k`. The special fibre of the projective line `ℙ¹_R` is
the projective line `ℙ¹_k` (`TauCeti.AlgebraicGeometry.projectiveLine.specialFiberIso`), since the
formation of `ℙ¹` commutes with base change. Hence it is integral and, `k` being a field, regular.

Over a discrete valuation ring `R`, `ℙ¹_R` is regular
(`TauCeti.AlgebraicGeometry.projectiveLine.isRegular`) with all points of codimension at most two
(`TauCeti.AlgebraicGeometry.projectiveLine.coheight_le_two`), its generic point lies outside the
special fibre (`TauCeti.AlgebraicGeometry.projectiveLine.base_genericPoint_ne_closedPoint`), and
its special fibre is a single reduced component `C ≅ ℙ¹_k`:

* the component has multiplicity one
  (`TauCeti.AlgebraicGeometry.projectiveLine.specialFiberMultiplicity_eq_one`), and order one at
  every point of the special fibre
  (`TauCeti.AlgebraicGeometry.projectiveLine.stalkOrder_vanishingIdeal_closure_eq_one`);
* the generic point of the special fibre is not closed
  (`TauCeti.AlgebraicGeometry.projectiveLine.not_isClosed_singleton_of_base_eq_closedPoint`), and
  the closed points of the special fibre have two-dimensional local rings
  (`TauCeti.AlgebraicGeometry.projectiveLine.ringKrullDim_stalk_eq_two`). The point at infinity of
  the special fibre, the image of the closed point under the infinity section, is such a closed
  point (`TauCeti.AlgebraicGeometry.projectiveLine.isClosed_singleton_infinitySection_closedPoint`);
  it lies over the closed point and is `k`-rational, by `TauCeti.AlgebraicGeometry.section_apply`
  and `TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section` applied to
  `TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_over`.

Uniqueness of the component is
`AlgebraicGeometry.Scheme.Hom.subsingleton_toFinset_finite_setOf_base_eq_closedPoint`, applied
with the irreducibility of the special fibre recorded here, as the instance
`TauCeti.AlgebraicGeometry.projectiveLine.subsingleton_toFinset_finite_setOf_base_eq_closedPoint`;
the component itself, as an index of the intersection matrix of the special fibre, is
`TauCeti.AlgebraicGeometry.projectiveLine.specialFiberComponent`. At the point at infinity of the
special fibre, the local ring is two-dimensional
(`TauCeti.AlgebraicGeometry.projectiveLine.ringKrullDim_stalk_infinitySection_closedPoint`) and the
component has order one (`stalkOrder_specialFiberComponent_infinitySection_closedPoint`, in the
same namespace).
These are the properties of `ℙ¹_R` used by the intersection theory of its special fibre and of
its blowups at rational points.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Section 9.3,
  for `ℙ¹` over a discrete valuation ring as a regular minimal model.
* [The Stacks Project, Section 55.9](https://stacks.math.columbia.edu/tag/0C5Y), the special fibre
  of a regular model.
-/

public section

noncomputable section

open CategoryTheory Limits IsLocalRing Order

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

variable (R : Type u) [CommRing R]

section LocalRing

variable [IsLocalRing R]

/-- **The special fibre of `ℙ¹_R` is `ℙ¹_k`.** Over a local ring `R` with residue field `k`, the
special fibre of the projective line is the projective line over `k`, as base changes of `ℙ¹`. -/
def specialFiberIso :
    (specialFiber R (projectiveLine R ↘ Spec (.of R))).left ≅ projectiveLine (ResidueField R) :=
  (isPullback_specialFiber R _).isoIsPullback _ _
    (isPullback_baseChangeProjection R (ResidueField R))

/-- Under `specialFiberIso`, the inclusion of the special fibre into `ℙ¹_R` is the base-change
projection `ℙ¹_k ⟶ ℙ¹_R`. -/
@[reassoc (attr := simp)]
lemma specialFiberIso_hom_baseChangeProjection :
    (specialFiberIso R).hom ≫ baseChangeProjection R (ResidueField R) =
      specialFiberι R (projectiveLine R ↘ Spec (.of R)) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- Under `specialFiberIso`, the structure morphism of the special fibre is that of `ℙ¹_k`. -/
@[reassoc (attr := simp)]
lemma specialFiberIso_hom_over :
    (specialFiberIso R).hom ≫ (projectiveLine (ResidueField R) ↘ Spec (.of (ResidueField R))) =
      (specialFiber R (projectiveLine R ↘ Spec (.of R))).hom :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- Under `specialFiberIso`, the base-change projection `ℙ¹_k ⟶ ℙ¹_R` is the inclusion of the
special fibre. -/
@[reassoc (attr := simp)]
lemma specialFiberIso_inv_specialFiberι :
    (specialFiberIso R).inv ≫ specialFiberι R (projectiveLine R ↘ Spec (.of R)) =
      baseChangeProjection R (ResidueField R) :=
  IsPullback.isoIsPullback_inv_fst _ _ _ _

/-- Under `specialFiberIso`, the structure morphism of `ℙ¹_k` is that of the special fibre. The
structure morphism `(specialFiber R _).hom` is written in its simp normal form, the pullback
projection given by `specialFiber_hom`. -/
@[simp, reassoc]
lemma specialFiberIso_inv_over :
    (specialFiberIso R).inv ≫
        pullback.snd (projectiveLine R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (residue R))) =
      projectiveLine (ResidueField R) ↘ Spec (.of (ResidueField R)) :=
  IsPullback.isoIsPullback_inv_snd _ _ _ _

/-- The special fibre of `ℙ¹_R` over a local ring is integral, as a base change of the
geometrically integral morphism `ℙ¹_R ⟶ Spec R` to a field. In particular it is irreducible and
reduced. -/
instance isIntegral_specialFiber :
    IsIntegral (specialFiber R (projectiveLine R ↘ Spec (.of R))).left :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (isPullback_specialFiber R _)

/-- The special fibre of `ℙ¹_R` over a local ring is regular, being `ℙ¹` over the residue
field. -/
instance isRegular_specialFiber :
    IsRegular (specialFiber R (projectiveLine R ↘ Spec (.of R))).left :=
  .of_isOpenImmersion (specialFiberIso R).hom

end LocalRing

section DiscreteValuationRing

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The generic point of `ℙ¹_R` over a discrete valuation ring lies over the generic point of
`Spec R`, not over the closed point. -/
theorem base_genericPoint_ne_closedPoint :
    (projectiveLine R ↘ Spec (.of R)) (genericPoint (projectiveLine R)) ≠ closedPoint R :=
  Scheme.Hom.base_genericPoint_ne_closedPoint _ (IsDiscreteValuationRing.not_a_field R)

/-- **The component of the special fibre of `ℙ¹_R` has multiplicity one.** Over a discrete
valuation ring with uniformizer `π`, the unique component `ℙ¹_k` of the special fibre of `ℙ¹_R`
has multiplicity one in the divisor of `π`: the special fibre is reduced. -/
theorem specialFiberMultiplicity_eq_one {π : R} (hπ : maximalIdeal R = Ideal.span {π})
    (x : CodimensionOnePoint (projectiveLine R))
    (hx : (projectiveLine R ↘ Spec (.of R)) x = closedPoint R) :
    (projectiveLine R ↘ Spec (.of R)).specialFiberMultiplicity π x = 1 :=
  ((projectiveLine R ↘ Spec (.of R)).isReduced_specialFiber_iff_specialFiberMultiplicity_eq_one
    (base_genericPoint_ne_closedPoint R) hπ).mp inferInstance x hx

/-- **The component of the special fibre of `ℙ¹_R` has order one everywhere.** Over a discrete
valuation ring, the unique component of the special fibre of `ℙ¹_R` has order one at every point
`p` of the special fibre: a local equation of it, such as a uniformizer, lies in the maximal ideal
of `𝒪_{ℙ¹_R, p}` but not in its square. -/
theorem stalkOrder_vanishingIdeal_closure_eq_one (x : CodimensionOnePoint (projectiveLine R))
    (hx : (projectiveLine R ↘ Spec (.of R)) x = closedPoint R) {p : projectiveLine R}
    (hp : (projectiveLine R ↘ Spec (.of R)) p = closedPoint R) :
    (vanishingIdeal ⟨closure {(x : projectiveLine R)}, isClosed_closure⟩).stalkOrder p = 1 := by
  obtain ⟨z, rfl⟩ : p ∈ Set.range (specialFiberι R (projectiveLine R ↘ Spec (.of R))) := by
    rw [range_specialFiberι]
    exact hp
  exact (projectiveLine R ↘ Spec (.of R)).stalkOrder_vanishingIdeal_closure_specialFiberι_eq_one
    (base_genericPoint_ne_closedPoint R) hx (genericPoint_specializes _)
    (specializes_iff_mem_closure.mpr <| by
      rwa [(projectiveLine R ↘ Spec (.of R)).closure_eq_preimage_closedPoint_of_irreducibleSpace
        (base_genericPoint_ne_closedPoint R) x hx])
    (Ideal.fg_of_isNoetherianRing _)

/-- **The generic point of the special fibre of `ℙ¹_R` is not closed.** Over a discrete valuation
ring, a codimension-one point `x` of `ℙ¹_R` lying over the closed point is the generic point of the
special fibre `ℙ¹_k`, which has more than one point. -/
theorem not_isClosed_singleton_of_base_eq_closedPoint (x : CodimensionOnePoint (projectiveLine R))
    (hx : (projectiveLine R ↘ Spec (.of R)) x = closedPoint R) :
    ¬IsClosed {(x : projectiveLine R)} := by
  intro h
  have hcl := (projectiveLine R ↘ Spec (.of R)).closure_eq_preimage_closedPoint_of_irreducibleSpace
    (base_genericPoint_ne_closedPoint R) x hx
  rw [h.closure_eq, ← range_specialFiberι] at hcl
  have := isClosedImmersion_specialFiberι R (projectiveLine R ↘ Spec (.of R))
  have hinj : Function.Injective (baseChangeProjection R (ResidueField R)) := by
    rw [← specialFiberIso_inv_specialFiberι]
    exact (Scheme.Hom.isClosedEmbedding _).injective
  -- Every point of `ℙ¹_k` maps to `x`, but `ℙ¹_k` has two distinct points.
  have hmem (c : projectiveLine (ResidueField R)) :
      baseChangeProjection R (ResidueField R) c = x := by
    rw [← Set.mem_singleton_iff, hcl, ← specialFiberIso_inv_specialFiberι, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial (projectiveLine (ResidueField R)))
  exact hab (hinj ((hmem a).trans (hmem b).symm))

/-- **Closed points of the special fibre of `ℙ¹_R` have two-dimensional local rings.** Over a
discrete valuation ring, a closed point `p` of `ℙ¹_R` lying in the special fibre has a local ring
of Krull dimension two: it is a proper specialization of the generic point of the special fibre,
which is itself a proper specialization of the generic point of `ℙ¹_R`. -/
theorem ringKrullDim_stalk_eq_two {p : projectiveLine R} (hp : IsClosed {p})
    (hpc : (projectiveLine R ↘ Spec (.of R)) p = closedPoint R) :
    ringKrullDim ((projectiveLine R).presheaf.stalk p) = 2 := by
  have hη := base_genericPoint_ne_closedPoint R
  obtain ⟨ξ, hξ⟩ := (projectiveLine R ↘ Spec (.of R)).nonempty_setOf_base_eq_closedPoint hη
  have hcl := (projectiveLine R ↘ Spec (.of R)).closure_eq_preimage_closedPoint_of_irreducibleSpace
    hη ξ hξ
  have hξp : (ξ : projectiveLine R) ⤳ p :=
    specializes_iff_mem_closure.mpr (hcl ▸ hpc : p ∈ closure {(ξ : projectiveLine R)})
  -- `p` is closed but `ξ` is not, so `p` is a proper specialization of `ξ`.
  have h2 := ξ.two_le_coheight_of_specializes hξp fun h ↦
    not_isClosed_singleton_of_base_eq_closedPoint R ξ hξ ((h.antisymm hξp).eq ▸ hp)
  rw [ringKrullDim_stalk_eq_coheight, le_antisymm (coheight_le_two R p) h2]
  norm_cast

/-- The point at infinity of the special fibre of `ℙ¹_R` has a two-dimensional local ring. -/
theorem ringKrullDim_stalk_infinitySection_closedPoint :
    ringKrullDim ((projectiveLine R).presheaf.stalk (infinitySection R (closedPoint R))) = 2 :=
  ringKrullDim_stalk_eq_two R (isClosed_singleton_infinitySection_closedPoint R)
    (section_apply (infinitySection_over R) _)

/-- The special fibre of `ℙ¹_R` has only one component. -/
instance subsingleton_toFinset_finite_setOf_base_eq_closedPoint :
    Subsingleton ((projectiveLine R ↘ Spec (.of R)).finite_setOf_base_eq_closedPoint
      ((projectiveLine R ↘ Spec (.of R)).maximalIdeal_ne_bot_of_base_ne_closedPoint
        (base_genericPoint_ne_closedPoint R)) (base_genericPoint_ne_closedPoint R)).toFinset :=
  (projectiveLine R ↘ Spec (.of R)).subsingleton_toFinset_finite_setOf_base_eq_closedPoint
    (base_genericPoint_ne_closedPoint R)

/-- **The component of the special fibre of `ℙ¹_R`**, the special fibre `ℙ¹_k` itself, as an
index of the intersection matrix of the special fibre. It is the only one
(`TauCeti.AlgebraicGeometry.projectiveLine.subsingleton_toFinset_finite_setOf_base_eq_closedPoint`).
-/
def specialFiberComponent :
    ((projectiveLine R ↘ Spec (.of R)).finite_setOf_base_eq_closedPoint
      ((projectiveLine R ↘ Spec (.of R)).maximalIdeal_ne_bot_of_base_ne_closedPoint
        (base_genericPoint_ne_closedPoint R)) (base_genericPoint_ne_closedPoint R)).toFinset :=
  Classical.choice <| Finset.Nonempty.to_subtype <| (Set.Finite.toFinset_nonempty _).mpr <|
    (projectiveLine R ↘ Spec (.of R)).nonempty_setOf_base_eq_closedPoint
      (base_genericPoint_ne_closedPoint R)

/-- The component of the special fibre of `ℙ¹_R` has order one at the point at infinity. -/
theorem stalkOrder_specialFiberComponent_infinitySection_closedPoint :
    (vanishingIdeal ⟨closure {((specialFiberComponent R : CodimensionOnePoint (projectiveLine R)) :
      projectiveLine R)}, isClosed_closure⟩).stalkOrder (infinitySection R (closedPoint R)) = 1 :=
  stalkOrder_vanishingIdeal_closure_eq_one R _
    ((Set.Finite.mem_toFinset _).mp (specialFiberComponent R).property)
    (section_apply (infinitySection_over R) _)

end DiscreteValuationRing

end TauCeti.AlgebraicGeometry.projectiveLine
