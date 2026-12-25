/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.FieldTheory.TranscendentalSeparable
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Normal
import TauCeti.AlgebraicGeometry.Fibers.ResidueBaseChange
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Scheme.Normal.TranscendentalSeparable
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.SpecialFiber.EffectiveCartier
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme

/-!
# Normality of flat schemes over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`, and `X` a locally Noetherian scheme
flat over `R`. Its special fibre is an effective Cartier divisor whose complement is the generic
fibre, so the results of `TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Normal` compare
normality of `X` with properties of its two fibres.

* **Normality from the fibres.** If the generic fibre is normal and the special fibre is reduced,
  then `X` is normal. If the special fibre is geometrically reduced, the same applies to the base
  change `X_S` of `X` to any discrete valuation ring `S` local over `R`, provided that `X_S` is
  locally Noetherian, for instance because `X` is locally of finite type over `R`, and that its
  generic fibre is normal. Here `R` can be any local ring. This gives the normality of integral
  models after a ramified extension of the base, where regularity is usually lost.
* **Reducedness of the special fibre.** If `X` is normal, then its special fibre has no embedded
  points, and it is reduced as soon as it is reduced at its generic points or on a dense open. This
  part needs neither flatness nor a discrete valuation ring, only a local base ring with principal
  maximal ideal.

For the first part flatness is needed: the disjoint union of `Spec K` and a non-normal reduced
scheme over the residue field is not normal, though it has normal generic fibre and reduced special
fibre. So is reducedness of the special fibre: the cusp `x ^ 2 = t ^ 3` over `k[t]_(t)` is flat with
normal generic fibre, and is not normal.

## Main results

All are in the namespace `AlgebraicGeometry.Scheme.Hom`.

* `isNormalScheme_of_isNormalScheme_genericFiber_of_isReduced_specialFiber`: a flat locally
  Noetherian scheme over a discrete valuation ring with normal generic fibre and reduced special
  fibre is normal.
* `isNormalScheme_genericFiber_of_geometricallyReduced_specialFiber`: normality of the base
  change `X_S` of a flat scheme `X` over a local ring to a discrete valuation ring `S` local over
  it, if the special fibre of `X` is geometrically reduced, `X_S` is locally Noetherian and the
  generic fibre of `X_S` is normal.
* `isNormalScheme_genericFiber_of_isTranscendentalSeparable`: the same conclusion for `X`
  flat and locally of finite type with geometrically reduced special fibre, from normality of the
  fibre over an intermediate field `K`, if the fraction field of `S` is separable over `K`, not
  necessarily algebraic or finitely generated.
* `isReduced_specialFiber_iff_forall_mem_genericPoints` and `isReduced_specialFiber_of_dense`: the
  special fibre of a locally Noetherian normal scheme over a local ring with principal maximal ideal
  is reduced if it is so at its generic points, or on a dense open subscheme.

## References

* [Stacks Project, Lemma 10.157.4](https://stacks.math.columbia.edu/tag/031S), Serre's criterion
  for normality.
-/

public section

universe u

open CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

section Reduced

variable {R : Type u} [CommRing R] [IsLocalRing R] [(maximalIdeal R).IsPrincipal]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsLocallyNoetherian X] [IsNormalScheme X]

/-- Let `R` be a local ring with principal maximal ideal, for instance a discrete valuation ring.
The special fibre of a locally Noetherian normal scheme over `R` is reduced if and only if its local
rings at the generic points of its irreducible components are reduced. -/
theorem isReduced_specialFiber_iff_forall_mem_genericPoints :
    IsReduced (specialFiber R toBase).left ↔ ∀ z ∈ genericPoints (specialFiber R toBase).left,
      _root_.IsReduced ((specialFiber R toBase).left.presheaf.stalk z) :=
  have := isClosedImmersion_specialFiberι R toBase
  (specialFiberι R toBase).isReduced_iff_forall_mem_genericPoints_of_isPrincipal
    (isPrincipal_stalkIdeal_ker_specialFiberι R toBase)

/-- Let `R` be a local ring with principal maximal ideal, for instance a discrete valuation ring.
The special fibre of a locally Noetherian normal scheme over `R` is reduced if a dense open
subscheme of it is reduced. -/
theorem isReduced_specialFiber_of_dense (V : (specialFiber R toBase).left.Opens)
    (hV : Dense (V : Set (specialFiber R toBase).left)) [IsReduced V] :
    IsReduced (specialFiber R toBase).left :=
  have := isClosedImmersion_specialFiberι R toBase
  (specialFiberι R toBase).isReduced_of_dense_of_isPrincipal
    (isPrincipal_stalkIdeal_ker_specialFiberι R toBase) V hV

end Reduced

/-- **Normality from the fibres over a discrete valuation ring.** Let `X` be a locally Noetherian
scheme flat over a discrete valuation ring `R` with fraction field `K`. If the generic fibre of `X`
is normal and its special fibre is reduced, then `X` is normal. -/
theorem isNormalScheme_of_isNormalScheme_genericFiber_of_isReduced_specialFiber
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (toBase : X ⟶ Spec (.of R)) [Flat toBase] [IsLocallyNoetherian X]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    [IsNormalScheme (genericFiber R K toBase).left] [IsReduced (specialFiber R toBase).left] :
    IsNormalScheme X := by
  have := isClosedImmersion_specialFiberι R toBase
  have := isOpenImmersion_genericFiberι R K toBase
  have : IsReduced (specialFiberι R toBase).ker.subscheme :=
    (specialFiberι R toBase).isReduced_image
  refine (isEffectiveCartier_ker_specialFiberι_of_isDiscreteValuationRing
    toBase).isNormalScheme_of_isReduced_subscheme fun x hx ↦ ?_
  -- A point outside the special fibre lies on the generic fibre, which is open in `X`.
  obtain ⟨y, rfl⟩ := (range_genericFiberι_of_isDiscreteValuationRing R K toBase).ge
    fun h ↦ hx ((specialFiberι R toBase).range_subset_ker_support
      ((range_specialFiberι R toBase).ge (Set.mem_singleton_iff.mpr h)))
  exact ((genericFiberι R K toBase).isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion
    y).mpr ⟨inferInstance, inferInstance⟩

section BaseChange

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
  [Flat toBase]
  (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
  [IsLocalHom (algebraMap R S)] [GeometricallyReduced (specialFiber R toBase).hom]

/-- **Normality after base change to a discrete valuation ring.** Let `R → S` be a local
homomorphism from a local ring to a discrete valuation ring, for instance an extension of discrete
valuation rings. Let `L` be the fraction field of `S`, and `X` a flat scheme over `R` with
geometrically reduced special fibre. If the base change `X_S` is locally Noetherian and `X_L` is
normal, then `X_S` is normal. -/
theorem isNormalScheme_genericFiber_of_geometricallyReduced_specialFiber
    [IsLocallyNoetherian (genericFiber R S toBase).left]
    (L : Type u) [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [IsNormalScheme (genericFiber R L toBase).left] :
    IsNormalScheme (genericFiber R S toBase).left := by
  have : IsNormalScheme (genericFiber S L (genericFiber R S toBase).hom).left :=
    .of_isOpenImmersion (genericFiberTowerIso R S L toBase).hom
  have : IsReduced (genericFiber (ResidueField R) (ResidueField S)
      (specialFiber R toBase).hom).left :=
    isReduced_pullback_of_geometricallyReduced (specialFiber R toBase).hom _
  have : IsReduced (specialFiber S (genericFiber R S toBase).hom).left :=
    isReduced_of_isOpenImmersion (specialFiberBaseChangeIso toBase).hom
  have : Flat (genericFiber R S toBase).hom := by
    rw [genericFiber_hom]
    infer_instance
  exact isNormalScheme_of_isNormalScheme_genericFiber_of_isReduced_specialFiber
    (genericFiber R S toBase).hom L

/-- Let `R → S` be a local homomorphism from a local ring to a discrete valuation ring, `L` the
fraction field of `S`, and `K` an intermediate field of `R → L` such that `L / K` is separable, not
necessarily algebraic or finitely generated. For instance, `R` is a discrete valuation ring with
fraction field `K`, and `L` is finite separable over `K`. If `X` is flat and locally of finite type
over `R` with `X_K` normal and geometrically reduced special fibre, then the base change `X_S` is
normal. -/
theorem isNormalScheme_genericFiber_of_isTranscendentalSeparable [LocallyOfFiniteType toBase]
    (K L : Type u) [Field K] [Algebra R K] [Field L] [Algebra S L]
    [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra K L] [IsScalarTower R K L] [Algebra.IsTranscendentalSeparable K L]
    [IsNormalScheme (genericFiber R K toBase).left] :
    IsNormalScheme (genericFiber R S toBase).left := by
  have : IsNormalScheme (genericFiber K L (genericFiber R K toBase).hom).left :=
    isNormalScheme_pullback_of_isTranscendentalSeparable (genericFiber R K toBase).hom
  have : IsNormalScheme (genericFiber R L toBase).left :=
    .of_isOpenImmersion (genericFiberTowerIso R K L toBase).inv
  have : LocallyOfFiniteType (genericFiber R S toBase).hom := by
    rw [genericFiber_hom]
    infer_instance
  have : IsLocallyNoetherian (genericFiber R S toBase).left :=
    LocallyOfFiniteType.isLocallyNoetherian (genericFiber R S toBase).hom
  exact isNormalScheme_genericFiber_of_geometricallyReduced_specialFiber toBase S L

end BaseChange

end AlgebraicGeometry.Scheme.Hom
