/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.Galois.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Coinvariants

/-!
# Galois coinvariants and corestriction from a finite normal subextension

Let `L/F` be a normal extension, `E/F` a finite normal subextension and `M` a discrete
`Gal(L/F)`-module. The group `Gal(E/F)` acts on `Hⁿ(Gal(L/E), M)`, the subgroup `Gal(L/E)` of
`Gal(L/F)` being `E.fixingSubgroup`: an automorphism of `E` acts as the conjugation by any of its
extensions to `L`. Corestriction factors through the coinvariants of this action. When the induced
map is bijective, this file gives the isomorphism

```text
Hⁿ(Gal(L/E), M)_{Gal(E/F)} ≅ Hⁿ(Gal(L/F), M).
```

The bijectivity holds for `M` a `p`-primary torsion module and `cd_p Gal(L/F) ≤ n`, by
`TauCeti.CohomologicalDimensionLE.corestrictionCoinvariants_bijective`.

## Main definitions

* `IntermediateField.galoisConjRepresentation`: the representation of `Gal(E/F)` on
  `Hⁿ(Gal(L/E), M)`.
* `TauCeti.galoisCorestrictionCoinvariantsEquiv`: the isomorphism
  `Hⁿ(Gal(L/E), M)_{Gal(E/F)} ≃+ Hⁿ(Gal(L/F), M)` induced by corestriction.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (3.3.11).
-/

public section

namespace TauCeti

open ContCohomology _root_.TauCeti.ContinuousCohomology

open _root_.Representation (Coinvariants)

universe u v

variable {F : Type v} {L : Type u} [Field F] [Field L] [Algebra F L] [Normal F L]
  (E : IntermediateField F L) [Normal F E]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction Gal(L/F) M] (n : ℕ)

/-- **The Galois action on the cohomology of a normal subextension**: the representation of
`Gal(E/F)` on `Hⁿ(Gal(L/E), M)` in which `σ` acts as the conjugation by any extension of `σ` to an
automorphism of `L` (`IntermediateField.galoisConjRepresentation_restrictNormalHom`). -/
noncomputable def _root_.IntermediateField.galoisConjRepresentation :
    Representation ℤ Gal(E/F) (continuousCohomology n (ofDiscreteModule ℤ E.fixingSubgroup M)) :=
  haveI : LocallyCompactSpace E.fixingSubgroup :=
    E.fixingSubgroup_isClosed_of_isAlgebraic.locallyCompactSpace
  (quotientConjNormalRepresentation E.fixingSubgroup M n).comp
    (quotientFixingSubgroupEquiv F L E).symm.toMulEquiv.toMonoidHom

/-- The restriction of `σ ∈ Gal(L/F)` to `E` acts as the conjugation by `σ`. -/
@[simp]
theorem _root_.IntermediateField.galoisConjRepresentation_restrictNormalHom (σ : Gal(L/F)) :
    E.galoisConjRepresentation M n (AlgEquiv.restrictNormalHom E σ) =
      conjNormalRepresentation E.fixingSubgroup M n σ := by
  have : LocallyCompactSpace E.fixingSubgroup :=
    E.fixingSubgroup_isClosed_of_isAlgebraic.locallyCompactSpace
  rw [← quotientConjNormalRepresentation_mk, ← quotientFixingSubgroupEquiv_symm_restrictNormalHom]
  -- `galoisConjRepresentation` is by definition a composite of monoid homomorphisms
  rfl

/-- The conjugation representation of `Gal(L/F)` is that of `Gal(E/F)`, read through
restriction. -/
theorem _root_.IntermediateField.galoisConjRepresentation_comp_restrictNormalHom :
    (E.galoisConjRepresentation M n).comp (AlgEquiv.restrictNormalHom E) =
      conjNormalRepresentation E.fixingSubgroup M n :=
  MonoidHom.ext (E.galoisConjRepresentation_restrictNormalHom M n)

/-- The conjugation by `σ ∈ Gal(L/F)` is trivial on the coinvariants of `Gal(E/F)`. -/
@[simp]
theorem _root_.IntermediateField.coinvariantsMk_galois_conjNormalMap (σ : Gal(L/F))
    (x : continuousCohomology n (ofDiscreteModule ℤ E.fixingSubgroup M)) :
    Coinvariants.mk (E.galoisConjRepresentation M n) (conjNormalMap E.fixingSubgroup M σ n x) =
      Coinvariants.mk _ x := by
  rw [← conjNormalRepresentation_apply, ← E.galoisConjRepresentation_restrictNormalHom,
    Coinvariants.mk_self_apply]

variable {E M n} [FiniteDimensional F E] [ContinuousSMul Gal(L/F) M]

/-- **Corestriction as an isomorphism on Galois coinvariants**
`Hⁿ(Gal(L/E), M)_{Gal(E/F)} ≃ Hⁿ(Gal(L/F), M)`, for a finite normal subextension `E/F` of `L/F` for
which the map induced by corestriction is bijective. -/
noncomputable def galoisCorestrictionCoinvariantsEquiv
    (h : Function.Bijective
      (corestrictionCoinvariants E.fixingSubgroup M E.fixingSubgroup_isOpen n)) :
    (E.galoisConjRepresentation M n).Coinvariants ≃+
      continuousCohomology n (ofDiscreteModule ℤ Gal(L/F) M) :=
  corestrictionCoinvariantsEquiv (AlgEquiv.restrictNormalHom E)
    (AlgEquiv.restrictNormalHom_surjective L)
    (E.galoisConjRepresentation_comp_restrictNormalHom M n).symm h

/-- The isomorphism sends the class of `x` to its corestriction. -/
@[simp]
theorem galoisCorestrictionCoinvariantsEquiv_mk
    (h : Function.Bijective
      (corestrictionCoinvariants E.fixingSubgroup M E.fixingSubgroup_isOpen n))
    (x : continuousCohomology n (ofDiscreteModule ℤ E.fixingSubgroup M)) :
    galoisCorestrictionCoinvariantsEquiv h (Coinvariants.mk _ x) =
      corestriction E.fixingSubgroup M E.fixingSubgroup_isOpen n x :=
  corestrictionCoinvariantsEquiv_mk ..

/-- The inverse isomorphism sends the corestriction of `x` to the class of `x`. -/
@[simp]
theorem galoisCorestrictionCoinvariantsEquiv_symm_corestriction
    (h : Function.Bijective
      (corestrictionCoinvariants E.fixingSubgroup M E.fixingSubgroup_isOpen n))
    (x : continuousCohomology n (ofDiscreteModule ℤ E.fixingSubgroup M)) :
    (galoisCorestrictionCoinvariantsEquiv h).symm
        (corestriction E.fixingSubgroup M E.fixingSubgroup_isOpen n x) =
      Coinvariants.mk _ x :=
  corestrictionCoinvariantsEquiv_symm_corestriction ..

end TauCeti
