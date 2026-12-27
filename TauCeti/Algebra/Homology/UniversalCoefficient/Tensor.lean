/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Cochain
public import TauCeti.CategoryTheory.Monoidal.Tor.Basic
import TauCeti.Algebra.Homology.Single.MapBifunctor

/-!
# The universal coefficient sequence of a cochain complex

Let `L` be a cochain complex of modules over a commutative ring `R`, indexed by `ℤ`, whose cycles
`Z^q(L)` and quotients `L^q / Z^q(L)` are projective, for instance a complex of projective modules
over a principal ideal domain. For every `R`-module `M`, the tensor product `M[0] ⊗ L` of `L` with
the complex `M[0]` concentrated in degree `0` has terms `M ⊗ L^q`, and the **universal coefficient
sequence**

`0 ⟶ M ⊗ Hⁿ(L) ⟶ Hⁿ(M[0] ⊗ L) ⟶ Tor₁(M, Hⁿ⁺¹(L)) ⟶ 0`

is exact (`CochainComplex.homologyUniversalCoefficientShortComplex_shortExact`). The `Tor` term
sits in degree `n + 1` because the differential raises the degree. No hypothesis is imposed on `M`.

This is the Künneth sequence of `M[0]` and `L` (`CochainComplex.homologyKunnethShortComplex`), in
which the homology of `M[0]` is `M` in degree `0` and zero elsewhere, so that the coproducts over
`p + q = n` and `p + q = n + 1` of its first and third terms reduce to the single summands with
`p = 0` (`CochainComplex.homologyKunnethSingleIso`, `CochainComplex.homologyTorSingleIso`, both
instances of `HomologicalComplex.mapBifunctorMapObjSingleHomologyIso`).

A complex built from free modules over `R` and then given coefficients in an `R`-algebra `S`, by
extension of scalars in each degree, is of the form `S[0] ⊗ L` once its scalars are restricted to
`R` (`TauCeti.complexBaseChangeCompRestrictScalarsIso`), so this sequence computes its homology
from the homology of `L`. The universal coefficient sequence for cohomology, with `Hom` and `Ext¹`
in place of the tensor product and `Tor₁`, is in
`TauCeti.Algebra.Homology.UniversalCoefficient.Basic`.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.2, the universal coefficient
  theorem for homology.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (L : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The first term `⨁_{p + q = n} Hᵖ(M[0]) ⊗ H^q(L)` of the Künneth sequence of `M[0]` and `L` is
`M ⊗ Hⁿ(L)`. -/
def homologyKunnethSingleIso (n : ℤ) :
    GradedObject.mapBifunctorMapObj (curriedTensor (ModuleCat.{u} R)) (fun x ↦ x.1 + x.2)
        (fun p ↦ ((single _ (.up ℤ) 0).obj M).homology p) (fun q ↦ L.homology q) n ≅
      M ⊗ L.homology n :=
  mapBifunctorMapObjSingleHomologyIso _ M (fun q ↦ L.homology q) (curriedTensor _)
    (fun _ hZ Y ↦ (curriedTensor (ModuleCat.{u} R)).flip.obj Y |>.map_isZero hZ) n

/-- On the summand `H⁰(M[0]) ⊗ Hⁿ(L)`, the identification
`CochainComplex.homologyKunnethSingleIso` is the identification of `H⁰(M[0])` with `M`, tensored
with `Hⁿ(L)`. -/
@[reassoc (attr := simp)]
lemma ι_homologyKunnethSingleIso_hom (n : ℤ) :
    GradedObject.ιMapBifunctorMapObj (curriedTensor (ModuleCat.{u} R))
        (fun x : ℤ × ℤ ↦ x.1 + x.2) (fun p ↦ ((single _ (.up ℤ) 0).obj M).homology p)
          (fun q ↦ L.homology q) 0 n n (zero_add n) ≫
      (homologyKunnethSingleIso M L n).hom =
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom ▷ L.homology n :=
  ι_mapBifunctorMapObjSingleHomologyIso_hom _ _ _ _ _ n

/-- The third term `⨁_{p + q = n} Tor₁(Hᵖ(M[0]), H^q(L))` of the Künneth sequence of `M[0]` and
`L` is `Tor₁(M, Hⁿ(L))`. -/
def homologyTorSingleIso (n : ℤ) :
    homologyTor ((single _ (.up ℤ) 0).obj M) L n ≅
      ((Tor (ModuleCat.{u} R) 1).obj M).obj (L.homology n) :=
  mapBifunctorMapObjSingleHomologyIso _ M (fun q ↦ L.homology q) (Tor _ 1)
    (fun _ hZ Y ↦ isZero_Tor_of_isZero_left hZ Y 1) n

/-- On the summand `Tor₁(H⁰(M[0]), Hⁿ(L))`, the identification `CochainComplex.homologyTorSingleIso`
is induced by the identification of `H⁰(M[0])` with `M`. -/
@[reassoc (attr := simp)]
lemma ι_homologyTorSingleIso_hom (n : ℤ) :
    GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{u} R) 1) (fun x : ℤ × ℤ ↦ x.1 + x.2)
        (fun p ↦ ((single _ (.up ℤ) 0).obj M).homology p) (fun q ↦ L.homology q) 0 n n
          (zero_add n) ≫
      (homologyTorSingleIso M L n).hom =
    ((Tor (ModuleCat.{u} R) 1).map (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom).app
      (L.homology n) :=
  ι_mapBifunctorMapObjSingleHomologyIso_hom _ _ _ _ _ n

section Projective

variable [∀ q, Projective (cokernel (L.iCycles q))] [∀ q, Projective (L.cycles q)]

/-- **The universal coefficient short complex** `M ⊗ Hⁿ(L) ⟶ Hⁿ(M[0] ⊗ L) ⟶ Tor₁(M, Hⁿ⁺¹(L))`:
the Künneth short complex of `M[0]` and `L` (`CochainComplex.homologyKunnethShortComplex`) with
its first and third terms identified by `CochainComplex.homologyKunnethSingleIso` and
`CochainComplex.homologyTorSingleIso`. Its first map is the Künneth map and its second map is
`CochainComplex.homologyToTor`. -/
abbrev homologyUniversalCoefficientShortComplex (n : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk
    ((homologyKunnethSingleIso M L n).inv ≫ homologyKunneth ((single _ (.up ℤ) 0).obj M) L n)
    (homologyToTor ((single _ (.up ℤ) 0).obj M) L n ≫ (homologyTorSingleIso M L (n + 1)).hom)
    (by simp)

/-- The Künneth short complex of `M[0]` and `L` is isomorphic to the universal coefficient short
complex, through `CochainComplex.homologyKunnethSingleIso` and
`CochainComplex.homologyTorSingleIso`. -/
def homologyKunnethShortComplexSingleIso (n : ℤ) :
    homologyKunnethShortComplex ((single _ (.up ℤ) 0).obj M) L n ≅
      homologyUniversalCoefficientShortComplex M L n :=
  ShortComplex.isoMk (homologyKunnethSingleIso M L n) (Iso.refl _)
    (homologyTorSingleIso M L (n + 1)) (by simp) (by simp)

/-- **The universal coefficient theorem for cochain complexes.** Let `L` be a cochain complex of
modules over a commutative ring whose cycles `Z^q(L)` and quotients `L^q / Z^q(L)` are projective,
for instance a complex of projective modules over a principal ideal domain. For every module `M`,

`0 ⟶ M ⊗ Hⁿ(L) ⟶ Hⁿ(M[0] ⊗ L) ⟶ Tor₁(M, Hⁿ⁺¹(L)) ⟶ 0`

is exact, the first map being the Künneth map and the second `CochainComplex.homologyToTor`. -/
theorem homologyUniversalCoefficientShortComplex_shortExact (n : ℤ) :
    (homologyUniversalCoefficientShortComplex M L n).ShortExact :=
  ShortComplex.shortExact_of_iso (homologyKunnethShortComplexSingleIso M L n)
    (homologyKunnethShortComplex_shortExact _ L n)

/-- **The universal coefficient short exact sequence splits.** The splitting is transported from
that of the Künneth sequence of `M[0]` and `L`
(`CochainComplex.homologyKunnethShortComplexSplitting`), whose hypothesis holds because the
differentials of `M[0]` vanish, so that its cycles are its terms. It is built from chosen
splittings of the cycles of `L` and need not be natural. -/
def homologyUniversalCoefficientShortComplexSplitting (n : ℤ) :
    (homologyUniversalCoefficientShortComplex M L n).Splitting :=
  haveI (p : ℤ) : IsSplitMono (((single _ (.up ℤ) 0).obj M).iCycles p) :=
    haveI := ((single _ (.up ℤ) 0).obj M).isIso_iCycles p (p + 1) (CochainComplex.next ℤ p)
      (single_obj_d _ _ _ _ _)
    IsSplitMono.of_iso _
  (homologyKunnethShortComplexSplitting _ L n).ofIso (homologyKunnethShortComplexSingleIso M L n)

end Projective

end CochainComplex
