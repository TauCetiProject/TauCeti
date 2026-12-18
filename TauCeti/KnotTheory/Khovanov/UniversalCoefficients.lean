/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Homology.Cube.Functor
public import TauCeti.Algebra.Homology.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.UniversalCoefficient.Tensor
public import TauCeti.KnotTheory.Khovanov.Homology
public import TauCeti.KnotTheory.Khovanov.Resolution.BaseChange

/-!
# Change of coefficients in Khovanov homology

Let `f : R →+* S` be a map of commutative rings and `D` a planar oriented PD-code. Extending
scalars along `f` in each degree of the normalized Khovanov complex of `D` over `R` gives the
normalized Khovanov complex of `D` over `S` (`TauCeti.OrientedPDCode.khovanovComplexBaseChangeIso`):
the complex is the signed totalization of the cube of resolutions, extension of scalars commutes
with that totalization (`CategoryTheory.Functor.mapCubeComplexIso`), and on the cube it is the
comparison `TauCeti.PDCode.resolutionCubeBaseChangeIso` of the circle tensors, which preserves the
enhanced-state bases. No sign and no choice enter.

Over a hereditary ring `R`, one over which every module has projective dimension at most one, for
instance `ℤ` or any principal ideal domain
(`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`), the Khovanov complex is a
complex of free modules, so its cycles and the quotients by them are projective, and the universal
coefficient theorem for cochain complexes
(`CochainComplex.homologyUniversalCoefficientShortComplex_shortExact`) computes Khovanov homology
with coefficients in any `R`-algebra `S` from Khovanov homology over `R`: the sequence of
`R`-modules

`0 ⟶ S ⊗[R] Khⁱʲ(D; R) ⟶ Khⁱʲ(D; S) ⟶ Tor₁^R(S, Khⁱ⁺¹ʲ(D; R)) ⟶ 0`

is exact (`TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplex_shortExact`)
and splits (`TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplexSplitting`).
The `Tor` term comes from cochain degree `i + 1`, since the differential raises the cochain degree.
For `R = ℤ` and `S = 𝔽₂`, a summand `ℤ/2` of integral Khovanov homology in bidegree `(i + 1, j)`
contributes a class to `Khⁱʲ(D; 𝔽₂)` through the `Tor` term, besides the class it contributes to
`Khⁱ⁺¹ʲ(D; 𝔽₂)` through the tensor term; over `S = ℚ`, which is flat over `ℤ`, the `Tor` term
vanishes and rational Khovanov homology is the rationalization of integral Khovanov homology.

## Main definitions and results

* `TauCeti.OrientedPDCode.khovanovComplexBaseChangeIso`: the Khovanov complex over `S` is the
  scalar extension of the Khovanov complex over `R`, characterized on each state by
  `TauCeti.OrientedPDCode.map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f` and
  `TauCeti.OrientedPDCode.khovanovComplexι_comp_khovanovComplexBaseChangeIso_inv_f`.
* `TauCeti.OrientedPDCode.khovanovHomologyRestrictScalarsIso`: Khovanov homology over `S`, viewed
  as an `R`-module, is the homology of the tensor product of `S[0]` with the Khovanov complex
  over `R`.
* `TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplex` and
  `TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplex_shortExact`: the
  universal coefficient sequence of Khovanov homology over a hereditary ring.
* `TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplexSplitting`: it splits.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), §7.
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.
* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Finset

namespace TauCeti.OrientedPDCode

universe u

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) {R S : Type u} [CommRing R]
  [CommRing S] (f : R →+* S)

/-! ### Change of coefficients for the Khovanov complex -/

/-- **Change of coefficients for the Khovanov complex.** Extending scalars along `f : R →+* S` in
each degree of the normalized Khovanov complex of a planar oriented code over `R`, in quantum
degree `j`, gives its normalized Khovanov complex over `S`. On each state it is the scalar
extension of the quantum piece of the circle tensor, which preserves the enhanced-state basis
(`TauCeti.OrientedPDCode.map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f`). -/
def khovanovComplexBaseChangeIso (j : ℤ) :
    (complexBaseChange f).obj (D.khovanovComplex hD R j) ≅ D.khovanovComplex hD S j :=
  (complexBaseChange f).mapIso (eqToIso (D.khovanovComplex_apply hD R j)) ≪≫
    (ComplexShape.embeddingUpAdd (D.negativeCrossingCount : ℤ)).mapRestrictionIso
      (ModuleCat.extendScalars f) _ ≪≫
    ((ComplexShape.embeddingUpAdd (D.negativeCrossingCount : ℤ)).restrictionFunctor
      (ModuleCat.{u} S)).mapIso
        ((ModuleCat.extendScalars f).mapCubeComplexIso
          (D.toPDCode.resolutionCubeBaseChangeIso hD f _)) ≪≫
    eqToIso (D.khovanovComplex_apply hD S j).symm

/-- On the state `T`, the change of coefficients for the Khovanov complex is the comparison
`TauCeti.PDCode.resolutionCubeBaseChangeIso` of the scalar extension of the quantum piece of its
circle tensor with the quantum piece over `S`. -/
@[reassoc (attr := simp)]
theorem map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f (j : ℤ) {i : ℤ}
    (T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount}) :
    (ModuleCat.extendScalars f).map (D.khovanovComplexι hD R j T) ≫
        (D.khovanovComplexBaseChangeIso hD f j).hom.f i =
      (D.toPDCode.resolutionCubeBaseChangeIso hD f _).hom.app T.val ≫
        D.khovanovComplexι hD S j T := by
  simp only [khovanovComplexBaseChangeIso, Iso.trans_hom, comp_f, Functor.mapIso_hom,
    eqToIso.hom, ComplexShape.Embedding.mapRestrictionIso_hom_f,
    ComplexShape.Embedding.restrictionFunctor_map,
    restrictionMap_f' _ (ComplexShape.embeddingUpAdd _) (ComplexShape.embeddingUpAdd_f _ i),
    restrictionXIso, eqToIso.inv, eqToHom_f, eqToHom_map, khovanovComplexι_def, Functor.map_comp,
    Category.assoc, eqToHom_trans_assoc]
  -- The remaining `eqToHom`s and the identity component of `mapRestrictionIso` compare the term
  -- in degree `i` of the restricted complex with the cube term of height `i + n₋`. These agree
  -- once the terms of the mapped and restricted complexes are unfolded, so they become identities.
  dsimp only [Functor.mapHomologicalComplex_obj_X, ComplexShape.Embedding.restrictionFunctor_obj,
    HomologicalComplex.restriction_X]
  simp only [eqToHom_refl, Category.id_comp, eqToHom_trans, eqToHom_trans_assoc,
    Functor.map_cubeComplexι_comp_mapCubeComplexIso_hom_f_assoc]

/-- On the state `T`, the inverse change of coefficients for the Khovanov complex is the inverse
of the comparison `TauCeti.PDCode.resolutionCubeBaseChangeIso`, followed by the scalar extension
of the inclusion of the state over `R`. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_comp_khovanovComplexBaseChangeIso_inv_f (j : ℤ) {i : ℤ}
    (T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD S j T ≫ (D.khovanovComplexBaseChangeIso hD f j).inv.f i =
      (D.toPDCode.resolutionCubeBaseChangeIso hD f _).inv.app T.val ≫
        (ModuleCat.extendScalars f).map (D.khovanovComplexι hD R j T) := by
  rw [← cancel_mono ((D.khovanovComplexBaseChangeIso hD f j).hom.f i), Category.assoc,
    ← HomologicalComplex.comp_f]
  simp

/-! ### The universal coefficient sequence -/

/-- **Khovanov homology over `S` as an `R`-module.** Restricting scalars along `f : R →+* S`,
Khovanov homology over `S` in bidegree `(i, j)` is the cohomology in degree `i` of the tensor
product `S[0] ⊗ C(D; R)_j` of the Khovanov complex over `R` with `S`, viewed as an `R`-module and
concentrated in degree `0`. -/
def khovanovHomologyRestrictScalarsIso (i j : ℤ) :
    (ModuleCat.restrictScalars f).obj (D.khovanovHomology hD S i j) ≅
      (HomologicalComplex.tensorObj ((single _ (ComplexShape.up ℤ) 0).obj
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))))
          (D.khovanovComplex hD R j)).homology i :=
  (((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ i).app
      (D.khovanovComplex hD S j)).symm ≪≫
    (homologyFunctor _ _ i).mapIso
      (((ModuleCat.restrictScalars f).mapHomologicalComplex _).mapIso
          (D.khovanovComplexBaseChangeIso hD f j).symm ≪≫
        (complexBaseChangeCompRestrictScalarsIso f).app (D.khovanovComplex hD R j))

section Hereditary

variable [∀ V : ModuleCat.{u} R, HasProjectiveDimensionLE V 1]

/-- **The universal coefficient short complex of Khovanov homology**
`S ⊗[R] Khⁱʲ(D; R) ⟶ Khⁱʲ(D; S) ⟶ Tor₁^R(S, Khⁱ⁺¹ʲ(D; R))` of `R`-modules, for a ring map
`f : R →+* S` from a hereditary ring, for instance `ℤ` or any principal ideal domain. It is the
universal coefficient short complex `CochainComplex.homologyUniversalCoefficientShortComplex` of the
Khovanov complex over `R` with the module `S`, with its middle term identified with Khovanov
homology over `S` by `TauCeti.OrientedPDCode.khovanovHomologyRestrictScalarsIso`. -/
abbrev khovanovHomologyUniversalCoefficientShortComplex (i j : ℤ) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk
    ((CochainComplex.homologyUniversalCoefficientShortComplex
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))) (D.khovanovComplex hD R j) i).f ≫
      (D.khovanovHomologyRestrictScalarsIso hD f i j).inv)
    ((D.khovanovHomologyRestrictScalarsIso hD f i j).hom ≫
      (CochainComplex.homologyUniversalCoefficientShortComplex
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))) (D.khovanovComplex hD R j) i).g)
    (by simp)

/-- The universal coefficient short complex of the Khovanov complex over `R` with the module `S`
is isomorphic to the universal coefficient short complex of Khovanov homology: the identity on the
outer terms, and `TauCeti.OrientedPDCode.khovanovHomologyRestrictScalarsIso` in the middle. -/
def khovanovHomologyUniversalCoefficientShortComplexIso (i j : ℤ) :
    CochainComplex.homologyUniversalCoefficientShortComplex
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))) (D.khovanovComplex hD R j) i ≅
      D.khovanovHomologyUniversalCoefficientShortComplex hD f i j :=
  ShortComplex.isoMk (Iso.refl _) (D.khovanovHomologyRestrictScalarsIso hD f i j).symm
    (Iso.refl _) (by simp) (by simp)

/-- **The universal coefficient theorem for Khovanov homology.** For a planar oriented code `D`
and a ring map `f : R →+* S` from a hereditary ring `R`, for instance `ℤ` or any principal ideal
domain, the sequence of `R`-modules

`0 ⟶ S ⊗[R] Khⁱʲ(D; R) ⟶ Khⁱʲ(D; S) ⟶ Tor₁^R(S, Khⁱ⁺¹ʲ(D; R)) ⟶ 0`

is exact. -/
theorem khovanovHomologyUniversalCoefficientShortComplex_shortExact (i j : ℤ) :
    (D.khovanovHomologyUniversalCoefficientShortComplex hD f i j).ShortExact :=
  ShortComplex.shortExact_of_iso (D.khovanovHomologyUniversalCoefficientShortComplexIso hD f i j)
    (CochainComplex.homologyUniversalCoefficientShortComplex_shortExact _ _ i)

/-- **The universal coefficient sequence of Khovanov homology splits**, as a sequence of
`R`-modules: `Khⁱʲ(D; S) ≅ (S ⊗[R] Khⁱʲ(D; R)) ⊕ Tor₁^R(S, Khⁱ⁺¹ʲ(D; R))`. The splitting is that
of `CochainComplex.homologyUniversalCoefficientShortComplexSplitting`; it is built from chosen
splittings of the cycles of the Khovanov complex over `R` and need not be natural. -/
def khovanovHomologyUniversalCoefficientShortComplexSplitting (i j : ℤ) :
    (D.khovanovHomologyUniversalCoefficientShortComplex hD f i j).Splitting :=
  (CochainComplex.homologyUniversalCoefficientShortComplexSplitting _ _ i).ofIso
    (D.khovanovHomologyUniversalCoefficientShortComplexIso hD f i j)

end Hereditary

end TauCeti.OrientedPDCode
