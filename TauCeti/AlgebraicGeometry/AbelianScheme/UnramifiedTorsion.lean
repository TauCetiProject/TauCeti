/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.Reduction
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Equalizer
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.ValuativeCriterion

/-!
# Unramified torsion of an abelian scheme

Let `A` be an abelian scheme over `S` and `n` an integer invertible on `S`. Multiplication by `n`
on `A` is étale (`TauCeti.AlgebraicGeometry.AbelianScheme.etale_mulBy_left_of_isUnit`), so two
points of `A` killed by `n`, with values in a connected scheme, are equal as soon as they agree
somewhere. In particular a section of `A` over a ring with connected spectrum, for example a
local ring, that is killed by `n` and vanishes at one point of the base is zero: the torsion of
order invertible on the base is unramified.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.eq_of_zpow_eq_one_of_comp_eq`: two points killed by
  `n`, with values in a connected `Z`, that agree after composition with some `W ⟶ Z`, `W`
  nonempty, are equal.
* `TauCeti.AlgebraicGeometry.AbelianScheme.eq_of_specOverMap_comp_zpow_eq_one`: two points with
  values in a local ring `O` that agree over the residue field, and are killed by `n` over some ring
  that contains `O`, are equal.
* `TauCeti.AlgebraicGeometry.AbelianScheme.eq_one_of_zpow_eq_one_of_comp_zpow_eq_one`: a point
  killed by `n`, with values in a connected `Z`, whose composition with some `W ⟶ Z`, `W` nonempty,
  is killed by an integer prime to `n` is the unit point.
* `eq_one_of_zpow_eq_one_of_restrictIntegralPointsHom_eq_one`, in the namespace
  `TauCeti.AlgebraicGeometry.AbelianScheme`: over a ring `R` with connected spectrum, for example
  a local ring, in which `n` is a unit, a section killed by `n` whose restriction to some nonzero
  `R`-algebra `K` is the zero section is the zero section.

## References

* J. S. Milne, *Abelian Varieties*, I.7.2.
* The Stacks Project, Tag 024T.
* `TauCeti.AlgebraicGeometry.AbelianScheme.eq_one_of_zpow_eq_one_of_comp_zpow_eq_one` is adapted
  from a step of `New.ThetaObject.HasSpanningCoords.eq_zero_of_isTranslationLift` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S : Scheme.{u}} (A : AbelianScheme S) {n : ℤ}

/-- **Torsion points of invertible order that agree somewhere are equal.** Let `A` be an abelian
scheme over `S`, `n` an integer invertible on `S`, and `Z` a connected scheme over `S`. Two points
of `A` with values in `Z` that are killed by `n`, and that agree after composition with some
`q : W ⟶ Z` with `W` nonempty, are equal. -/
theorem eq_of_zpow_eq_one_of_comp_eq (hn : IsUnit (n : Γ(S, ⊤))) {Z : Over S}
    [PreconnectedSpace Z.left] {x y : Z ⟶ A.toOver} (hx : x ^ n = 1) (hy : y ^ n = 1)
    {W : Over S} [Nonempty W.left] (q : W ⟶ Z) (hq : q ≫ x = q ≫ y) : x = y := by
  have : Etale (𝟙 A.toOver ^ n).left := A.mulBy_eq_zpow n ▸ A.etale_mulBy_left_of_isUnit hn
  exact GroupScheme.eq_of_zpow_eq_one_of_comp_eq hx hy q hq

/-- **Torsion points of invertible order over a local ring are determined by their reduction.**
Let `A` be an abelian scheme over `R`, `n` an integer that is a unit in `R`, `O` a local ring over
`R`, and `M` a ring that contains `O`, for example its fraction field when `O` is a domain. Two
`O`-valued points of `A` that are killed by `n` over `M` and agree over the residue field of `O` are
equal. -/
theorem eq_of_specOverMap_comp_zpow_eq_one {R : Type u} [CommRing R]
    (A : AbelianScheme (Spec (.of R))) {n : ℤ} (hn : IsUnit (n : R)) {O : Type u} (M : Type u)
    [CommRing O] [IsLocalRing O] [CommRing M] [Algebra O M] [FaithfulSMul O M] [Algebra R O]
    [Algebra R M] [IsScalarTower R O M]
    {x y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R O))) ⟶ A.toOver}
    (hx : (specOverMap (IsScalarTower.toAlgHom R O M) ≫ x) ^ n = 1)
    (hy : (specOverMap (IsScalarTower.toAlgHom R O M) ≫ y) ^ n = 1)
    (h : specOverMap (IsScalarTower.toAlgHom R O (IsLocalRing.ResidueField O)) ≫ x =
      specOverMap (IsScalarTower.toAlgHom R O (IsLocalRing.ResidueField O)) ≫ y) : x = y := by
  -- a point over `O` that is killed by `n` over `M` is killed by `n`
  have hpow {z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R O))) ⟶ A.toOver}
      (hz : (specOverMap (IsScalarTower.toAlgHom R O M) ≫ z) ^ n = 1) : z ^ n = 1 :=
    A.toOver.specOverMap_comp_injective (FaithfulSMul.algebraMap_injective O M) <| by
      change _ ≫ z ^ n = _ ≫ 1 -- beta reduction
      rw [GrpObj.comp_zpow, hz, MonObj.comp_one]
  -- the spectrum of `O` is connected, since every nonempty closed set contains the closed point
  have : PreconnectedSpace (PrimeSpectrum O) := preconnectedSpace_iff_clopen.2 fun s hs ↦ by
    by_cases h : IsLocalRing.closedPoint O ∈ s
    · exact .inr (congrArg SetLike.coe
        ((IsLocalRing.closedPoint_mem_iff (U := ⟨s, hs.isOpen⟩)).1 h))
    · exact .inl (Set.compl_univ_iff.1 (congrArg SetLike.coe
        ((IsLocalRing.closedPoint_mem_iff (U := ⟨sᶜ, hs.compl.isOpen⟩)).1 h)))
  -- the underlying spaces are prime spectra, by definition
  have : PreconnectedSpace (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R O)))).left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum O))
  have : Nonempty (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap R (IsLocalRing.ResidueField O))))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (IsLocalRing.ResidueField O)))
  exact A.eq_of_zpow_eq_one_of_comp_eq ((CommRingCat.isUnit_intCast_ΓSpec_iff (.of R) n).2 hn)
    (hpow hx) (hpow hy) _ h

/-- **Torsion of coprime orders.** Let `A` be an abelian scheme over `S`, `n` an integer invertible
on `S`, and `Z` a connected scheme over `S`. A point `x` of `A` with values in `Z` that is killed by
`n`, and whose composition with some `q : W ⟶ Z`, `W` nonempty, is killed by an integer `m` prime to
`n`, is the unit point. -/
theorem eq_one_of_zpow_eq_one_of_comp_zpow_eq_one (hn : IsUnit (n : Γ(S, ⊤))) {Z : Over S}
    [PreconnectedSpace Z.left] {x : Z ⟶ A.toOver} (hx : x ^ n = 1) {m : ℤ} (hmn : IsCoprime m n)
    {W : Over S} [Nonempty W.left] (q : W ⟶ Z) (hq : (q ≫ x) ^ m = 1) : x = 1 := by
  have : Etale (𝟙 A.toOver ^ n).left := A.mulBy_eq_zpow n ▸ A.etale_mulBy_left_of_isUnit hn
  exact GroupScheme.eq_one_of_zpow_eq_one_of_comp_zpow_eq_one hx hmn q hq

/-- **Torsion of invertible order is unramified.** Let `A` be an abelian scheme over a ring `R`
with connected spectrum, for example a local ring, and `n` an integer that is a unit of `R`. A
section `x` of `A` with `x ^ n = 1` whose restriction to some nonzero `R`-algebra `K` is the unit
section is the unit section. -/
theorem eq_one_of_zpow_eq_one_of_restrictIntegralPointsHom_eq_one {R : Type u} [CommRing R]
    [PreconnectedSpace (PrimeSpectrum R)] (A : AbelianScheme (Spec (.of R))) {n : ℤ}
    (hn : IsUnit (n : R)) {x : 𝟙_ (Over (Spec (.of R))) ⟶ A.toOver} (hx : x ^ n = 1)
    (K : Type u) [CommRing K] [Nontrivial K] [Algebra R K]
    (hK : GroupScheme.restrictIntegralPointsHom A.toOver K x = 1) : x = 1 := by
  have hn' : IsUnit (n : Γ(Spec (.of R), ⊤)) :=
    (CommRingCat.isUnit_intCast_ΓSpec_iff (.of R) n).2 hn
  -- the underlying spaces of the unit object and of `Spec K` are prime spectra, by definition
  have : PreconnectedSpace (𝟙_ (Over (Spec (.of R)))).left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  have : Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum K))
  refine A.eq_of_zpow_eq_one_of_comp_eq hn' hx (one_zpow n)
    (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))))) ?_
  rw [MonObj.comp_one, ← hK]
  apply Over.OverMorphism.ext
  simp

end TauCeti.AlgebraicGeometry.AbelianScheme
