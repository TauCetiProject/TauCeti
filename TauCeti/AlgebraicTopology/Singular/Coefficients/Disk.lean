/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.Sphere
public import TauCeti.AlgebraicTopology.Singular.Twisted.ConstantNaturality
public import TauCeti.AlgebraicTopology.Singular.Twisted.Contractible

/-!
# The homology of disk and cube pairs is natural in the coefficients

The relative homology of the disk pair `(Dⁿ, Sⁿ⁻¹)` in its dimension is identified with the
coefficient object `R` (`TauCeti.singularHomologyDiskBoundaryPairIso`): for `n = 0` by the
augmentation of the point `D⁰`, and in positive dimension by the reduced connecting morphism onto
the boundary sphere followed by the standard generator of the sphere. This file shows that this
identification is natural in the coefficients: for a morphism `φ : R ⟶ R'`, the map
`Hₙ(Dⁿ, Sⁿ⁻¹; R) ⟶ Hₙ(Dⁿ, Sⁿ⁻¹; R')` it induces corresponds to `φ` itself
(`TauCeti.singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality`). The same holds for the
cube pair `(Iⁿ, ∂Iⁿ)`, whose identification is transported from the disk
(`TauCeti.singularHomologyCubeBoundaryPairIso_hom_coefficient_naturality`). So for module
coefficients the class corresponding to `r : R` goes to the class corresponding to `φ r`.

Each step of the identification is natural in the coefficients: the quotient map from absolute to
relative homology, the augmentation, the reduced connecting morphism
(`TopPair.reducedSingularHomologyδ_coefficient_naturality`) and the generator of the homology of a
sphere selected by an orthonormal basis
(`TauCeti.reducedSingularHomologySphereIso_hom_coefficient_naturality`).

With local coefficients, the relative homology of the disk is identified with the fibre over its
centre, `Hₙ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)` (`TauCeti.twistedHomologyDiskBoundaryPairIso`), by identifying the
local system on the contractible disk with the constant system at that fibre and then applying the
identification with constant coefficients. Both steps are natural in the local system, so for a
morphism `η : L ⟶ L'` of local coefficient systems the map it induces on relative homology
corresponds to the component of `η` at the centre
(`TauCeti.twistedHomologyDiskBoundaryPairIso_hom_naturality`). This is the identification on the
summand of each cell of the decomposition of the cellular chain group with local coefficients into
fibres over the centres of the cells.

## Main results

* `TauCeti.reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality`: the standard
  generator of the homology of the sphere `TopCat.sphere n` is natural in the coefficients.
* `TauCeti.singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality`: the identification
  `Hₙ(Dⁿ, Sⁿ⁻¹; R) ≅ R` is natural in the coefficients.
* `TauCeti.singularHomologyCubeBoundaryPairIso_hom_coefficient_naturality`: the identification
  `Hₙ(Iⁿ, ∂Iⁿ; R) ≅ R` is natural in the coefficients.
* `TauCeti.LocalCoefficientSystem.isoConstantOfHomotopy_hom_naturality`: the identification of a
  local system on a contractible space with a constant system is natural in the system.
* `TopPair.twistedHomologyIsoOfHomotopy_hom_naturality`: so is the identification of relative
  homology with local coefficients of a pair with contractible ambient space with ordinary
  relative homology.
* `TauCeti.twistedHomologyDiskBoundaryPairIso_hom_naturality`,
  `TauCeti.twistedHomologyDiskBoundaryPairIso_inv_naturality`: the identification
  `Hₙ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)` is natural in the local system.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1 (Example 2.23 and Corollary 2.24), Section 2.2
  (homology with coefficients) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (φ : R ⟶ R')

/-- **The standard generator of the homology of `TopCat.sphere n` is natural in the
coefficients.** The identification `H~ₙ(Sⁿ; R) ≅ R` of
`TauCeti.reducedSingularHomologyTopCatSphereIso` carries the coefficient map of `φ : R ⟶ R'` to
`φ`. -/
@[reassoc]
theorem reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality (n : ℕ) :
    (reducedSingularHomologyCoefficientMap φ n).app (TopCat.sphere.{w} n) ≫
        (reducedSingularHomologyTopCatSphereIso R' n).hom =
      (reducedSingularHomologyTopCatSphereIso R n).hom ≫ φ := by
  have h := (reducedSingularHomologyCoefficientMap φ n).naturality
    (TopCat.ofHom (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv.toFun)
  rw [reducedSingularHomologyTopCatSphereIso_hom, reducedSingularHomologyTopCatSphereIso_hom]
  -- The boundary of the disk is `TopCat.sphere n` only up to unfolding, so the naturality square
  -- of the homeomorphism and that of the generator are composed as terms.
  exact ((reassoc_of% h) _).symm.trans ((congrArg (_ ≫ ·)
    (reducedSingularHomologySphereIso_hom_coefficient_naturality φ _)).trans
      (Category.assoc _ _ _).symm)

/-- **The identification of the relative homology of a disk is natural in the coefficients.** The
identification `Hₙ(Dⁿ, Sⁿ⁻¹; R) ≅ R` of `TauCeti.singularHomologyDiskBoundaryPairIso` carries the
coefficient map of `φ : R ⟶ R'` to `φ`. -/
@[reassoc]
theorem singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality (n : ℕ) :
    (diskBoundaryPair.{w} n).singularHomologyCoefficientMap φ n ≫
        (singularHomologyDiskBoundaryPairIso R' n).hom =
      (singularHomologyDiskBoundaryPairIso R n).hom ≫ φ := by
  cases n with
  | zero =>
    -- The quotient map from the homology of the point `D⁰` is an isomorphism, natural in the
    -- coefficients, and so is the augmentation.
    have hπ : (diskBoundaryPair.{w} 0).singularHomologyπ R 0 ≫
          (diskBoundaryPair.{w} 0).singularHomologyCoefficientMap φ 0 =
        ((singularHomologyFunctor C 0).map φ).app (TopCat.disk.{w} 0) ≫
          (diskBoundaryPair.{w} 0).singularHomologyπ R' 0 :=
      (SSetPair.homologyπ_coefficient_naturality
        (TopPair.toSSetPair.obj (diskBoundaryPair.{w} 0)) φ 0).symm
    -- In the inverse direction both sides send `r` to the class of the point with coefficient
    -- `φ r`. The absolute homology of `D⁰` is written both through the singular homology functor
    -- and through the simplicial set of the pair, which agree only up to unfolding, so the steps
    -- are composed as terms.
    have key : φ ≫ (singularHomologyDiskBoundaryPairIso R' 0).inv =
        (singularHomologyDiskBoundaryPairIso R 0).inv ≫
          (diskBoundaryPair.{w} 0).singularHomologyCoefficientMap φ 0 := by
      rw [singularHomologyDiskBoundaryPairIso_zero_inv,
        singularHomologyDiskBoundaryPairIso_zero_inv]
      exact (singularHomology₀Section_coefficient_naturality_assoc φ _ _).symm.trans
        ((congrArg (_ ≫ ·) hπ.symm).trans (Category.assoc _ _ _).symm)
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← key, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  | succ m =>
    rw [singularHomologyDiskBoundaryPairIso_succ_hom, singularHomologyDiskBoundaryPairIso_succ_hom]
    -- The boundary of the disk is `TopCat.sphere m` only up to unfolding.
    erw [← TopPair.reducedSingularHomologyδ_coefficient_naturality_assoc,
      reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality]
    exact (Category.assoc _ _ _).symm

/-- **The identification of the relative homology of a cube is natural in the coefficients.** The
identification `Hₙ(Iⁿ, ∂Iⁿ; R) ≅ R` of `TauCeti.singularHomologyCubeBoundaryPairIso` carries the
coefficient map of `φ : R ⟶ R'` to `φ`. -/
@[reassoc]
theorem singularHomologyCubeBoundaryPairIso_hom_coefficient_naturality (n : ℕ) :
    (cubeBoundaryPair.{w} n).singularHomologyCoefficientMap φ n ≫
        (singularHomologyCubeBoundaryPairIso R' n).hom =
      (singularHomologyCubeBoundaryPairIso R n).hom ≫ φ := by
  rw [singularHomologyCubeBoundaryPairIso_hom, singularHomologyCubeBoundaryPairIso_hom,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc, Category.assoc,
    singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality]

end TauCeti

/-! ### Local coefficients -/

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} {x : X}

/-- **The identification of a local system on a contractible space with a constant system is
natural in the system.** For a null-homotopy `H` of the identity of `X` onto `x` and a morphism of
local coefficient systems `η : L ⟶ L'`, the identifications of `L` and `L'` with the constant
systems at their fibres over `x` carry `η` to the constant morphism with value `η` at `x`. -/
@[reassoc]
theorem isoConstantOfHomotopy_hom_naturality
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x))
    {L L' : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ L') :
    η ≫ (isoConstantOfHomotopy H L').hom =
      (isoConstantOfHomotopy H L).hom ≫
        (constantFunctor X).map (η.app (FundamentalGroupoid.mk x)) := by
  refine NatTrans.ext (funext fun x' ↦ ?_)
  simp only [NatTrans.comp_app, isoConstantOfHomotopy_hom_app, constantFunctor_map_app]
  exact (η.naturality _).symm

end TauCeti.LocalCoefficientSystem

namespace TopPair

variable {R : Type u} [Ring R]

open TauCeti TauCeti.LocalCoefficientSystem

/-- **The identification of the relative homology of a pair with contractible ambient space is
natural in the local system.** For a null-homotopy `H` of the identity of the ambient space onto
`x`, the identifications `Hₖ(X, A; L) ≅ Hₖ(X, A; L x)` of `TopPair.twistedHomologyIsoOfHomotopy`
carry the map induced by a morphism `η : L ⟶ L'` of local coefficient systems to the change of
coefficients along its component `η x`. -/
@[reassoc]
theorem twistedHomologyIsoOfHomotopy_hom_naturality (P : TopPair.{v}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    {L L' : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ L') (k : ℕ) :
    P.twistedHomologyCoefficientMap η k ≫ (P.twistedHomologyIsoOfHomotopy H L' k).hom =
      (P.twistedHomologyIsoOfHomotopy H L k).hom ≫
        P.singularHomologyCoefficientMap (η.app (FundamentalGroupoid.mk x)) k := by
  rw [twistedHomologyIsoOfHomotopy_hom, twistedHomologyIsoOfHomotopy_hom,
    ← twistedHomologyCoefficientMap_comp_assoc, isoConstantOfHomotopy_hom_naturality,
    twistedHomologyCoefficientMap_comp_assoc, twistedHomologyConstantIso_hom_naturality,
    singularHomologyCoefficientMap_def, Category.assoc]

end TopPair

namespace TauCeti

variable {R : Type u} [Ring R]

/-- **The identification of the relative homology of a disk with local coefficients is natural in
the local system.** The identifications `Hₙ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)` of
`TauCeti.twistedHomologyDiskBoundaryPairIso` carry the map induced by a morphism `η : L ⟶ L'` of
local coefficient systems on the disk to the component of `η` at the centre. -/
@[reassoc]
theorem twistedHomologyDiskBoundaryPairIso_hom_naturality (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst} (η : L ⟶ L') :
    (diskBoundaryPair.{v} n).twistedHomologyCoefficientMap η n ≫
        (twistedHomologyDiskBoundaryPairIso n L').hom =
      (twistedHomologyDiskBoundaryPairIso n L).hom ≫
        η.app (FundamentalGroupoid.mk (diskCenter n)) := by
  rw [twistedHomologyDiskBoundaryPairIso_hom, twistedHomologyDiskBoundaryPairIso_hom]
  refine (TopPair.twistedHomologyIsoOfHomotopy_hom_naturality_assoc (diskBoundaryPair.{v} n)
    (diskContraction n) η n _).trans ?_
  rw [singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality, Category.assoc]

/-- The inverse form of `TauCeti.twistedHomologyDiskBoundaryPairIso_hom_naturality`: a coefficient
over the centre is carried by the component of `η` at the centre to the coefficient whose class is
the image under `η` of its class. -/
@[reassoc]
theorem twistedHomologyDiskBoundaryPairIso_inv_naturality (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst} (η : L ⟶ L') :
    η.app (FundamentalGroupoid.mk (diskCenter n)) ≫ (twistedHomologyDiskBoundaryPairIso n L').inv =
      (twistedHomologyDiskBoundaryPairIso n L).inv ≫
        (diskBoundaryPair.{v} n).twistedHomologyCoefficientMap η n := by
  rw [Iso.comp_inv_eq, Category.assoc, twistedHomologyDiskBoundaryPairIso_hom_naturality,
    Iso.inv_hom_id_assoc]

end TauCeti
