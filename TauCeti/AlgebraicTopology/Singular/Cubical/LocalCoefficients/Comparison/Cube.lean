/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Generator
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Comparison.Constant
public import TauCeti.AlgebraicTopology.Singular.Twisted.Contractible

/-!
# The identity cube with a coefficient, read in relative homology with local coefficients

Let `L` be a local coefficient system on the cube `Iᵐ⁺¹` and `a` a coefficient in the fibre of `L`
at the origin of the cube. The identity cube with coefficient `a` is a relative cycle of the
cubical chains of the cube pair `(Iᵐ⁺¹, ∂Iᵐ⁺¹)` with coefficients in `L`
(`TopPair.twistedCubicalCycleOfCube`). Read in relative singular homology with local coefficients,
its class is `(-1) ^ ((m + 1) choose 2)` times the image, under the identification
`TauCeti.diskBoundaryPairToCube` of the Euclidean disk pair with the cube pair, of the generator of
`Hₘ₊₁(Dᵐ⁺¹, Sᵐ; L) ≅ L(0)` (`TauCeti.twistedHomologyDiskBoundaryPairIso`) at the coefficient
obtained by transporting `a` from the origin of the cube to the point over the centre of the disk
(`TauCeti.twistedCubicalSingularHomologyIso_hom_homologyπ_upCube`).

This is the form with local coefficients of the calibration of the identity cube against the
generator of the cube pair
(`TauCeti.singularCubicalHomologyIso_inv_eq_neg_one_pow_smul_of_isCubicalRepresentative_upCube`),
and the sign is the same. The proof reduces to that statement. The cube is contractible, so `a`
is the value at `1` of a morphism `η` from the constant system with fibre `R` to `L`
(`TauCeti.LocalCoefficientSystem.exists_constantFunctor_hom_app_eq`). Every identification in the
statement is natural in the local system, so it is enough to treat the constant system and the
coefficient `1`. There the comparison of relative cubical and singular homology with local
coefficients is the comparison without coefficients
(`TopPair.twistedCubicalSingularHomologyIso_constant`), and the disk identification is the one
without coefficients (`TauCeti.twistedHomologyDiskBoundaryPairIso_constantFunctor_inv`).

Pushed forward along the characteristic cube of a cell, this computes the class of the
characteristic cube with a coefficient in the cellular chains with local coefficients.

## Main results

* `TauCeti.twistedCubicalSingularHomologyIso_hom_homologyπ_upCube`: the
  identity cube with a coefficient is a signed generator of the relative homology with local
  coefficients of the cube pair.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII (the comparison of
  cubical and simplicial chains).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI (homology
  with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits TopPair TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti

variable {R : Type u} [Ring R] {m : ℕ}

/-- The class of the identity cube with coefficient `a` is the image, under the change of
coefficients along a morphism `η` from the constant system with `η (1) = a`, of the class of the
identity cube without coefficients. -/
private lemma homologyπ_twistedCubicalCycleOfCube_upCube_eq
    {L : LocalCoefficientSystem.{u, u, u} R (cubeBoundaryPair.{u} (m + 1)).fst}
    {a : L.obj (FundamentalGroupoid.mk (upCube.{u} (m + 1) 0))}
    {η : (constantFunctor (cubeBoundaryPair.{u} (m + 1)).fst).obj (ModuleCat.of R R) ⟶ L}
    (hη : η.app (FundamentalGroupoid.mk (upCube.{u} (m + 1) 0))
      ((eqToIso (constantFunctor_obj_obj _ (ModuleCat.of R R) _)).inv (1 : R)) = a) :
    ((cubeBoundaryPair.{u} (m + 1)).twistedCubicalChainComplex L).homologyπ (m + 1)
        (twistedCubicalCycleOfCube (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1)) a) =
      HomologicalComplex.homologyMap
        ((cubeBoundaryPair.{u} (m + 1)).twistedCubicalChainComplexCoefficientMap η) (m + 1)
        (HomologicalComplex.homologyMap
          ((cubeBoundaryPair.{u} (m + 1)).twistedCubicalChainComplexConstantIso R).inv (m + 1)
          (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex R).homologyπ (m + 1)
            (cubicalCycleOfCube R (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1))))) := by
  -- The identity cube of the cube pair is a cube of the model `Iᵐ⁺¹` only up to unfolding the
  -- pair, so the cycle identities are chained as terms rather than rewritten.
  have hcyc := (cyclesMap_twistedCubicalChainComplexCoefficientMap_twistedCubicalCycleOfCube η
    (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1)) _).trans
      (congrArg (twistedCubicalCycleOfCube _ _) hη)
  have hconst := cyclesMap_twistedCubicalChainComplexConstantIso_hom_twistedCubicalCycleOfCube R
    (cubeBoundaryPair.{u} (m + 1)) (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1))
  have hnat {A B : ChainComplex (ModuleCat.{u} R) ℕ} (φ : A ⟶ B) (x : A.cycles (m + 1)) :
      HomologicalComplex.homologyMap φ (m + 1) (A.homologyπ (m + 1) x) =
        B.homologyπ (m + 1) (HomologicalComplex.cyclesMap φ (m + 1) x) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ (m + 1)) x
  have hinv {A B : ChainComplex (ModuleCat.{u} R) ℕ} (e : A ≅ B) (x : A.cycles (m + 1)) :
      HomologicalComplex.cyclesMap e.inv (m + 1) (HomologicalComplex.cyclesMap e.hom (m + 1) x) =
        x := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.cyclesMap_comp, Iso.hom_inv_id,
      HomologicalComplex.cyclesMap_id, ConcreteCategory.id_apply]
  rw [hnat, hnat, ← hconst, hinv, hcyc]

/-- On the disk, the class of `1` with constant coefficients, carried to the pullback of `L` by
the change of coefficients along `η`, is the class of `η (1)`, which is `a` transported along `q`
when `η (1) = a` at the origin of the cube. -/
private lemma twistedHomologyCoefficientMap_singularHomologyDiskBoundaryPairIso_inv_one
    {L : LocalCoefficientSystem.{u, u, u} R (cubeBoundaryPair.{u} (m + 1)).fst}
    {a : L.obj (FundamentalGroupoid.mk (upCube.{u} (m + 1) 0))}
    {η : (constantFunctor (cubeBoundaryPair.{u} (m + 1)).fst).obj (ModuleCat.of R R) ⟶ L}
    (hη : η.app (FundamentalGroupoid.mk (upCube.{u} (m + 1) 0))
      ((eqToIso (constantFunctor_obj_obj _ (ModuleCat.of R R) _)).inv (1 : R)) = a)
    (q : FundamentalGroupoid.mk (upCube.{u} (m + 1) 0) ⟶ FundamentalGroupoid.mk
      ((TopPair.Hom.fst (diskBoundaryPairToCube.{u} (m + 1))) (diskCenter (m + 1)))) :
    (diskBoundaryPair.{u} (m + 1)).twistedHomologyCoefficientMap
        ((LocalCoefficientSystem.pullback (Hom.fst (diskBoundaryPairToCube.{u} (m + 1))).hom).map η)
        (m + 1)
      ((diskBoundaryPair.{u} (m + 1)).twistedHomologyCoefficientMap
        (pullbackConstantIso (Hom.fst (diskBoundaryPairToCube.{u} (m + 1))).hom
          (ModuleCat.of R R)).inv (m + 1)
        (((diskBoundaryPair.{u} (m + 1)).twistedHomologyConstantIso (ModuleCat.of R R) (m + 1)).inv
          ((singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) (m + 1)).inv 1))) =
      (twistedHomologyDiskBoundaryPairIso (m + 1) _).inv (L.map q a) := by
  have h₃ : ((diskBoundaryPair.{u} (m + 1)).twistedHomologyConstantIso (ModuleCat.of R R)
      (m + 1)).inv ((singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) (m + 1)).inv 1) =
      (twistedHomologyDiskBoundaryPairIso (m + 1) ((constantFunctor
        (diskBoundaryPair.{u} (m + 1)).fst).obj (ModuleCat.of R R))).inv (1 : R) := by
    rw [twistedHomologyDiskBoundaryPairIso_constantFunctor_inv]
    rfl
  rw [h₃, ← ConcreteCategory.comp_apply
      ((diskBoundaryPair.{u} (m + 1)).twistedHomologyCoefficientMap
        (pullbackConstantIso (Hom.fst (diskBoundaryPairToCube.{u} (m + 1))).hom _).inv (m + 1)),
    ← TopPair.twistedHomologyCoefficientMap_comp]
  -- Move the change of coefficients past the disk identification.
  have hnat := twistedHomologyDiskBoundaryPairIso_inv_naturality.{u, u, u} (m + 1)
    ((pullbackConstantIso (Hom.fst (diskBoundaryPairToCube.{u} (m + 1))).hom
      (ModuleCat.of R R)).inv ≫ (LocalCoefficientSystem.pullback
        (Hom.fst (diskBoundaryPairToCube.{u} (m + 1))).hom).map η)
  refine ((ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom hnat.symm (1 : R)).trans
      (ConcreteCategory.comp_apply _ _ _))).trans (congrArg _ ?_)
  -- The constant system has identity transports, so naturality of `η` along `q` reads
  -- `η (1) = L.map q (η 1)` at the centre of the disk.
  rw [NatTrans.comp_app, pullbackConstantIso_inv_app]
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (congrArg (fun x ↦ (((LocalCoefficientSystem.pullback
    (Hom.fst (diskBoundaryPairToCube.{u} (m + 1))).hom).map η).app
      (FundamentalGroupoid.mk (diskCenter (m + 1)))) x) (ConcreteCategory.id_apply _)).trans ?_
  refine (ConcreteCategory.congr_hom (pullback_map_app _ η _) _).trans ?_
  have hnatη := ConcreteCategory.congr_hom (η.naturality q)
    ((eqToIso (constantFunctor_obj_obj _ (ModuleCat.of R R) _)).inv (1 : R))
  -- The disk centre is a point of the cube only up to unfolding the disk pair, so the identity
  -- `η (1) = L.map q a` is assembled as a term.
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans (hnatη.trans
    ((ConcreteCategory.comp_apply _ _ _).trans (congrArg (L.map q) hη)))

/-- **The identity cube with a coefficient is a signed generator.** Let `L` be a local coefficient
system on the cube `Iᵐ⁺¹` and `a` a coefficient at the origin of the cube. Read in relative
singular homology with local coefficients, the class of the identity cube with coefficient `a` is
`(-1) ^ ((m + 1) choose 2)` times the image along `TauCeti.diskBoundaryPairToCube` of the class
that `TauCeti.twistedHomologyDiskBoundaryPairIso` attaches to `a` transported along any path class
`q` of the cube to the point over the centre of the disk. -/
theorem twistedCubicalSingularHomologyIso_hom_homologyπ_upCube
    (L : LocalCoefficientSystem.{u, u, u} R (cubeBoundaryPair.{u} (m + 1)).fst)
    (a : L.obj (FundamentalGroupoid.mk (upCube.{u} (m + 1) 0)))
    (q : FundamentalGroupoid.mk (upCube.{u} (m + 1) 0) ⟶ FundamentalGroupoid.mk
      ((TopPair.Hom.fst (diskBoundaryPairToCube.{u} (m + 1))) (diskCenter (m + 1)))) :
    ((cubeBoundaryPair.{u} (m + 1)).twistedCubicalSingularHomologyIso L (m + 1)).hom
        (((cubeBoundaryPair.{u} (m + 1)).twistedCubicalChainComplex L).homologyπ (m + 1)
          (twistedCubicalCycleOfCube (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1)) a)) =
      (-1 : R) ^ (m + 1).choose 2 •
        twistedHomologyMap (diskBoundaryPairToCube.{u} (m + 1)) L (m + 1)
          ((twistedHomologyDiskBoundaryPairIso (m + 1) _).inv (L.map q a)) := by
  obtain ⟨η, hη⟩ := exists_constantFunctor_hom_app_eq L a
  have hsq {A B C D : ModuleCat.{u} R} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {k : C ⟶ D}
      (w : f ≫ g = h ≫ k) (x : A) : g (f x) = k (h x) := by
    rw [← ConcreteCategory.comp_apply, w, ConcreteCategory.comp_apply]
  -- Reduce to the constant system and the coefficient `1`, through the naturality of the
  -- comparison in the local system.
  rw [homologyπ_twistedCubicalCycleOfCube_upCube_eq hη,
    hsq ((cubeBoundaryPair.{u} (m + 1)).twistedCubicalSingularHomologyIso_hom_naturality _ η
      (m + 1))]
  -- On the constant system, the comparison is the one without coefficients, under which the
  -- identity cube is a signed generator transported from the disk.
  have h₂ := (ConcreteCategory.congr_hom (TopPair.twistedCubicalSingularHomologyIso_constant R
    (cubeBoundaryPair.{u} (m + 1)) (m + 1))
    (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex R).homologyπ (m + 1)
      (cubicalCycleOfCube R (upCube.{u} (m + 1)) (mapsTo_upCube_boundary (m + 1))))).trans
    (singularCubicalHomologyIso_inv_eq_neg_one_pow_smul_of_isCubicalRepresentative_upCube R
      ((isCubicalRepresentative_iff _ _).2 ⟨_, (cokernel_π_f_ofCube R _).trans
        (iCycles_cubicalCycleOfCube R _ _).symm, rfl⟩))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h₂
  replace h₂ :=
    congrArg ((cubeBoundaryPair.{u} (m + 1)).twistedHomologyConstantIso _ (m + 1)).inv h₂
  rw [Iso.hom_inv_id_apply] at h₂
  rw [h₂, map_smul, map_smul, singularHomologyCubeBoundaryPairIso_inv,
    ConcreteCategory.comp_apply]
  refine congrArg ((-1 : R) ^ (m + 1).choose 2 • ·) ?_
  -- Move the class and the change of coefficients from the cube to the disk.
  rw [hsq (TopPair.twistedHomologyConstantIso_inv_pair_naturality (ModuleCat.of R R)
      (diskBoundaryPairToCube.{u} (m + 1)) (m + 1)), ConcreteCategory.comp_apply,
    hsq (TopPair.twistedHomologyMap_naturality (diskBoundaryPairToCube.{u} (m + 1)) _ η (m + 1))]
  exact congrArg (TopPair.twistedHomologyMap (diskBoundaryPairToCube.{u} (m + 1)) L (m + 1))
    (twistedHomologyCoefficientMap_singularHomologyDiskBoundaryPairIso_inv_one hη q)

end TauCeti
