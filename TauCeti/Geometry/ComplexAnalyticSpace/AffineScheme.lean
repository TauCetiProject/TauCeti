/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Polynomial.ClosedSubspace
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Analytic models of affine complex schemes

For an ideal of multivariate complex polynomials, `Ideal.toComplexAnalyticSpace`
extends the ideal to holomorphic functions and takes the associated closed analytic subspace.
The comparison `Ideal.toSpecQuotient` is induced by polynomial evaluation on
global sections, via Mathlib's `LocallyRingedSpace.toΓSpec`. It follows the lifted construction
in `TauCeti.closedAnalyticSubspace.toOver` using the polynomial-quotient section map
in place of the constant-section map. It is a morphism over
`Spec (ULift ℂ)` in every universe. The analytic structure sheaf uses the extended ideal,
so the construction retains the equations of nonreduced schemes.
`Ideal.toSpecQuotient_mem_asIdeal_iff` computes the image prime by vanishing, and
`Ideal.toSpecQuotient_Γ` identifies pullback with `Ideal.polynomialQuotientToGlobalSections` using
`AlgebraicGeometry.LocallyRingedSpace.Γ_map_toΓSpec_comp`.

See SGA 1, Exposé XII, Theorem and Definition 1.1, for the affine construction.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.ComplexAnalyticSpace
open TopCat.Presheaf TopologicalSpace
open scoped Manifold

universe u

variable {n : ℕ}

local notation "𝒫" => MvPolynomial (Fin n) ℂ

namespace Ideal

/-- The affine analytic space cut out by all equations in the polynomial ideal `I`. -/
def toComplexAnalyticSpace (I : Ideal 𝒫) : ComplexAnalyticSpace.{u} :=
  ComplexAnalyticSpace.ofClosedAnalyticSubspace (toHolomorphic I)
    (by
      rw [toHolomorphic_def]
      exact Ideal.FG.map (IsNoetherian.noetherian I) (polynomialToHolomorphic n).toRingHom)

/-- The underlying locally ringed space over `Spec (ULift ℂ)` is the closed analytic model of
the extended polynomial ideal. -/
@[simp]
theorem toComplexAnalyticSpace_obj (I : Ideal 𝒫) :
    (toComplexAnalyticSpace.{u} I).obj =
      closedAnalyticSubspace.toOver.{u} (toHolomorphic I) :=
  ComplexAnalyticSpace.ofClosedAnalyticSubspace_obj _ _

/-- The locally ringed space of the affine analytic model is the universe-lifted closed
subspace cut out by the extended ideal. -/
theorem toComplexAnalyticSpace_left (I : Ideal 𝒫) :
    (toComplexAnalyticSpace.{u} I).obj.left =
      (closedAnalyticSubspace (toHolomorphic I)).ulift.{u} :=
  (congrArg Over.left (toComplexAnalyticSpace_obj.{u} I)).trans
    (closedAnalyticSubspace.toOver_left _)

/-- Polynomial classes as sections of the universe lift of the closed analytic subspace. -/
private def polynomialQuotientToLiftedSections (I : Ideal 𝒫) :
    CommRingCat.of (ULift.{u} (𝒫 ⧸ I)) ⟶
      LocallyRingedSpace.Γ.obj (op (closedAnalyticSubspace (toHolomorphic I)).ulift.{u}) :=
  CommRingCat.ofHom (polynomialQuotientToSections I).ulift ≫
    (closedAnalyticSubspace (toHolomorphic I)).uliftΓIso.{u}.inv

/-- Polynomial classes restrict to global sections of the affine analytic model. -/
def polynomialQuotientToGlobalSections (I : Ideal 𝒫) :
    CommRingCat.of (ULift.{u} (𝒫 ⧸ I)) ⟶
      LocallyRingedSpace.Γ.obj (op (toComplexAnalyticSpace.{u} I).obj.left) :=
  polynomialQuotientToLiftedSections I ≫
    LocallyRingedSpace.Γ.map (eqToHom (toComplexAnalyticSpace_left.{u} I)).op

/-- The canonical map from the analytic model to the spectrum of the polynomial quotient, over
`Spec (ULift ℂ)`. The map is induced by restriction of polynomial functions to the analytic
quotient. -/
def toSpecQuotient (I : Ideal 𝒫) :
    (toComplexAnalyticSpace.{u} I).obj ⟶
      Over.mk (Spec.locallyRingedSpaceMap
        (CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)).ulift)) :=
  let A := closedAnalyticSubspace (toHolomorphic I)
  eqToHom (toComplexAnalyticSpace_obj.{u} I) ≫
  Over.homMk (A.ulift.{u}.toΓSpec ≫
    Spec.locallyRingedSpaceMap (polynomialQuotientToLiftedSections I)) (by
    have h₀ : CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)) ≫
        CommRingCat.ofHom (polynomialQuotientToSections I) =
          CommRingCat.ofHom (closedAnalyticSubspace.constRingHom (toHolomorphic I)) := by
      ext c
      exact polynomialQuotientToSections_algebraMap I c
    have h := congrArg (CommRingCat.uliftFunctor.{u}.map) h₀
    rw [Functor.map_comp] at h
    have hcomp : CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)).ulift ≫
        polynomialQuotientToLiftedSections I =
        CommRingCat.ofHom (closedAnalyticSubspace.constRingHom
          (toHolomorphic I)).ulift ≫ A.uliftΓIso.{u}.inv :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.uliftΓIso.{u}.inv) h)
    calc
      _ = A.ulift.{u}.toΓSpec ≫ Spec.locallyRingedSpaceMap
          (CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)).ulift ≫ polynomialQuotientToLiftedSections I) :=
        (Category.assoc _ _ _).trans
          (congrArg (A.ulift.{u}.toΓSpec ≫ ·) (Spec.locallyRingedSpaceMap_comp _ _).symm)
      _ = _ := by
        rw [hcomp, closedAnalyticSubspace.toOver_hom])

/-- The comparison morphism is induced by the map from the polynomial quotient to global
sections of the analytic model. -/
private theorem toSpecQuotient_left (I : Ideal 𝒫) :
    (toSpecQuotient.{u} I).left =
      eqToHom (toComplexAnalyticSpace_left.{u} I) ≫
        (closedAnalyticSubspace (toHolomorphic I)).ulift.{u}.toΓSpec ≫
        Spec.locallyRingedSpaceMap (polynomialQuotientToLiftedSections I) := by
  rw [toSpecQuotient, Over.comp_left, Over.eqToHom_left]
  exact congrArg (eqToHom (toComplexAnalyticSpace_left.{u} I) ≫ ·)
    (Over.homMk_left _ _)

/-- The points of the affine analytic model are the universe lift of its complex zero locus. -/
def toComplexAnalyticSpaceHomeomorph (I : Ideal 𝒫) :
    (toComplexAnalyticSpace.{u} I).obj.left ≃ₜ ULift.{u} (closedAnalyticSubspace.zeroLocus
      (toHolomorphic I)) :=
  TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso
    (eqToIso (toComplexAnalyticSpace_left.{u} I)))

/-- The zero-locus homeomorphism acts by the canonical transport on the carrier.
Use this equation explicitly when working with the transport. -/
theorem toComplexAnalyticSpaceHomeomorph_apply (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    toComplexAnalyticSpaceHomeomorph I x =
      (eqToHom (toComplexAnalyticSpace_left.{u} I)).base x :=
  (rfl)

/-- A polynomial class belongs to the comparison point's prime ideal exactly when the
polynomial vanishes at the analytic point. -/
-- Match the membership expression before `simp` normalizes its subterms.
@[simp↓]
theorem toSpecQuotient_mem_asIdeal_iff (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) (p : 𝒫) :
    ULift.up (Ideal.Quotient.mk I p) ∈ ((toSpecQuotient I).left.base x).asIdeal ↔
      MvPolynomial.eval (toComplexAnalyticSpaceHomeomorph I x).down.val.val p = 0 := by
  let A := closedAnalyticSubspace (toHolomorphic I)
  let z := (toComplexAnalyticSpaceHomeomorph I x).down
  let f := polynomialQuotientToLiftedSections.{u} I
  have hpoint : (toSpecQuotient I).left.base x =
      PrimeSpectrum.comap f.hom (A.ulift.{u}.toΓSpecFun (ULift.up z)) := by
    rw [toSpecQuotient_left, LocallyRingedSpace.comp_base, TopCat.comp_app,
      ← toComplexAnalyticSpaceHomeomorph_apply]
    exact A.ulift.{u}.toΓSpec_comp_locallyRingedSpaceMap_base_apply f
      (toComplexAnalyticSpaceHomeomorph I x)
  rw [hpoint, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  refine not_iff_not.mp ((A.ulift.{u}.notMem_prime_iff_unit_in_stalk _ (ULift.up z)).trans ?_)
  have hsection : f (ULift.up (Ideal.Quotient.mk I p)) =
      ULift.up (polynomialQuotientToSections I (Ideal.Quotient.mk I p)) :=
    (CommRingCat.comp_apply _ _ _).trans (A.uliftΓIso_inv_apply _)
  rw [hsection, polynomialQuotientToSections_mk]
  exact (closedAnalyticSubspace.isUnit_Γgerm_toOver_restrictRingHom_iff
    (J := toHolomorphic I) (z := z) (g := polynomialToHolomorphic n p)).trans
      (not_congr (congrArg (· = 0) (p.polynomialToHolomorphic_apply z.val)).to_iff)

/-- Pullback on global sections along the affine comparison is polynomial restriction, under
the canonical identification of the global sections of the spectrum with the quotient ring. -/
-- Match before simplifying the spectrum identification and the pullback.
@[simp↓, reassoc (attr := simp↓)]
theorem toSpecQuotient_Γ (I : Ideal 𝒫) :
    toSpecΓ (CommRingCat.of (ULift.{u} (𝒫 ⧸ I))) ≫
      LocallyRingedSpace.Γ.map (toSpecQuotient.{u} I).left.op =
        polynomialQuotientToGlobalSections I := by
  let A := (closedAnalyticSubspace (toHolomorphic I)).ulift.{u}
  let f := polynomialQuotientToLiftedSections.{u} I
  let e := eqToHom (toComplexAnalyticSpace_left.{u} I)
  let g := A.toΓSpec ≫ Spec.locallyRingedSpaceMap f
  have hleft : (toSpecQuotient.{u} I).left = e ≫ g := toSpecQuotient_left I
  have hmap : LocallyRingedSpace.Γ.map (e ≫ g).op =
      LocallyRingedSpace.Γ.map g.op ≫ LocallyRingedSpace.Γ.map e.op :=
    (congrArg LocallyRingedSpace.Γ.map op_comp).trans (Functor.map_comp _ _ _)
  rw [hleft]
  exact (congrArg (toSpecΓ _ ≫ ·) hmap).trans (A.Γ_map_toΓSpec_comp_assoc f _)

end Ideal
