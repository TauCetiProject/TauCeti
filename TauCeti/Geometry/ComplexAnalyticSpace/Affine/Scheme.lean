/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Manifold
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Polynomial.ClosedSubspace
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Algebra.Field.ULift
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction
import TauCeti.FieldTheory.IsAlgClosed.ULift
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Nullstellensatz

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
The comparison is natural: a morphism of closed analytic subspaces that pulls polynomial classes
back along a ring map `φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I` on global sections lies over the morphism of
spectra induced by `φ` (`TauCeti.ComplexAnalyticSpace.uliftMap_comp_toSpecQuotient`).
On stalks, the comparison sends the class of a polynomial to the class of the germ of its
holomorphic function (`Ideal.toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk`).

On points, the comparison sends a complex zero `z` of `I` to the maximal ideal of polynomial
classes vanishing at `z`. It is injective (`Ideal.toSpecQuotient_base_injective`), and its image is
exactly the set of closed points of the spectrum (`Ideal.range_toSpecQuotient_base`); surjectivity
onto the closed points is Hilbert's Nullstellensatz
(`MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton`). The preimage of the basic open set of
a polynomial class is the set where the polynomial does not vanish
(`Ideal.preimage_toSpecQuotient_base_basicOpen`).

Since `ULift ℂ` is algebraically closed, Mathlib's `AlgebraicGeometry.pointEquivClosedPoint`
identifies the closed points of the spectrum with its complex points, the sections of its
structure morphism to `Spec (ULift ℂ)`. Composing, `Ideal.toComplexAnalyticSpacePointEquiv`
identifies the points of the analytic model with these complex points, the section attached to a
point `x` sending the point of `Spec (ULift ℂ)` to the image of `x` under the comparison.

The equivalence with complex points is a homeomorphism for the native scheme point topology
(`Ideal.toComplexAnalyticSpacePointHomeomorph`). Continuity follows from polynomial evaluation,
and the inverse topology is read off from the coordinate values. This adapts the affine
complex-point topology comparison in HodgeConjecture
(<https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/ComplexPoint/AffineSpace.lean>).

See SGA 1, Exposé XII, Theorem and Definition 1.1, for the affine construction.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.ComplexAnalyticSpace
open TopCat.Presheaf TopologicalSpace
open scoped Manifold

universe u

variable {n : ℕ}

local notation "𝒫" => MvPolynomial (Fin n) ℂ
local notation "𝒰" => (⊤ : Opens (Fin n → ℂ))
local notation "𝒪" => TopCat.Sheaf.presheaf (C := CommRingCat)
  (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰)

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

/-- The canonical identification of the affine analytic space with its lifted local model. -/
def toComplexAnalyticSpaceLeftIso (I : Ideal 𝒫) :
    (toComplexAnalyticSpace.{u} I).obj.left ≅
      (closedAnalyticSubspace.toOver.{u} I.toHolomorphic).left :=
  eqToIso (congrArg Over.left (toComplexAnalyticSpace_obj.{u} I))

/-- The forward map of the local-model identification is transport along the object equality. -/
@[simp]
theorem toComplexAnalyticSpaceLeftIso_hom (I : Ideal 𝒫) :
    (toComplexAnalyticSpaceLeftIso.{u} I).hom = eqToHom (toComplexAnalyticSpace_left.{u} I) :=
  (rfl)

/-- The inverse map of the local-model identification transports back to the affine space. -/
@[simp]
theorem toComplexAnalyticSpaceLeftIso_inv (I : Ideal 𝒫) :
    (toComplexAnalyticSpaceLeftIso.{u} I).inv = eqToHom (toComplexAnalyticSpace_left.{u} I).symm :=
  (rfl)

/-- Polynomial classes as sections of the universe lift of the closed analytic subspace: the
universe lift of `Ideal.polynomialQuotientToSections`. -/
def polynomialQuotientToLiftedSections (I : Ideal 𝒫) :
    CommRingCat.of (ULift.{u} (𝒫 ⧸ I)) ⟶
      LocallyRingedSpace.Γ.obj (op (closedAnalyticSubspace (toHolomorphic I)).ulift.{u}) :=
  CommRingCat.ofHom (polynomialQuotientToSections I).ulift ≫
    (closedAnalyticSubspace (toHolomorphic I)).uliftΓIso.{u}.inv

/-- `Ideal.polynomialQuotientToLiftedSections I` is the universe lift of the map from the
polynomial quotient to the global sections of the closed analytic subspace. -/
theorem polynomialQuotientToLiftedSections_def (I : Ideal 𝒫) :
    polynomialQuotientToLiftedSections.{u} I =
      CommRingCat.uliftFunctor.{u}.map (CommRingCat.ofHom (polynomialQuotientToSections I)) ≫
        (closedAnalyticSubspace (toHolomorphic I)).uliftΓIso.{u}.inv :=
  (rfl)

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
theorem toSpecQuotient_left (I : Ideal 𝒫) :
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
    (toComplexAnalyticSpaceLeftIso.{u} I))

/-- The zero-locus homeomorphism acts by the canonical transport on the carrier.
Use this equation explicitly when working with the transport. -/
theorem toComplexAnalyticSpaceHomeomorph_apply (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    toComplexAnalyticSpaceHomeomorph I x =
      (eqToHom (toComplexAnalyticSpace_left.{u} I)).base x :=
  (rfl)

/-- The stalk at a point of the affine analytic model is the holomorphic germ ring at the
corresponding complex zero modulo the extended defining ideal. -/
def toComplexAnalyticSpaceStalkEquiv (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    (toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x ≃+*
      ((𝒪).stalk (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val ⧸
        (𝒪).stalkIdeal I.toHolomorphic (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val) :=
  ((asIso (I.toComplexAnalyticSpaceLeftIso.hom.stalkMap x)).commRingCatIsoToRingEquiv.symm).trans
    (closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic
      (I.toComplexAnalyticSpaceLeftIso.hom.base x).down)

/-- Compute the affine stalk equivalence by transporting to the local model and taking the
class of the resulting germ. -/
theorem toComplexAnalyticSpaceStalkEquiv_apply (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left)
    (s : (toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalk x) :
    toComplexAnalyticSpaceStalkEquiv I x s =
      closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic
        (I.toComplexAnalyticSpaceLeftIso.hom.base x).down
        ((asIso (I.toComplexAnalyticSpaceLeftIso.hom.stalkMap x)).inv s) :=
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

/-- **The comparison on stalks.** At a point `x` of the affine analytic model, the stalk map of
the comparison with `Spec (ℂ[X] ⧸ I)` sends the class of a polynomial to the class, modulo the
extended ideal, of the germ of its holomorphic function at the complex point of `x`. -/
theorem toComplexAnalyticSpaceStalkEquiv_stalkMap_toStalk (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) (p : 𝒫) :
    I.toComplexAnalyticSpaceStalkEquiv x ((toSpecQuotient I).left.stalkMap x
      (StructureSheaf.toStalk _ _ (ULift.up (Ideal.Quotient.mk I p)))) =
      Ideal.Quotient.mk _ (holomorphicGerm
        (I.toComplexAnalyticSpaceLeftIso.hom.base x).down.val p) := by
  -- The steps `h₁` and `h₂` unfold `Ideal.polynomialQuotientToGlobalSections`,
  -- `Ideal.polynomialQuotientToLiftedSections` and `Ideal.toComplexAnalyticSpaceLeftIso`: the
  -- global sections of the model are those of the lifted closed subspace, moved along `eqToHom`.
  let e := eqToHom (toComplexAnalyticSpace_left.{u} I)
  let A := closedAnalyticSubspace (toHolomorphic I)
  let z := (I.toComplexAnalyticSpaceLeftIso.hom.base x).down
  let t : (A.ulift.{u}).presheaf.obj (op ⊤) :=
    polynomialQuotientToLiftedSections I (ULift.up (Ideal.Quotient.mk I p))
  have h₁ : (toSpecQuotient I).left.stalkMap x
      (StructureSheaf.toStalk _ _ (ULift.up (Ideal.Quotient.mk I p))) =
        e.stalkMap x (A.ulift.{u}.presheaf.Γgerm (e.base x) t) := by
    calc _ = (toComplexAnalyticSpace.{u} I).obj.left.presheaf.Γgerm x
            (LocallyRingedSpace.Γ.map (toSpecQuotient I).left.op
              (toSpecΓ (CommRingCat.of (ULift.{u} (𝒫 ⧸ I))) (ULift.up (Ideal.Quotient.mk I p)))) :=
          LocallyRingedSpace.stalkMap_toStalk_apply _ _ _
      _ = (toComplexAnalyticSpace.{u} I).obj.left.presheaf.Γgerm x
            (polynomialQuotientToGlobalSections I (ULift.up (Ideal.Quotient.mk I p))) :=
          congrArg _ (ConcreteCategory.congr_hom (toSpecQuotient_Γ I) _)
      _ = _ := (LocallyRingedSpace.stalkMap_germ_apply e ⊤ x (Opens.mem_top _) t).symm
  have h₂ : t = ULift.up (TopCat.Presheaf.quotientIdealSheaf.restrictRingHom 𝒪 (toHolomorphic I)
      (closedAnalyticSubspace.zeroLocus (toHolomorphic I)) ⊤ (polynomialToHolomorphic n p)) :=
    (CommRingCat.comp_apply _ _ _).trans
      ((A.uliftΓIso_inv_apply _).trans (congrArg ULift.up (polynomialQuotientToSections_mk I p)))
  have h₃ : (asIso (I.toComplexAnalyticSpaceLeftIso.hom.stalkMap x)).inv
      (e.stalkMap x (A.ulift.{u}.presheaf.Γgerm (e.base x) t)) =
        A.ulift.{u}.presheaf.Γgerm (e.base x) t :=
    CommRingCat.inv_hom_apply (asIso (I.toComplexAnalyticSpaceLeftIso.hom.stalkMap x)) _
  rw [h₁, toComplexAnalyticSpaceStalkEquiv_apply, h₃, h₂, holomorphicGerm_apply]
  exact (closedAnalyticSubspace.toOverStalkEquiv_germ (J := toHolomorphic I) (z := z)
    (Opens.mem_top _) _).trans
    (TopCat.Presheaf.quotientIdealSheaf.sectionsEquiv_restrictRingHom_apply (F := 𝒪)
      (J := toHolomorphic I) (Z := closedAnalyticSubspace.zeroLocus (toHolomorphic I)) ⊤
      (polynomialToHolomorphic n p) ⟨z, Opens.mem_top _⟩)

/-- Evaluation of polynomial classes at the complex zero of `I` underlying a point `x` of the
affine analytic model. -/
private def evalAtPoint (I : Ideal 𝒫) (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    ULift.{u} (𝒫 ⧸ I) →+* ℂ :=
  (Ideal.Quotient.lift I (MvPolynomial.eval (toComplexAnalyticSpaceHomeomorph I x).down.val.val)
    fun p hp ↦ mem_zeroLocus_toHolomorphic_iff.mp
      (toComplexAnalyticSpaceHomeomorph I x).down.property p hp).comp
    ULift.ringEquiv.toRingHom

private theorem evalAtPoint_up_mk (I : Ideal 𝒫) (x : (toComplexAnalyticSpace.{u} I).obj.left)
    (p : 𝒫) :
    evalAtPoint I x (ULift.up (Ideal.Quotient.mk I p)) =
      MvPolynomial.eval (toComplexAnalyticSpaceHomeomorph I x).down.val.val p :=
  (RingHom.comp_apply _ _ _).trans (Ideal.Quotient.lift_mk _ _ _)

/-- The prime ideal of the comparison point of `x` is the kernel of evaluation at the complex
point of `x`. -/
private theorem asIdeal_toSpecQuotient_base (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    ((toSpecQuotient I).left.base x).asIdeal = RingHom.ker (evalAtPoint I x) := by
  ext ⟨q⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [toSpecQuotient_mem_asIdeal_iff, RingHom.mem_ker, evalAtPoint_up_mk]

/-- The comparison sends every point of the affine analytic model to a maximal ideal: the ideal
of polynomial classes vanishing at the corresponding complex point. -/
theorem isMaximal_toSpecQuotient_base (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    ((toSpecQuotient I).left.base x).asIdeal.IsMaximal := by
  rw [asIdeal_toSpecQuotient_base]
  refine RingHom.ker_isMaximal_of_surjective _ fun c ↦
    ⟨ULift.up (Ideal.Quotient.mk I (MvPolynomial.C c)), ?_⟩
  rw [evalAtPoint_up_mk, MvPolynomial.eval_C]

/-- The comparison sends every point of the affine analytic model to a closed point of the
spectrum. -/
theorem toSpecQuotient_base_mem_closedPoints (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    (toSpecQuotient I).left.base x ∈ closedPoints (PrimeSpectrum (ULift.{u} (𝒫 ⧸ I))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (isMaximal_toSpecQuotient_base I x)

/-- **The comparison is injective on points.** Distinct complex zeros of `I` are separated by a
linear polynomial `X i - C (z i)`, so they give distinct maximal ideals. -/
theorem toSpecQuotient_base_injective (I : Ideal 𝒫) :
    Function.Injective (toSpecQuotient.{u} I).left.base := by
  intro x y hxy
  let z := (toComplexAnalyticSpaceHomeomorph I x).down
  have hwz : (toComplexAnalyticSpaceHomeomorph I y).down.val.val = z.val.val := funext fun i ↦ by
    have hx : ULift.up (Ideal.Quotient.mk I (MvPolynomial.X i - MvPolynomial.C (z.val.val i))) ∈
        ((toSpecQuotient I).left.base x).asIdeal := by
      simp [toSpecQuotient_mem_asIdeal_iff, z]
    rw [hxy] at hx
    simpa [toSpecQuotient_mem_asIdeal_iff, sub_eq_zero] using hx
  exact (toComplexAnalyticSpaceHomeomorph I).injective
    (ULift.ext (Subtype.ext (Subtype.ext hwz.symm)))

/-- **The complex points are the closed points.** The image of the comparison on points is the
set of closed points of the spectrum of the polynomial quotient. Every closed point is a maximal
ideal of `ℂ[X] ⧸ I`, which by Hilbert's Nullstellensatz is the ideal of a complex zero of `I`. -/
@[simp]
theorem range_toSpecQuotient_base (I : Ideal 𝒫) :
    Set.range (toSpecQuotient.{u} I).left.base =
      closedPoints (PrimeSpectrum (ULift.{u} (𝒫 ⧸ I))) := by
  refine (Set.range_subset_iff.mpr (toSpecQuotient_base_mem_closedPoints I)).antisymm
    fun P hP ↦ ?_
  let f : 𝒫 →+* ULift.{u} (𝒫 ⧸ I) := ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have : P.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hP
  have : (P.asIdeal.comap f).IsMaximal := Ideal.comap_isMaximal_of_surjective f
    (ULift.ringEquiv.symm.surjective.comp Ideal.Quotient.mk_surjective)
  obtain ⟨z, hz⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mp this
  -- `f p` is `ULift.up (Ideal.Quotient.mk I p)` by definition of `ULift.ringEquiv`.
  have hmem (p : 𝒫) : p ∈ P.asIdeal.comap f ↔ ULift.up (Ideal.Quotient.mk I p) ∈ P.asIdeal :=
    Ideal.mem_comap
  have hzI : ⟨z, trivial⟩ ∈ closedAnalyticSubspace.zeroLocus (toHolomorphic I) := by
    refine mem_zeroLocus_toHolomorphic_iff.mpr fun p hp ↦ ?_
    have hp' : p ∈ P.asIdeal.comap f := by
      rw [hmem, ULift.up_inj.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hp)]
      exact P.asIdeal.zero_mem
    rw [hz, MvPolynomial.mem_vanishingIdeal_iff] at hp'
    simpa using hp' z rfl
  refine ⟨(toComplexAnalyticSpaceHomeomorph I).symm (ULift.up ⟨⟨z, trivial⟩, hzI⟩),
    PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)⟩
  obtain ⟨q⟩ := a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [toSpecQuotient_mem_asIdeal_iff, Homeomorph.apply_symm_apply, ← hmem, hz]
  simp

/-- **The preimage of a basic open set is the nonvanishing locus.** The preimage under the
comparison of the basic open set of a polynomial class is the set of points where the polynomial
does not vanish. -/
theorem preimage_toSpecQuotient_base_basicOpen (I : Ideal 𝒫) (p : 𝒫) :
    (toSpecQuotient.{u} I).left.base ⁻¹'
        (PrimeSpectrum.basicOpen (ULift.up (Ideal.Quotient.mk I p)) :
          Set (PrimeSpectrum (ULift.{u} (𝒫 ⧸ I)))) =
      {x | MvPolynomial.eval (toComplexAnalyticSpaceHomeomorph I x).down.val.val p ≠ 0} :=
  Set.ext fun x ↦ not_congr (toSpecQuotient_mem_asIdeal_iff I x p)

/-- **The points of the affine analytic model are the complex points of the scheme.** The points
of the analytic model of `I` correspond to the sections of the structure morphism
`Spec (ℂ[X] ⧸ I) → Spec ℂ`, lifted to universe `u`: a point `x` goes to the unique section whose
image is the comparison point of `x`. -/
def toComplexAnalyticSpacePointEquiv (I : Ideal 𝒫) :
    (toComplexAnalyticSpace.{u} I).obj.left ≃
      {p : Spec (CommRingCat.of (ULift.{u} ℂ)) ⟶ Spec (CommRingCat.of (ULift.{u} (𝒫 ⧸ I))) //
        p ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)).ulift) = 𝟙 _} :=
  (Equiv.ofInjective _ (toSpecQuotient_base_injective I)).trans
    ((Set.equivOfEq (range_toSpecQuotient_base I)).trans
      (pointEquivClosedPoint (Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)).ulift))).symm)

/-- The complex point attached to `x` sends the point of `Spec (ULift ℂ)` to the comparison point
of `x`. -/
@[simp]
theorem toComplexAnalyticSpacePointEquiv_apply_closedPoint (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    (toComplexAnalyticSpacePointEquiv I x).val (IsLocalRing.closedPoint (ULift.{u} ℂ)) =
      (toSpecQuotient I).left.base x :=
  -- The section attached to `x` is, by definition, Mathlib's `pointOfClosedPoint` at the
  -- comparison point of `x`.
  pointOfClosedPoint_apply _ _ _ _

/-- A complex point `p` of `Spec (ℂ[X] ⧸ I)` is the comparison point of the corresponding point of
the analytic model. -/
@[simp]
theorem toSpecQuotient_base_toComplexAnalyticSpacePointEquiv_symm (I : Ideal 𝒫)
    (p : {p : Spec (CommRingCat.of (ULift.{u} ℂ)) ⟶ Spec (CommRingCat.of (ULift.{u} (𝒫 ⧸ I))) //
        p ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)).ulift) = 𝟙 _}) :
    (toSpecQuotient I).left.base ((toComplexAnalyticSpacePointEquiv I).symm p) =
      p.val (IsLocalRing.closedPoint (ULift.{u} ℂ)) := by
  rw [← toComplexAnalyticSpacePointEquiv_apply_closedPoint, Equiv.apply_symm_apply]

section PointTopology

open Topology

open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

attribute [local instance] ULift.algebra'

-- Mathlib's lifted algebra map applies the original scalar map to the lowered element.
private theorem algebraMap_ulift_eq (I : Ideal 𝒫) :
    algebraMap (ULift.{u} ℂ) (ULift.{u} (𝒫 ⧸ I)) =
      (algebraMap ℂ (𝒫 ⧸ I)).ulift :=
  RingHom.ext fun _ ↦ rfl

private def evalAtPointAlgHom (I : Ideal 𝒫) (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    ULift.{u} (𝒫 ⧸ I) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ where
  toRingHom := ULift.ringEquiv.symm.toRingHom.comp (evalAtPoint I x)
  commutes' r := by
    apply ULift.down_injective
    -- The lifted algebra map sends a scalar to its constant polynomial class.
    change evalAtPoint I x (ULift.up (Ideal.Quotient.mk I (MvPolynomial.C r.down))) = _
    rw [evalAtPoint_up_mk, MvPolynomial.eval_C, Algebra.algebraMap_self, RingHom.id_apply]

private theorem evalAtPointAlgHom_apply_mk (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) (p : 𝒫) :
    (evalAtPointAlgHom I x (ULift.up (Ideal.Quotient.mk I p))).down =
      MvPolynomial.eval (toComplexAnalyticSpaceHomeomorph I x).down.val.val p :=
  evalAtPoint_up_mk I x p

private theorem evalAtPointAlgHom_continuous (I : Ideal 𝒫) :
    Continuous (evalAtPointAlgHom.{u} I) := by
  apply PointTopology.continuous_iff.2
  rintro ⟨q⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hc := MvPolynomial.continuous_eval p
  apply Homeomorph.ulift.isInducing.continuous_iff.2
  -- Transport continuity along ULift.down to use polynomial evaluation over ℂ.
  change Continuous (fun x ↦ (evalAtPointAlgHom I x (ULift.up (Ideal.Quotient.mk I p))).down)
  simp_rw [evalAtPointAlgHom_apply_mk]
  exact hc.comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp
      (Homeomorph.ulift.continuous.comp (toComplexAnalyticSpaceHomeomorph I).continuous)))

private theorem evalAtPointAlgHom_specMap (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    Spec.map (CommRingCat.ofHom (evalAtPointAlgHom I x).toRingHom) =
      (toComplexAnalyticSpacePointEquiv I x).val := by
  apply AlgebraicGeometry.ext_of_apply_closedPoint_eq
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)).ulift))
  · rw [← algebraMap_ulift_eq I]
    exact Spec.map_algHom_comp_map_algebraMap_self (evalAtPointAlgHom I x)
  · exact (toComplexAnalyticSpacePointEquiv I x).property
  · rw [toComplexAnalyticSpacePointEquiv_apply_closedPoint]
    apply PrimeSpectrum.ext
    rw [asIdeal_toSpecQuotient_base]
    ext a
    -- On spectra a ring homomorphism sends primes by comap; the attached point is
    -- the closed point of the lifted complex field.
    change a ∈ (PrimeSpectrum.comap (evalAtPointAlgHom I x).toRingHom
      (IsLocalRing.closedPoint (ULift.{u} ℂ))).asIdeal ↔ _
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    -- The ideal underlying the closed point is the field's maximal ideal.
    change evalAtPointAlgHom I x a ∈ IsLocalRing.maximalIdeal (ULift.{u} ℂ) ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, RingHom.mem_ker]
    exact ULift.down_injective.eq_iff.symm

private def evalAtPointMap (I : Ideal 𝒫) :
    (toComplexAnalyticSpace.{u} I).obj.left →
      SchemePointTopology.Points (R := ULift.{u} ℂ)
        (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (𝒫 ⧸ I))) :=
  (SchemePointTopology.affineHomeomorph (k := ULift.{u} ℂ) (R := ULift.{u} ℂ)
    (ULift.{u} (𝒫 ⧸ I))) ∘ evalAtPointAlgHom I

private theorem evalAtPointMap_val (I : Ideal 𝒫) (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    (evalAtPointMap I x).val = (toComplexAnalyticSpacePointEquiv I x).val := by
  rw [evalAtPointMap, Function.comp_apply, SchemePointTopology.affineHomeomorph_apply,
    Spec.homEquivAlgHom_symm_apply_val, evalAtPointAlgHom_specMap]

private theorem evalAtPointMap_isEmbedding (I : Ideal 𝒫) :
    IsEmbedding (evalAtPointMap.{u} I) := by
  let e := SchemePointTopology.affineHomeomorph (k := ULift.{u} ℂ) (R := ULift.{u} ℂ)
    (ULift.{u} (𝒫 ⧸ I))
  let q : SchemePointTopology.Points (R := ULift.{u} ℂ)
      (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (𝒫 ⧸ I))) → Fin n → ℂ :=
    fun y i ↦ (e.symm y (ULift.up (Ideal.Quotient.mk I (MvPolynomial.X i)))).down
  have hq : Continuous q := by
    refine continuous_pi fun i ↦ ?_
    exact Homeomorph.ulift.continuous.comp
      ((PointTopology.continuous_eval _).comp e.symm.continuous)
  have heq : q ∘ evalAtPointMap I =
      fun x ↦ (toComplexAnalyticSpaceHomeomorph I x).down.val.val := by
    funext x i
    -- Unfold the coordinate map and the affine point correspondence before
    -- cancelling the affine-homeomorphism transport.
    change (e.symm (e (evalAtPointAlgHom I x))
      (ULift.up (Ideal.Quotient.mk I (MvPolynomial.X i)))).down = _
    rw [Homeomorph.symm_apply_apply, evalAtPointAlgHom_apply_mk, MvPolynomial.eval_X]
  refine .of_comp (e.continuous.comp (evalAtPointAlgHom_continuous I)) hq ?_
  rw [heq]
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp
    (Homeomorph.ulift.isEmbedding.comp (toComplexAnalyticSpaceHomeomorph I).isEmbedding))

private theorem pointTopologyPoint_property (I : Ideal 𝒫)
    (y : SchemePointTopology.Points (R := ULift.{u} ℂ)
      (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (𝒫 ⧸ I)))) :
    y.val ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒫 ⧸ I)).ulift) = 𝟙 _ := by
  have hy := y.property
  -- The structure morphisms of affine schemes are Spec of their scalar algebra maps.
  change y.val ≫ Spec.map (CommRingCat.ofHom
    (algebraMap (ULift.{u} ℂ) (ULift.{u} (𝒫 ⧸ I)))) =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℂ) (ULift.{u} ℂ))) at hy
  rw [algebraMap_ulift_eq I, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] at hy
  exact hy

private theorem evalAtPointMap_surjective (I : Ideal 𝒫) :
    Function.Surjective (evalAtPointMap.{u} I) := by
  intro y
  have hy := pointTopologyPoint_property I y
  obtain ⟨x, hx⟩ := (toComplexAnalyticSpacePointEquiv I).surjective ⟨y.val, hy⟩
  refine ⟨x, Subtype.ext ?_⟩
  rw [evalAtPointMap_val, hx]

/-- The carrier of an affine complex analytic model is homeomorphic to the complex points of
its affine scheme, endowed with the scheme point topology. -/
def toComplexAnalyticSpacePointHomeomorph (I : Ideal 𝒫) :
    (toComplexAnalyticSpace.{u} I).obj.left ≃ₜ
      SchemePointTopology.Points (R := ULift.{u} ℂ)
        (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (𝒫 ⧸ I))) :=
  (evalAtPointMap_isEmbedding I).toHomeomorphOfSurjective (evalAtPointMap_surjective I)

/-- The homeomorphism has the same underlying point as the affine analytic model's canonical
point equivalence. -/
@[simp]
theorem toComplexAnalyticSpacePointHomeomorph_apply_val (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) :
    (toComplexAnalyticSpacePointHomeomorph I x).val =
      (toComplexAnalyticSpacePointEquiv I x).val := by
  unfold toComplexAnalyticSpacePointHomeomorph
  rw [IsEmbedding.toHomeomorphOfSurjective_apply]
  exact evalAtPointMap_val I x

/-- The inverse homeomorphism recovers the underlying closed point of the affine scheme. -/
@[simp]
theorem toSpecQuotient_base_toComplexAnalyticSpacePointHomeomorph_symm (I : Ideal 𝒫)
    (y : SchemePointTopology.Points (R := ULift.{u} ℂ)
      (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (𝒫 ⧸ I)))) :
    (toSpecQuotient I).left.base ((toComplexAnalyticSpacePointHomeomorph I).symm y) =
      y.val (IsLocalRing.closedPoint (ULift.{u} ℂ)) := by
  rw [← toComplexAnalyticSpacePointEquiv_apply_closedPoint]
  rw [← toComplexAnalyticSpacePointHomeomorph_apply_val, Homeomorph.apply_symm_apply]

/-- The algebra homomorphism corresponding to an analytic point evaluates polynomial classes
at its coordinates. -/
@[simp]
theorem toComplexAnalyticSpacePointHomeomorph_apply_mk (I : Ideal 𝒫)
    (x : (toComplexAnalyticSpace.{u} I).obj.left) (p : 𝒫) :
    (Spec.homEquivAlgHom (toComplexAnalyticSpacePointHomeomorph I x)
      (ULift.up (Ideal.Quotient.mk I p))).down =
      MvPolynomial.eval (toComplexAnalyticSpaceHomeomorph I x).down.val.val p := by
  unfold toComplexAnalyticSpacePointHomeomorph
  rw [IsEmbedding.toHomeomorphOfSurjective_apply, evalAtPointMap, Function.comp_apply,
    SchemePointTopology.affineHomeomorph_apply, Equiv.apply_symm_apply]
  exact evalAtPointAlgHom_apply_mk I x p

end PointTopology

end Ideal

namespace TauCeti.ComplexAnalyticSpace

open holomorphicStructureSheaf

variable {m : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {J : Ideal (MvPolynomial (Fin m) ℂ)}

/-- **Morphisms of local models over morphisms of spectra.** A morphism from the closed analytic
subspace of `I` to that of `J` which, on global sections, pulls polynomial classes back along
`φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I` is, as a morphism of affine analytic models, compatible with the
comparisons and the morphism of spectra induced by `φ`. -/
theorem uliftMap_comp_toSpecQuotient
    (g : closedAnalyticSubspace (Ideal.toHolomorphic I) ⟶
      closedAnalyticSubspace (Ideal.toHolomorphic J))
    (φ : MvPolynomial (Fin m) ℂ ⧸ J →+* MvPolynomial (Fin n) ℂ ⧸ I)
    (hΓ : CommRingCat.ofHom (Ideal.polynomialQuotientToSections J) ≫ LocallyRingedSpace.Γ.map g.op =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (Ideal.polynomialQuotientToSections I)) :
    eqToHom (Ideal.toComplexAnalyticSpace_left.{u} I) ≫ LocallyRingedSpace.uliftMap.{u} g ≫
        eqToHom (Ideal.toComplexAnalyticSpace_left.{u} J).symm ≫
          (Ideal.toSpecQuotient.{u} J).left =
      (Ideal.toSpecQuotient.{u} I).left ≫
        Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ.ulift) := by
  rw [Ideal.toSpecQuotient_left, Ideal.toSpecQuotient_left]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have key := LocallyRingedSpace.uliftMap_comp_toΓSpec_comp_locallyRingedSpaceMap.{u, 0} g _ _ hΓ
  rw [← Spec.locallyRingedSpaceMap_comp, Ideal.polynomialQuotientToLiftedSections_def,
    Ideal.polynomialQuotientToLiftedSections_def, cancel_epi]
  -- `cancel_epi` drops the leading `eqToHom` shared by both sides. What is left is `key`, which
  -- holds with the spectrum written as `Spec.locallyRingedSpaceObj` rather than as the
  -- underlying object of `Over.mk`, which agree by definition, so it is applied up to unfolding.
  refine key.trans ?_
  -- The remaining ring maps agree: the universe lift of `φ ≫ ψ` is the lift of `φ` followed by
  -- that of `ψ` (`CommRingCat.uliftFunctor_map_hom`). The composite `φ ≫ ψ` is typed with the
  -- global sections written as `Γ.obj` on one side and as the presheaf on `⊤` on the other, so it
  -- cannot be rewritten; `congr` closes the goal by unfolding `uliftFunctor.map` instead.
  congr 2

end TauCeti.ComplexAnalyticSpace
