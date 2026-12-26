/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Condensed.RestrictScalars
public import TauCeti.Condensed.Solid

import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Condensed.Solid.Discrete
import TauCeti.Condensed.Solid.RestrictScalars

/-!
# Solid condensed modules over a general ring

Mathlib's predicate `CondensedMod.IsSolid R` asks that precomposition with the solidification
maps `R[S] ⟶ R[S]^solid`, with `R[S]^solid = lim R[Sᵢ]` over the finite quotients `Sᵢ` of `S`,
be bijective. As the docstring of `CondensedMod.IsSolid` explains, this is the right notion for a
finite type `ℤ`-algebra `R`, but not for a general ring. For a general ring `R`, Scholze (with
Clausen) instead calls a condensed `R`-module solid when, for every element `r ∈ R`, it is solid as
a module over the polynomial ring `ℤ[X]` through the ring homomorphism `ℤ[X] →+* R` sending `X`
to `r`.

This file defines that predicate, `CondensedMod.IsPolynomialSolid R`, testing every ring
homomorphism `φ : ℤ[X] →+* R` (these are exactly the evaluations at elements of `R`), and proves
its formal properties:

* it suffices to test the evaluations `ℤ[X] →+* R` at the elements of `R`
  (`CondensedMod.isPolynomialSolid_iff_forall_isSolid`);
* it is the infimum over `φ : ℤ[X] →+* R` of the inverse images of `CondensedMod.IsSolid` under
  restriction of scalars along `φ` (`CondensedMod.isPolynomialSolid_eq_iInf`);
* it is invariant under isomorphism, contains the zero objects, and is closed under limits of
  every small shape, in particular under products and kernels;
* restriction of scalars along any ring homomorphism preserves it
  (`CondensedMod.isPolynomialSolid_restrictScalars`), because a polynomial test of the
  restricted module is a polynomial test of the original one;
* over `ℤ[X]` itself it implies `CondensedMod.IsSolid`, by the identity test
  (`CondensedMod.IsPolynomialSolid.isSolid`);
* every discrete condensed module satisfies it (`CondensedMod.isPolynomialSolid_of_isDiscrete`);
* when `R` is finitely generated as an abelian group, a single test `φ : ℤ[X] →+* R` already
  detects `CondensedMod.IsSolid R` (`CondensedMod.isSolid_restrictScalars_polynomial_iff`);
* it agrees with `CondensedMod.IsSolid R` when `R` is finitely generated as an abelian group, for
  example for `R = ℤ` and `R = ℤ/n` (`CondensedMod.isPolynomialSolid_iff_isSolid`).

The ring `ℤ[X]` is the polynomial ring over the universe-lifted integers `ULift ℤ`, so that it
lives in the same universe as the coefficient rings of `CondensedMod`.

The comparison with `CondensedMod.IsSolid R` for finite type `ℤ`-algebras `R` which are not finite
over `ℤ`, such as `R = ℤ[X]`, is not proved here: it needs the structure theory of solid modules
over `ℤ[X]`.

## References

* P. Scholze (joint work with D. Clausen), *Lectures on condensed mathematics*, Lecture VII,
  Definition 7.1, Examples 7.3 and footnote 14, and Proposition 7.8.
-/

public section

universe u

open CategoryTheory Limits Polynomial

namespace CondensedMod

variable (R : Type (u + 1)) [Ring R]

/-- A condensed `R`-module `A` is *polynomially solid* if for every ring homomorphism
`φ : ℤ[X] →+* R`, the condensed `ℤ[X]`-module obtained by restricting the scalars of `A` along `φ`
is solid in the sense of `CondensedMod.IsSolid`. Since `ℤ[X]` is the free ring on `X`, this tests
the action of every element `φ X` of `R`.

This is the notion of a solid module over a general (discrete) ring of Scholze (with Clausen),
*Lectures on condensed mathematics*, Lecture VII; `CondensedMod.IsSolid R` is the right notion
for a finite type `ℤ`-algebra `R`, but not for a general ring `R`. -/
class IsPolynomialSolid (A : CondensedMod.{u} R) : Prop where
  isSolid_restrictScalars (φ : (ULift.{u + 1} ℤ)[X] →+* R) :
    ((restrictScalars φ).obj A).IsSolid

variable {R}

attribute [instance] IsPolynomialSolid.isSolid_restrictScalars

/-- A condensed `R`-module is polynomially solid if and only if each of its restrictions of
scalars along a ring homomorphism `ℤ[X] →+* R` is solid. -/
theorem isPolynomialSolid_iff (A : CondensedMod.{u} R) :
    A.IsPolynomialSolid ↔
      ∀ φ : (ULift.{u + 1} ℤ)[X] →+* R, ((restrictScalars φ).obj A).IsSolid :=
  ⟨fun h ↦ h.isSolid_restrictScalars, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- Polynomial solidity is the infimum, over the ring homomorphisms `φ : ℤ[X] →+* R`, of the
inverse images of `CondensedMod.IsSolid` under restriction of scalars along `φ`. -/
theorem isPolynomialSolid_eq_iInf :
    (IsPolynomialSolid R : ObjectProperty (CondensedMod.{u} R)) =
      ⨅ φ : (ULift.{u + 1} ℤ)[X] →+* R,
        ObjectProperty.inverseImage (IsSolid _) (restrictScalars φ) := by
  funext A
  simp [isPolynomialSolid_iff]

/-- A condensed `R`-module is polynomially solid if and only if, for every `r : R`, it is solid as
a condensed `ℤ[X]`-module through the evaluation `ℤ[X] →+* R` at `r`. (For a noncommutative `R`
the evaluation is still a ring homomorphism, since integers commute with `r`.) -/
theorem isPolynomialSolid_iff_forall_isSolid (A : CondensedMod.{u} R) :
    A.IsPolynomialSolid ↔ ∀ r : R, ((restrictScalars (eval₂RingHom'
      ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) r
      fun a ↦ Int.cast_commute a.down r)).obj A).IsSolid := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨fun φ ↦ ?_⟩⟩
  -- A ring homomorphism out of `ℤ[X]` is the evaluation at the image of `X`.
  convert h (φ X)
  refine ringHom_ext (fun a ↦ ?_) (by simp)
  obtain ⟨n⟩ := a
  have : (ULift.up n : ULift.{u + 1} ℤ) = (n : ULift ℤ) := by ext; simp
  simp [this]

/-- Restriction of scalars along a ring homomorphism `f : S →+* R` preserves polynomial solidity:
the polynomial test of the restricted module along `φ` is the test of `A` along `f.comp φ`. -/
instance isPolynomialSolid_restrictScalars {S : Type (u + 1)} [Ring S] (f : S →+* R)
    (A : CondensedMod.{u} R) [A.IsPolynomialSolid] :
    ((restrictScalars f).obj A).IsPolynomialSolid :=
  ⟨fun φ ↦ ObjectProperty.prop_of_iso _ ((restrictScalarsComp φ f).app A) inferInstance⟩

/-- A polynomially solid condensed `ℤ[X]`-module is solid: test it along the identity of
`ℤ[X]`. -/
theorem IsPolynomialSolid.isSolid (A : CondensedMod.{u} (ULift.{u + 1} ℤ)[X])
    [A.IsPolynomialSolid] : A.IsSolid :=
  ObjectProperty.prop_of_iso _ ((restrictScalarsId _).app A) inferInstance

/-- A zero condensed module is polynomially solid. -/
theorem isPolynomialSolid_of_isZero {A : CondensedMod.{u} R} (hA : IsZero A) :
    A.IsPolynomialSolid :=
  ⟨fun φ ↦ isSolid_of_isZero ((restrictScalars φ).map_isZero hA)⟩

instance : ObjectProperty.ContainsZero (IsPolynomialSolid.{u} R) where
  exists_zero := ⟨_, isZero_zero _, isPolynomialSolid_of_isZero (isZero_zero _)⟩

instance (J : Type*) [Category* J] [Small.{u + 1} J] :
    ObjectProperty.IsClosedUnderLimitsOfShape (IsPolynomialSolid.{u} R) J := by
  rw [isPolynomialSolid_eq_iInf]
  infer_instance

/-- Polynomial solidity is closed under kernels, hence also under isomorphisms
(`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isClosedUnderKernels`). -/
instance : ObjectProperty.IsClosedUnderKernels (IsPolynomialSolid.{u} R) :=
  ObjectProperty.isClosedUnderKernels_of_isClosedUnderLimitsOfShape _

/-- A limit of polynomially solid condensed modules, indexed by a small category, is
polynomially solid. -/
instance isPolynomialSolid_limit {J : Type*} [Category* J] [Small.{u + 1} J]
    (F : J ⥤ CondensedMod.{u} R) [HasLimit F] [∀ j, (F.obj j).IsPolynomialSolid] :
    (limit F).IsPolynomialSolid :=
  ObjectProperty.prop_limit _ F fun _ ↦ inferInstance

/-- A product of polynomially solid condensed modules, indexed by a small type, is polynomially
solid. -/
instance isPolynomialSolid_pi {ι : Type*} [Small.{u + 1} ι] (A : ι → CondensedMod.{u} R)
    [HasProduct A] [∀ i, (A i).IsPolynomialSolid] : (∏ᶜ A).IsPolynomialSolid :=
  ObjectProperty.prop_pi _ A fun _ ↦ inferInstance

/-- The kernel of a morphism between polynomially solid condensed modules is polynomially
solid. -/
instance isPolynomialSolid_kernel {A B : CondensedMod.{u} R} (f : A ⟶ B) [A.IsPolynomialSolid]
    [B.IsPolynomialSolid] : (kernel f).IsPolynomialSolid :=
  ObjectProperty.prop_kernel _ f ‹_› ‹_›

/-- A discrete condensed module is polynomially solid: each of its restrictions of scalars is
again discrete, hence solid. -/
instance isPolynomialSolid_of_isDiscrete (A : CondensedMod.{u} R) [A.IsDiscrete] :
    A.IsPolynomialSolid :=
  ⟨fun _ ↦ inferInstance⟩

/-- A ring homomorphism out of the universe-lifted integers is unique. -/
private theorem uliftInt_ringHom_ext {R' : Type (u + 1)} [Ring R'] (f g : ULift.{u + 1} ℤ →+* R') :
    f = g :=
  RingHom.ext fun a ↦ RingHom.congr_fun (Subsingleton.elim
    (f.comp (ULift.ringEquiv (R := ℤ)).symm.toRingHom)
    (g.comp (ULift.ringEquiv (R := ℤ)).symm.toRingHom)) a.down

attribute [local instance] ULift.algebra' in
/-- If the ring `R` is finitely generated as an abelian group, then every single polynomial test
`φ : ℤ[X] →+* R` detects solidity: a condensed `R`-module is solid if and only if its restriction
of scalars along `φ` is solid. -/
theorem isSolid_restrictScalars_polynomial_iff [Module.Finite ℤ R]
    (φ : (ULift.{u + 1} ℤ)[X] →+* R) (A : CondensedMod.{u} R) :
    ((restrictScalars φ).obj A).IsSolid ↔ A.IsSolid := by
  have : IsNoetherianRing (ULift.{u + 1} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  -- `φ` factors through the commutative ring `C = ℤ[X] ⧸ ker φ`, which is finite over `ℤ[X]`
  -- and over `ℤ`. So solidity over `ℤ[X]`, over `C`, over `ℤ` and over `R` are the same.
  let C := (ULift.{u + 1} ℤ)[X] ⧸ RingHom.ker φ
  let j : C →+* R := RingHom.kerLift φ
  have : Module.Finite ℤ C := Module.Finite.of_injective j.toIntAlgHom.toLinearMap
    (RingHom.kerLift_injective φ)
  have : Module.Finite (ULift.{u + 1} ℤ) C := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Finite (ULift.{u + 1} ℤ) R := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.FinitePresentation (ULift.{u + 1} ℤ) C := Module.finitePresentation_of_finite _ _
  have : Module.FinitePresentation (ULift.{u + 1} ℤ) R := Module.finitePresentation_of_finite _ _
  have : Module.FinitePresentation (ULift.{u + 1} ℤ)[X] C :=
    Module.finitePresentation_of_finite _ _
  have hφ : φ = j.comp (algebraMap (ULift.{u + 1} ℤ)[X] C) :=
    RingHom.ext fun p ↦ (RingHom.kerLift_mk φ p).symm
  have e₁ := ObjectProperty.prop_iff_of_iso (IsSolid (ULift.{u + 1} ℤ)[X])
    ((restrictScalarsComp (algebraMap (ULift.{u + 1} ℤ)[X] C) j).app A)
  have e₂ := ObjectProperty.prop_iff_of_iso (IsSolid (ULift.{u + 1} ℤ))
    ((restrictScalarsComp (algebraMap (ULift.{u + 1} ℤ) C) j).app A)
  rw [uliftInt_ringHom_ext (j.comp (algebraMap (ULift.{u + 1} ℤ) C))
    (algebraMap (ULift.{u + 1} ℤ) R)] at e₂
  rw [hφ]
  exact e₁.trans <| (isSolid_restrictScalars_iff ((restrictScalars j).obj A)).trans <|
    (isSolid_restrictScalars_iff (A := ULift.{u + 1} ℤ) ((restrictScalars j).obj A)).symm.trans <|
      e₂.symm.trans (isSolid_restrictScalars_iff (A := ULift.{u + 1} ℤ) A)

/-- If the ring `R` is finitely generated as an abelian group, then a condensed `R`-module is
polynomially solid if and only if it is solid. -/
theorem isPolynomialSolid_iff_isSolid [Module.Finite ℤ R] (A : CondensedMod.{u} R) :
    A.IsPolynomialSolid ↔ A.IsSolid := by
  rw [isPolynomialSolid_iff]
  exact ⟨fun h ↦ (isSolid_restrictScalars_polynomial_iff
    (eval₂RingHom' ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) 0
      fun a ↦ Int.cast_commute a.down 0) A).1 (h _),
    fun h φ ↦ (isSolid_restrictScalars_polynomial_iff φ A).2 h⟩

end CondensedMod
