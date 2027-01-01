/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Etale
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tensor
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.FiniteEtale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.Zero
import TauCeti.Algebra.Lie.Ideal
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.RingTheory.Unramified.Diagonal

/-!
# Étale kernels, homomorphisms, and injective differentials

If the scheme-theoretic kernel of a morphism of affine groups over a field is of finite type, it is
étale exactly when the differential at the identity is injective. In particular this detects
whether the kernel of an isogeny has infinitesimal structure. Neither the source nor the target
is assumed smooth, and the ground field need not be perfect. If the source is connected and of
finite type, and the differential at the identity is injective, then the kernel is central
(`TauCeti.CommHopfAlgCat.isCentral_kernelHopfIdeal_of_derivationCompLieHom_injective`). If the
kernel is of finite type and geometrically connected, and the differential at the identity is
injective, then the kernel is trivial
(`CommHopfAlgCat.Hom.kernelHopfIdeal_eq_augmentation_of_dualCotangentMap_injective`).

A faithfully flat affine group homomorphism over any commutative base ring is étale
exactly when its scheme-theoretic kernel is étale. Thus, over a field, a faithfully flat
homomorphism with kernel of finite type is étale exactly when its differential is injective.
For formal unramifiedness flatness is not needed: over any commutative base ring, a homomorphism is
formally unramified exactly when its kernel is
(`CommHopfAlgCat.formallyUnramified_iff_algebraFormallyUnramified_quotient_kernelHopfIdeal`).

If the coordinate ring of the target group is étale over the base, the inclusion of the kernel is
étale (`CommHopfAlgCat.algebraEtale_quotient_kernelHopfIdeal_of_etale_source`).

The Lie algebra of the kernel is identified with the kernel of the differential by
`CommHopfAlgCat.kernelLieEquiv`. The zero-Lie-algebra criterion for étaleness then applies.
The morphism criterion uses `CommHopfAlgCat.kernelPairTensorEquiv` and Mathlib's
`Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat` to descend étaleness from the
source base change of the homomorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §14.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace CommHopfAlgCat

open TauCeti.CommHopfAlgCat

section CommRing

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- The scheme-theoretic kernel of an étale affine group homomorphism is étale
over the base. The ambient groups need not themselves be étale or smooth. -/
theorem algebraEtale_quotient_kernelHopfIdeal_of_etale {f : H ⟶ K}
    (hf : f.hom.toAlgHom.toRingHom.Etale) :
    Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  let := f.hom.toAlgHom.toAlgebra
  let := (Bialgebra.counitAlgHom R H).toAlgebra
  have : Algebra.Etale H K := hf
  have : Algebra.Etale R (K ⊗[H] R) :=
    Algebra.Etale.of_equiv ((Algebra.TensorProduct.comm H R K).restrictScalars R)
  exact Algebra.Etale.of_equiv
    ((quotientKernelHopfIdealAlgEquiv f).restrictScalars R).symm

/-- If the source `H` of `f : H ⟶ K` is étale over the base, the coordinate ring of the kernel is
étale over `K`. Here `Spec H` is the target of the homomorphism `Spec K → Spec H` of affine group
schemes. -/
theorem algebraEtale_quotient_kernelHopfIdeal_of_etale_source (f : H ⟶ K) [Algebra.Etale R H] :
    Algebra.Etale K (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  let := f.hom.toAlgHom.toAlgebra
  let := (Bialgebra.counitAlgHom R H).toAlgebra
  have : IsScalarTower R H R :=
    .of_algebraMap_eq fun r ↦ ((Bialgebra.counitAlgHom R H).commutes r).symm
  have : Algebra.Etale H R := .of_restrictScalars R H R
  exact .of_equiv (quotientKernelHopfIdealAlgEquiv f).symm

/-- A faithfully flat affine group homomorphism is étale exactly when its
scheme-theoretic kernel is étale over the base. Neither ambient group is required
to be smooth or of finite type. -/
theorem etale_iff_algebraEtale_quotient_kernelHopfIdeal (f : H ⟶ K)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    f.hom.toAlgHom.toRingHom.Etale ↔
      Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  refine ⟨algebraEtale_quotient_kernelHopfIdeal_of_etale, fun h ↦ ?_⟩
  let := f.hom.toAlgHom.toAlgebra
  have : Module.FaithfullyFlat H K := hf
  have : Algebra.Etale K (K ⊗[H] K) :=
    Algebra.Etale.of_equiv (kernelPairTensorEquiv f).symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat K

/-- An affine group homomorphism is formally unramified exactly when its scheme-theoretic kernel is
formally unramified over the base. The homomorphism need not be flat or of finite type. -/
theorem formallyUnramified_iff_algebraFormallyUnramified_quotient_kernelHopfIdeal (f : H ⟶ K) :
    f.hom.toAlgHom.toRingHom.FormallyUnramified ↔
      Algebra.FormallyUnramified R (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  let := f.hom.toAlgHom.toAlgebra
  constructor
  · intro (h : Algebra.FormallyUnramified H K)
    let := (Bialgebra.counitAlgHom R H).toAlgebra
    have : Algebra.FormallyUnramified R (K ⊗[H] R) :=
      .of_equiv ((Algebra.TensorProduct.comm H R K).restrictScalars R)
    exact .of_equiv ((quotientKernelHopfIdealAlgEquiv f).restrictScalars R).symm
  · intro h
    exact (TauCeti.Algebra.FormallyUnramified.iff_tensorProduct_self H K).2 <|
      .of_equiv (kernelPairTensorEquiv f).symm

end CommRing

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}

/-- The kernel of an affine group morphism over a field is étale exactly when its differential is
injective. Only the kernel is required to be of finite type. -/
theorem algebraEtale_quotient_kernelHopfIdeal_iff (f : H ⟶ K)
    [Algebra.FiniteType k (K ⧸ (kernelHopfIdeal f).toIdeal)] :
    Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal) ↔
      Function.Injective (derivationCompLieHom (B := k) f.hom) := by
  have := Module.Finite.equiv (kernelLieEquiv (B := k) f).toLinearEquiv
  rw [HopfAlgebra.algebraEtale_iff_finrank_lie_eq_zero, finrank_kernelLie]
  rw [← LieSubmodule.finrank_toSubmodule, Submodule.finrank_eq_zero,
    LieSubmodule.toSubmodule_eq_bot, LieHom.ker_eq_bot]

/-- If the scheme-theoretic kernel of an affine group morphism over a field is of finite type and
the differential is injective, then the kernel is finite. -/
theorem moduleFinite_quotient_kernelHopfIdeal_of_derivationCompLieHom_injective
    {f : H ⟶ K} [Algebra.FiniteType k (K ⧸ (kernelHopfIdeal f).toIdeal)]
    (hf : Function.Injective (derivationCompLieHom (B := k) f.hom)) :
    Module.Finite k (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  have : Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal) :=
    (algebraEtale_quotient_kernelHopfIdeal_iff f).mpr hf
  exact Algebra.FormallyUnramified.finite_of_free k _

/-- An affine group morphism from a connected finite-type source over a field with injective
differential has a central scheme-theoretic kernel. -/
theorem isCentral_kernelHopfIdeal_of_derivationCompLieHom_injective
    {H K : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k K]
    [ConnectedSpace (PrimeSpectrum K)] {f : H ⟶ K}
    (hf : Function.Injective (derivationCompLieHom (B := k) f.hom)) :
    (kernelHopfIdeal f).IsCentral := by
  have := moduleFinite_quotient_kernelHopfIdeal_of_derivationCompLieHom_injective hf
  have := (algebraEtale_quotient_kernelHopfIdeal_iff f).mpr hf
  have : IsReduced (K ⧸ (kernelHopfIdeal f).toIdeal) :=
    Algebra.FormallyUnramified.isReduced_of_field k _
  exact (isNormal_kernelHopfIdeal f).isCentral_of_finite_of_isReduced_of_connectedSpace

end TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.CommHopfAlgCat

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}

/-- If the kernel of a homomorphism of affine groups over a field is of finite type, then it is
étale exactly when the differential on cotangent duals is injective. -/
theorem algebraEtale_quotient_kernelHopfIdeal_iff_dualCotangentMap_injective
    (f : H ⟶ K) [Algebra.FiniteType k (K ⧸ (kernelHopfIdeal f).toIdeal)] :
    Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal) ↔
      Function.Injective (Derivation.dualCotangentMap f.hom) := by
  rw [f.hom.dualCotangentMap_injective_iff, ← funext (derivationCompLieHom_apply f.hom)]
  exact algebraEtale_quotient_kernelHopfIdeal_iff f

/-- **A connected kernel is trivial if the differential is injective.** Let `f` be a homomorphism
of affine groups over a field whose scheme-theoretic kernel is of finite type. If the kernel is
geometrically connected and the differential of `f` at the identity is injective, then the kernel
is trivial. -/
theorem kernelHopfIdeal_eq_augmentation_of_dualCotangentMap_injective
    (f : H ⟶ K) [Algebra.FiniteType k (K ⧸ (kernelHopfIdeal f).toIdeal)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient K (kernelHopfIdeal f)))
    (hinj : Function.Injective (Derivation.dualCotangentMap f.hom)) :
    kernelHopfIdeal f = HopfIdeal.augmentation k K := by
  rw [← HopfIdeal.lieSubalgebra_eq_bot_iff_of_geometricallyConnected _ hconn,
    lieSubalgebra_kernelHopfIdeal, LieIdeal.toLieSubalgebra_eq_bot_iff, LieHom.ker_eq_bot,
    ← algebraEtale_quotient_kernelHopfIdeal_iff]
  exact f.algebraEtale_quotient_kernelHopfIdeal_iff_dualCotangentMap_injective.mpr hinj

end CommHopfAlgCat.Hom

namespace CommHopfAlgCat

variable {k : Type u} [Field k] {H K : CommHopfAlgCat.{v} k}

/-- A faithfully flat affine group homomorphism over a field whose kernel is of finite type is
étale exactly when its differential at the identity is injective. Smoothness of
the source and target is not assumed. -/
theorem etale_iff_derivationCompLieHom_injective (f : H ⟶ K)
    [Algebra.FiniteType k (K ⧸ (TauCeti.CommHopfAlgCat.kernelHopfIdeal f).toIdeal)]
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    f.hom.toAlgHom.toRingHom.Etale ↔
      Function.Injective (TauCeti.derivationCompLieHom (B := k) f.hom) :=
  (etale_iff_algebraEtale_quotient_kernelHopfIdeal f hf).trans
    (TauCeti.CommHopfAlgCat.algebraEtale_quotient_kernelHopfIdeal_iff f)

end CommHopfAlgCat
