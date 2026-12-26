/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Primitive
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Kaehler
import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Augmentation
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne
import TauCeti.RingTheory.Kaehler.Transcendental

/-!
# Homomorphisms to the additive group given by primitive elements

A primitive element `f` of the coordinate algebra of an affine group `N` is a homomorphism
`f : N → 𝔾ₐ`. Let `N` be integral, over a field, and let `f ≠ 0`. Then `f` is transcendental, so the
homomorphism is dominant. If `N` is of finite type and the ground field is algebraically closed, it
is surjective on rational points. If `N` is smooth and the differential of `f` at the identity is
nonzero, then the kernel of `f` is smooth. In characteristic zero the differential of `f` at the
identity is always nonzero.

## Main declarations

* `TauCeti.AdditiveGroup.ofPrimitiveElem`: the coordinate map `Sym k → H` of the homomorphism to
  `𝔾ₐ` given by a primitive element.
* `TauCeti.AdditiveGroup.eq_ofPrimitiveElem_iff`: it is the only bialgebra map sending the
  coordinate of `𝔾ₐ` to that element.
* `TauCeti.AdditiveGroup.gaPointsMulEquiv_mapDomain_ofPrimitiveElem`: on points, the homomorphism is
  `x ↦ x(f)`.
* `TauCeti.AdditiveGroup.kernelHopfIdeal_ofPrimitiveElem`: the kernel of this homomorphism.
* `Bialgebra.IsPrimitiveElem.transcendental`: a nonzero primitive element is transcendental.
* `Bialgebra.IsPrimitiveElem.exists_ofConv_eq`: it takes every value of the ground field on points.
* `Bialgebra.IsPrimitiveElem.cotangentMap_ne_zero`: in characteristic zero, a nonzero primitive
  element has nonzero differential.
* `Bialgebra.IsPrimitiveElem.smooth_quotient_ofPrimitive`: the kernel of a primitive element with
  nonzero differential is smooth.
-/

public section

open CategoryTheory WithConv SymmetricAlgebra

universe u

namespace TauCeti.AdditiveGroup

section CommSemiring

variable {R : Type*} [CommSemiring R] {A : Type*} [CommSemiring A] [Bialgebra R A]

/-- The coordinate map of the homomorphism to `𝔾ₐ` given by a primitive element. -/
noncomputable def ofPrimitiveElem {f : A} (hf : Bialgebra.IsPrimitiveElem R f) :
    SymmetricAlgebra R R →ₐc[R] A :=
  liftBialgHom (LinearMap.toSpanSingleton R A f) fun m ↦
    ⟨by simp [hf.counit_eq_zero], by simp [hf.comul_eq_tmul_add_tmul, TensorProduct.smul_tmul']⟩

/-- `ofPrimitiveElem hf` sends the multiple by `r` of the coordinate of `𝔾ₐ` to `r • f`. -/
@[simp]
theorem ofPrimitiveElem_ι {f : A} (hf : Bialgebra.IsPrimitiveElem R f) (r : R) :
    ofPrimitiveElem hf (ι R R r) = r • f := by
  simp [ofPrimitiveElem]

/-- `ofPrimitiveElem hf` sends the coordinate of `𝔾ₐ` to `f`. -/
theorem ofPrimitiveElem_ι_one {f : A} (hf : Bialgebra.IsPrimitiveElem R f) :
    ofPrimitiveElem hf (ι R R 1) = f := by
  rw [ofPrimitiveElem_ι, one_smul]

/-- `ofPrimitiveElem hf` is the only bialgebra map sending the coordinate of `𝔾ₐ` to `f`. -/
theorem eq_ofPrimitiveElem_iff {f : A} (hf : Bialgebra.IsPrimitiveElem R f)
    {φ : SymmetricAlgebra R R →ₐc[R] A} : φ = ofPrimitiveElem hf ↔ φ (ι R R 1) = f := by
  refine ⟨fun h ↦ by rw [h, ofPrimitiveElem_ι_one], fun h ↦ ?_⟩
  apply BialgHom.coe_toAlgHom_injective
  ext
  simp [h]

/-- The homomorphism `N → 𝔾ₐ` given by a primitive element `f` sends a point `x` of `N` to the value
of `f` at `x`. -/
theorem gaPointsMulEquiv_mapDomain_ofPrimitiveElem {f : A} (hf : Bialgebra.IsPrimitiveElem R f)
    {B : Type*} [CommSemiring B] [Algebra R B] (x : WithConv (A →ₐ[R] B)) :
    gaPointsMulEquiv (BialgHom.mapDomain (ofPrimitiveElem hf) x) =
      Multiplicative.ofAdd (x.ofConv f) := by
  rw [← ofAdd_ofConv_ι_one, BialgHom.mapDomain_apply_apply, ofPrimitiveElem_ι_one]

end CommSemiring

/-- The kernel of the homomorphism to `𝔾ₐ` given by a primitive element is cut out by that
element. -/
@[simp]
theorem kernelHopfIdeal_ofPrimitiveElem {R H : Type u} [CommRing R] [CommRing H]
    [HopfAlgebra R H] {f : H} (hf : Bialgebra.IsPrimitiveElem R f) :
    CommHopfAlgCat.kernelHopfIdeal (_root_.CommHopfAlgCat.ofHom (ofPrimitiveElem hf)) =
      HopfIdeal.ofPrimitive hf := by
  suffices h : (CommHopfAlgCat.kernelHopfIdeal
      (_root_.CommHopfAlgCat.ofHom (ofPrimitiveElem hf))).toIdeal =
      (HopfIdeal.ofPrimitive hf).toIdeal from
    le_antisymm (HopfIdeal.toIdeal_le_toIdeal.mp h.le) (HopfIdeal.toIdeal_le_toIdeal.mp h.ge)
  rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal]
  rw [_root_.CommHopfAlgCat.hom_ofHom,
    SymmetricAlgebra.augmentation_toIdeal_eq_span_singleton_ι_one, Ideal.map_span,
    Set.image_singleton, HopfIdeal.ofPrimitive_toIdeal, RingHom.coe_coe, ofPrimitiveElem_ι_one]

/-- The homomorphism to `𝔾ₐ` given by a transcendental primitive element is schematically
dominant. -/
theorem ofPrimitiveElem_injective {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Bialgebra R A]
    {f : A} (hf : Bialgebra.IsPrimitiveElem R f) (ht : Transcendental R f) :
    Function.Injective (ofPrimitiveElem hf) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have h := aeval_equivPolynomial (ofPrimitiveElem hf : SymmetricAlgebra R R →ₐ[R] A) x
  rw [BialgHom.coe_toAlgHom, ofPrimitiveElem_ι_one, hx] at h
  exact (map_eq_zero_iff _ equivPolynomial.injective).mp (transcendental_iff.mp ht _ h)

end TauCeti.AdditiveGroup

namespace Bialgebra.IsPrimitiveElem

open TauCeti TauCeti.AdditiveGroup

section Field

variable {k : Type*} [Field k]

/-- **Nonzero primitive elements are transcendental**: an integral affine group over a field has no
nontrivial homomorphism to `𝔾ₐ` with finite image. -/
theorem transcendental {A : Type*} [CommRing A] [IsDomain A] [Bialgebra k A] {f : A}
    (hf : IsPrimitiveElem k f) (h0 : f ≠ 0) : Transcendental k f := fun hint ↦ by
  -- The counit sends `f` to `0`, so `0` is a root of the minimal polynomial of `f`.
  refine h0 ((minpoly.coeff_zero_eq_zero hint.isIntegral).mp ?_)
  have h := congrArg (Bialgebra.counitAlgHom k A) (minpoly.aeval k f)
  rwa [← Polynomial.aeval_algHom_apply, Bialgebra.counitAlgHom_apply, hf.counit_eq_zero, map_zero,
    ← Polynomial.coeff_zero_eq_aeval_zero] at h

/-- In characteristic zero, a nonzero homomorphism from an integral affine group to `𝔾ₐ` has nonzero
differential at the identity: a function with zero differential is algebraic over the ground
field. -/
theorem cotangentMap_ne_zero [CharZero k] {A : Type*} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    {f : A} (hf : IsPrimitiveElem k f) (h0 : f ≠ 0) :
    TauCeti.Bialgebra.cotangentMap k A f ≠ 0 := fun h ↦ by
  have hF : KaehlerDifferential.D k (FractionRing A) (algebraMap A _ f) = 0 := by
    rw [← KaehlerDifferential.map_D k k A (FractionRing A),
      (TauCeti.HopfAlgebra.D_eq_zero_iff_cotangentMap_eq_zero_of_isPrimitiveElem hf).mpr h,
      map_zero]
  exact (hf.transcendental h0) ((isAlgebraic_algebraMap_iff
    (IsFractionRing.injective A (FractionRing A))).mp (D_eq_zero_iff_isAlgebraic.mp hF))

end Field

variable {k : Type u} [Field k]
  {H : Type u} [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- A nonzero homomorphism to `𝔾ₐ` from an integral affine group of finite type over an
algebraically closed field is surjective on points. -/
theorem exists_ofConv_eq [IsAlgClosed k] {f : H} (hf : IsPrimitiveElem k f) (h0 : f ≠ 0) (c : k) :
    ∃ y : WithConv (H →ₐ[k] k), y.ofConv f = c := by
  have : Algebra.FiniteType k (_root_.CommHopfAlgCat.of k (SymmetricAlgebra k k)) :=
    SymmetricAlgebra.instFiniteType k k
  obtain ⟨y, hy⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective k
    (_root_.CommHopfAlgCat.ofHom (ofPrimitiveElem hf))
    (ofPrimitiveElem_injective hf (hf.transcendental h0))
    (gaPointsMulEquiv.symm (.ofAdd c))
  refine ⟨y, Multiplicative.ofAdd.injective ?_⟩
  rw [← gaPointsMulEquiv_mapDomain_ofPrimitiveElem hf, ← MulEquiv.eq_symm_apply]
  exact hy

/-- **Separable additive characters have smooth kernel.** The kernel of a homomorphism from a
smooth integral affine group over a field to `𝔾ₐ` with nonzero differential at the identity is
smooth. -/
theorem smooth_quotient_ofPrimitive [Algebra.Smooth k H] {f : H} (hf : IsPrimitiveElem k f)
    (h0 : TauCeti.Bialgebra.cotangentMap k H f ≠ 0) :
    Algebra.Smooth k (H ⧸ (HopfIdeal.ofPrimitive hf).toIdeal) := by
  have hf0 : f ≠ 0 := by rintro rfl; exact h0 (map_zero _)
  have : Algebra.FiniteType k (_root_.CommHopfAlgCat.of k (SymmetricAlgebra k k)) :=
    SymmetricAlgebra.instFiniteType k k
  have : Algebra.Smooth k (_root_.CommHopfAlgCat.of k (SymmetricAlgebra k k)) :=
    (smoothUnipotentCommHopfAlgProperty_iff k _).mp
      (smoothUnipotentCommHopfAlgProperty_coordinateHopfAlgebra k) |>.1
  rw [← kernelHopfIdeal_ofPrimitiveElem]
  refine (CommHopfAlgCat.algebraSmooth_quotient_kernelHopfIdeal_iff_surjective_derivationCompLieHom
    (_root_.CommHopfAlgCat.ofHom (ofPrimitiveElem hf))
    (ofPrimitiveElem_injective hf (hf.transcendental hf0))).mpr fun d ↦ ?_
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k h0
  refine ⟨gaTangentLinearEquiv (R := k) (B := k) d •
    Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) φ, ?_⟩
  apply (gaTangentLinearEquiv (R := k) (B := k)).injective
  have h1 : gaTangentLinearEquiv (R := k) (B := k) (derivationCompLieHom (B := k)
      (ofPrimitiveElem hf) (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) φ)) = 1 := by
    rw [gaTangentLinearEquiv_apply, derivationCompLieHom_apply,
      algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, ofPrimitiveElem_ι_one,
      Derivation.algEquivSelf_cotangentLinearEquiv_apply, hφ]
  rw [_root_.CommHopfAlgCat.hom_ofHom, map_smul, map_smul, h1, smul_eq_mul, mul_one]

end Bialgebra.IsPrimitiveElem
