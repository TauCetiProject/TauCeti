/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Primitive
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Dimension
import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Augmentation
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType

/-!
# Homomorphisms to the additive group given by primitive elements

A primitive element `f` of the coordinate algebra of an affine group `N` is a homomorphism
`f : N → 𝔾ₐ`. Let `N` be integral and of finite type over an algebraically closed field, and let
`f ≠ 0`. Then `f` is transcendental, so the homomorphism is dominant and hence surjective on points.
If `N` is smooth and the differential of `f` at the identity is nonzero, then the kernel of `f` is
smooth.

## Main declarations

* `TauCeti.AdditiveGroup.ofPrimitiveElem`: the coordinate map `Sym k → H` of the homomorphism to
  `𝔾ₐ` given by a primitive element.
* `TauCeti.AdditiveGroup.kernelHopfIdeal_ofPrimitiveElem`: the kernel of this homomorphism.
* `Bialgebra.IsPrimitiveElem.transcendental`: a nonzero primitive element is transcendental.
* `Bialgebra.IsPrimitiveElem.exists_ofConv_eq`: it takes every value of the ground field on points.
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

/-- `ofPrimitiveElem hf` sends the coordinate of `𝔾ₐ` to `f`. -/
@[simp]
theorem ofPrimitiveElem_ι_one {f : A} (hf : Bialgebra.IsPrimitiveElem R f) :
    ofPrimitiveElem hf (ι R R 1) = f := by
  simp [ofPrimitiveElem]

end CommSemiring

/-- The kernel of the homomorphism to `𝔾ₐ` given by a primitive element is cut out by that
element. -/
theorem kernelHopfIdeal_ofPrimitiveElem {R H : Type u} [CommRing R] [CommRing H]
    [HopfAlgebra R H] {f : H} (hf : Bialgebra.IsPrimitiveElem R f) :
    CommHopfAlgCat.kernelHopfIdeal (_root_.CommHopfAlgCat.ofHom (ofPrimitiveElem hf)) =
      HopfIdeal.ofPrimitive hf := by
  suffices h : (CommHopfAlgCat.kernelHopfIdeal
      (_root_.CommHopfAlgCat.ofHom (ofPrimitiveElem hf))).toIdeal =
      (HopfIdeal.ofPrimitive hf).toIdeal from
    le_antisymm (HopfIdeal.toIdeal_le_toIdeal.mp h.le) (HopfIdeal.toIdeal_le_toIdeal.mp h.ge)
  rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal]
  refine (congrArg (Ideal.map _)
    (SymmetricAlgebra.augmentation_toIdeal_eq_span_singleton_ι_one R)).trans ?_
  rw [Ideal.map_span, Set.image_singleton, HopfIdeal.ofPrimitive_toIdeal]
  exact congrArg (fun x ↦ Ideal.span {x}) (ofPrimitiveElem_ι_one hf)

/-- The homomorphism to `𝔾ₐ` given by a transcendental primitive element is schematically
dominant. -/
theorem ofPrimitiveElem_injective {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Bialgebra R A]
    {f : A} (hf : Bialgebra.IsPrimitiveElem R f) (ht : Transcendental R f) :
    Function.Injective (ofPrimitiveElem hf) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  let p : SymmetricAlgebra R R →ₐ[R] Polynomial R := lift (LinearMap.toSpanSingleton R _ .X)
  have h1 : (Polynomial.aeval f).comp p = (ofPrimitiveElem hf : SymmetricAlgebra R R →ₐ[R] A) := by
    ext
    simp [p]
  have h2 : (Polynomial.aeval (ι R R 1)).comp p = AlgHom.id R _ := by
    ext
    simp [p]
  have hp : p x = 0 := transcendental_iff.mp ht _ ((DFunLike.congr_fun h1 x).trans hx)
  have := DFunLike.congr_fun h2 x
  rw [AlgHom.comp_apply, hp, map_zero] at this
  exact this.symm

end TauCeti.AdditiveGroup

namespace Bialgebra.IsPrimitiveElem

open TauCeti TauCeti.AdditiveGroup

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Nonzero primitive elements are transcendental**, over an algebraically closed field: an
integral affine group has no nontrivial homomorphism to `𝔾ₐ` with finite image. -/
theorem transcendental {A : Type*} [CommRing A] [IsDomain A] [Bialgebra k A] {f : A}
    (hf : IsPrimitiveElem k f) (h0 : f ≠ 0) : Transcendental k f := fun hint ↦ by
  have : Algebra.IsIntegral k (Algebra.adjoin k {f}) :=
    Algebra.IsIntegral.adjoin fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      exact hint.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := Algebra.adjoin k {f})).surjective ⟨f, Algebra.self_mem_adjoin_singleton k f⟩
  have hc : algebraMap k A c = f := congrArg Subtype.val hc
  have := hf.counit_eq_zero
  rw [← hc, Bialgebra.counit_algebraMap] at this
  exact h0 (by rw [← hc, this, map_zero])

variable {H : Type u} [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- A nonzero homomorphism to `𝔾ₐ` from an integral affine group of finite type over an
algebraically closed field is surjective on points. -/
theorem exists_ofConv_eq {f : H} (hf : IsPrimitiveElem k f) (h0 : f ≠ 0) (c : k) :
    ∃ y : WithConv (H →ₐ[k] k), y.ofConv f = c := by
  have : Algebra.FiniteType k (_root_.CommHopfAlgCat.of k (SymmetricAlgebra k k)) :=
    SymmetricAlgebra.instFiniteType k k
  obtain ⟨y, hy⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective k
    (_root_.CommHopfAlgCat.ofHom (ofPrimitiveElem hf))
    (ofPrimitiveElem_injective hf (hf.transcendental h0))
    (toConv (lift (LinearMap.toSpanSingleton k k c)))
  refine ⟨y, ?_⟩
  have := congr(($hy).ofConv (ι k k 1))
  rw [BialgHom.mapDomain_apply_apply] at this
  simpa using this

/-- **Separable additive characters have smooth kernel.** Over an algebraically closed field, the
kernel of a homomorphism from a smooth connected affine group to `𝔾ₐ` with nonzero differential at
the identity is smooth. -/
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
  refine (congrArg _ ((derivationCompLieHom (B := k) (ofPrimitiveElem hf)).map_smul _ _)).trans ?_
  refine (map_smul _ _ _).trans ?_
  exact (congrArg _ h1).trans (mul_one _)

end Bialgebra.IsPrimitiveElem
