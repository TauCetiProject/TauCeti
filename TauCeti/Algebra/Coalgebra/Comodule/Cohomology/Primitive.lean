/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Restriction
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# First cohomology and primitive elements

For trivial scalar coefficients, the Hochschild differential in degree zero vanishes.
The degree-one cocycle condition on `1 ⊗ a` is exactly primitivity of `a`. Thus
`cohomologyOneEquivPrimitiveElements` identifies first cohomology with the primitive
submodule, naturally under restriction along bialgebra maps.

For an affine group scheme, `cohomologyOneEquivAdditiveCharacter` uses
`SymmetricAlgebra.bialgHomEquivPrimitive` to identify these classes with maps to
the additive group. Pullback composes their coordinate maps, so inflation along
an injective coordinate map is injective on first cohomology.

We take the triviality equation explicitly so the same equivalence applies to both
`Comodule.trivial` and its corestrictions.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

noncomputable section

universe u v

variable {R : Type (max u v)} {H K : Type v} [CommRing R]

section Primitive

variable [Semiring H] [Bialgebra R H] [Comodule R H R]
  (h : ∀ r : R, coact (R := R) (C := H) r = r ⊗ₜ[R] (1 : H))

include h in
/-- With trivial scalar coefficients, the tensor `1 ⊗ a` is a one-cocycle exactly
when its second factor is primitive. -/
theorem hochschildDifferential_one_tmul_eq_zero_iff (a : H) :
    hochschildDifferential R H R 1 (1 ⊗ₜ[R] a) = 0 ↔ Bialgebra.IsPrimitiveElem R a := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup R
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul, hochschildDifferential_one_apply,
    LinearMap.rTensor_tmul, h, cofreeCoact_tmul]
  rw [← (TensorProduct.assoc R R H H).injective.eq_iff,
    ← (TensorProduct.lid R (H ⊗[R] H)).injective.eq_iff]
  simp only [map_add, map_sub, TensorProduct.assoc_tmul, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_tmul, one_smul, map_zero]
  rw [sub_add_eq_add_sub, sub_eq_zero, eq_comm]

/-- A primitive element gives a degree-one class represented by its tensor with one. -/
private def primitiveClass : Coalgebra.skewPrimitive R (1 : H) 1 →ₗ[R] cohomology R H R 1 :=
  let c (a : Coalgebra.skewPrimitive R (1 : H) 1) :=
    cocyclesMk (R := R) (H := H) (M := R) (n := 1) (1 ⊗ₜ[R] (a : H))
      ((hochschildDifferential_one_tmul_eq_zero_iff h a).2 a.property)
  -- After applying iCycles, addition and scalar multiplication on degree-one
  -- cochains reduce to the corresponding operations on the tensor product.
  ((hochschildComplex R H R).homologyπ 1).hom.comp
    ({ toFun := c
       map_add' := by
         intro a b
         apply (hochschildComplex R H R).moduleCat_iCycles_injective 1
         simp [c, TensorProduct.tmul_add]
         rfl
       map_smul' := by
         intro r a
         apply (hochschildComplex R H R).moduleCat_iCycles_injective 1
         simp [c, TensorProduct.tmul_smul]
         rfl } : Coalgebra.skewPrimitive R (1 : H) 1 →ₗ[R] (hochschildComplex R H R).cycles 1)

private theorem primitiveClass_bijective : Function.Bijective (primitiveClass h) := by
  -- The inverse left unitor sends a to 1 ⊗ a, the representative used by primitiveClass.
  constructor
  · intro a b hab
    obtain ⟨r, hr⟩ := (homologyπ_cocyclesMk_eq_iff (R := R) (H := H) (M := R) (n := 0)
      (1 ⊗ₜ[R] (a : H)) (1 ⊗ₜ[R] (b : H))
      ((hochschildDifferential_one_tmul_eq_zero_iff h a).2 a.property)
      ((hochschildDifferential_one_tmul_eq_zero_iff h b).2 b.property)).mp hab
    rw [hochschildDifferential_zero_apply, h, sub_self, add_zero] at hr
    exact Subtype.ext ((TensorProduct.lid R H).symm.injective hr.symm)
  · intro z
    obtain ⟨x, hx, rfl⟩ := exists_homologyπ_cocyclesMk_eq z
    obtain ⟨a, rfl⟩ := (TensorProduct.lid R H).symm.surjective x
    exact ⟨⟨a, (hochschildDifferential_one_tmul_eq_zero_iff h a).1 hx⟩, rfl⟩

/-- First Hochschild cohomology with trivial scalar coefficients is the module of
primitive elements. -/
def cohomologyOneEquivPrimitiveElements :
    cohomology R H R 1 ≃ₗ[R] Coalgebra.skewPrimitive R (1 : H) 1 :=
  (LinearEquiv.ofBijective (primitiveClass h) (primitiveClass_bijective h)).symm

/-- A primitive element corresponds to the class of its tensor with one. -/
theorem cohomologyOneEquivPrimitiveElements_symm_apply
    (a : Coalgebra.skewPrimitive R (1 : H) 1) :
    (cohomologyOneEquivPrimitiveElements h).symm a =
      ((hochschildComplex R H R).homologyπ 1).hom
        (cocyclesMk (n := 1) (1 ⊗ₜ[R] (a : H))
          ((hochschildDifferential_one_tmul_eq_zero_iff h a).2 a.property)) :=
  (rfl)

/-- Extract the primitive element of a class by multiplying out the scalar factor
of any representative. -/
@[simp]
theorem coe_cohomologyOneEquivPrimitiveElements_homologyπ_cocyclesMk
    (x : R ⊗[R] H) (hx : hochschildDifferential R H R 1 x = 0) :
    (cohomologyOneEquivPrimitiveElements h
      (((hochschildComplex R H R).homologyπ 1).hom (cocyclesMk (n := 1) x hx)) : H) =
      TensorProduct.lid R H x := by
  obtain ⟨a, rfl⟩ := (TensorProduct.lid R H).symm.surjective x
  let p : Coalgebra.skewPrimitive R (1 : H) 1 :=
    ⟨a, (hochschildDifferential_one_tmul_eq_zero_iff h a).1 hx⟩
  rw [LinearEquiv.apply_symm_apply]
  have hp := (cohomologyOneEquivPrimitiveElements h).apply_symm_apply p
  rw [cohomologyOneEquivPrimitiveElements_symm_apply] at hp
  exact congrArg Subtype.val hp

end Primitive

section Restriction

variable [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K]

attribute [local instance] trivial

/-- Pullback in degree one sends each primitive element to its image. -/
@[simp]
theorem coe_cohomologyOneEquivPrimitiveElements_cohomologyRestrict (φ : H →ₐc[R] K)
    (z : cohomology R H R 1) :
    letI := Corestrict (M := R) φ.toCoalgHom
    (cohomologyOneEquivPrimitiveElements (R := R) (H := K) (by
      intro r
      rw [corestrict_coact, corestrictCoact_trivial, trivial_coact_apply])
      ((cohomologyRestrict R φ 1).hom z) : K) =
        φ (cohomologyOneEquivPrimitiveElements (trivial_coact_apply (C := H) (R := R)) z) := by
  let := Corestrict (M := R) φ.toCoalgHom
  obtain ⟨x, hx, rfl⟩ := exists_homologyπ_cocyclesMk_eq z
  rw [cohomologyRestrict_homologyπ_cocyclesMk,
    coe_cohomologyOneEquivPrimitiveElements_homologyπ_cocyclesMk,
    coe_cohomologyOneEquivPrimitiveElements_homologyπ_cocyclesMk]
  obtain ⟨a, rfl⟩ := (TensorProduct.lid R H).symm.surjective x
  simp [cochainsRestrict_succ, cochainsRestrict_zero]

/-- Inflation along an injective bialgebra map is injective on first cohomology
with trivial scalar coefficients. -/
theorem cohomologyRestrict_one_injective (φ : H →ₐc[R] K) (hφ : Function.Injective φ) :
    letI := Corestrict (M := R) φ.toCoalgHom
    Function.Injective (cohomologyRestrict R φ 1).hom := by
  intro x y he
  apply (cohomologyOneEquivPrimitiveElements (trivial_coact_apply (C := H) (R := R))).injective
  apply Subtype.ext
  apply hφ
  rw [← coe_cohomologyOneEquivPrimitiveElements_cohomologyRestrict,
    ← coe_cohomologyOneEquivPrimitiveElements_cohomologyRestrict, he]

end Restriction

section AdditiveCharacter

variable [CommSemiring H] [Bialgebra R H] [Comodule R H R]
  (h : ∀ r : R, coact (R := R) (C := H) r = r ⊗ₜ[R] (1 : H))

/-- For a commutative coordinate bialgebra, first cohomology classifies additive
characters, expressed contravariantly as maps from the coordinate ring of the additive
group. -/
def cohomologyOneEquivAdditiveCharacter :
    cohomology R H R 1 ≃ (SymmetricAlgebra R R →ₐc[R] H) :=
  (cohomologyOneEquivPrimitiveElements h).toEquiv.trans <|
    (LinearMap.ringLmapEquivSelf R R _).symm.toEquiv.trans
      SymmetricAlgebra.bialgHomEquivPrimitive.symm

/-- The character sends the coordinate to the primitive representing the class. -/
@[simp]
theorem cohomologyOneEquivAdditiveCharacter_apply_ι (z : cohomology R H R 1) (r : R) :
    cohomologyOneEquivAdditiveCharacter h z (SymmetricAlgebra.ι R R r) =
      r • (cohomologyOneEquivPrimitiveElements h z : H) := by
  simp [cohomologyOneEquivAdditiveCharacter]

/-- Recover the primitive of a character by evaluating on the coordinate. -/
@[simp]
theorem coe_cohomologyOneEquivPrimitiveElements_additiveCharacter_symm
    (f : SymmetricAlgebra R R →ₐc[R] H) :
    (cohomologyOneEquivPrimitiveElements h
      ((cohomologyOneEquivAdditiveCharacter h).symm f) : H) = f (SymmetricAlgebra.ι R R 1) := by
  simp [cohomologyOneEquivAdditiveCharacter]

end AdditiveCharacter

section Pullback

variable [CommSemiring H] [Bialgebra R H] [CommSemiring K] [Bialgebra R K]

attribute [local instance] trivial

/-- Pullback of a first cohomology class composes the coordinate map of its
additive character with the given bialgebra map. -/
@[simp]
theorem cohomologyOneEquivAdditiveCharacter_cohomologyRestrict (φ : H →ₐc[R] K)
    (z : cohomology R H R 1) :
    letI := Corestrict (M := R) φ.toCoalgHom
    cohomologyOneEquivAdditiveCharacter (R := R) (H := K) (by
      intro r
      rw [corestrict_coact, corestrictCoact_trivial, trivial_coact_apply])
      ((cohomologyRestrict R φ 1).hom z) =
        φ.comp (cohomologyOneEquivAdditiveCharacter (trivial_coact_apply (C := H)) z) := by
  apply SymmetricAlgebra.bialgHomEquivPrimitive.injective
  ext
  simp

end Pullback

end

end TauCeti.Comodule.Cohomology
