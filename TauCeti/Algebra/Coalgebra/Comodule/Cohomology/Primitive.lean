/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Restriction
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero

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

/-- First Hochschild cohomology with trivial scalar coefficients is the module of
primitive elements. -/
def cohomologyOneEquivPrimitiveElements :
    cohomology R H R 1 ≃ₗ[R] Coalgebra.skewPrimitive R (1 : H) 1 := by
  letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup R
  -- In degrees zero and one the cochains reduce to R and R ⊗[R] H.
  refine (hochschildComplex R H R).homologyEquivOfIncomingDEqZero
    (i := 0) (j := 1) (k := 2) (by simp) (by simp) (TensorProduct.lid R H) ?_ ?_
  · rw [hochschildComplex_d R H R 0]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change hochschildDifferential R H R 0 r = 0
    rw [hochschildDifferential_zero_apply, h, sub_self]
  · ext a
    rw [hochschildComplex_d R H R 1]
    refine (Submodule.mem_map_equiv (e := TensorProduct.lid R H) _).trans ?_
    exact hochschildDifferential_one_tmul_eq_zero_iff h a

/-- Extract the primitive element of a class by multiplying out the scalar factor
of any representative. -/
@[simp]
theorem coe_cohomologyOneEquivPrimitiveElements_homologyπ_cocyclesMk
    (x : R ⊗[R] H) (hx : hochschildDifferential R H R 1 x = 0) :
    (cohomologyOneEquivPrimitiveElements h
      (((hochschildComplex R H R).homologyπ 1).hom (cocyclesMk (n := 1) x hx)) : H) =
      TensorProduct.lid R H x := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup R
  -- Reduce degree-one cochains to the tensor product and concrete morphisms to their maps.
  unfold cohomologyOneEquivPrimitiveElements
  erw [HomologicalComplex.coe_homologyEquivOfIncomingDEqZero_homologyπ]
  rw [iCycles_cocyclesMk]
  rfl

/-- A primitive element corresponds to the class of its tensor with one. -/
theorem cohomologyOneEquivPrimitiveElements_symm_apply
    (a : Coalgebra.skewPrimitive R (1 : H) 1) :
    (cohomologyOneEquivPrimitiveElements h).symm a =
      ((hochschildComplex R H R).homologyπ 1).hom
        (cocyclesMk (n := 1) (1 ⊗ₜ[R] (a : H))
          ((hochschildDifferential_one_tmul_eq_zero_iff h a).2 a.property)) := by
  apply (cohomologyOneEquivPrimitiveElements h).symm_apply_eq.mpr
  apply Subtype.ext
  simp

end Primitive

section Restriction

variable [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K] [Comodule R H R]

/-- Pullback in degree one sends each primitive element to its image. -/
theorem _root_.BialgHom.coe_cohomologyOneEquivPrimitiveElements_cohomologyRestrict
    (φ : H →ₐc[R] K)
    (h : ∀ r : R, coact (R := R) (C := H) r = r ⊗ₜ[R] (1 : H))
    (z : cohomology R H R 1) :
    letI := Corestrict (M := R) φ.toCoalgHom
    (cohomologyOneEquivPrimitiveElements (R := R) (H := K) (by
      intro r
      rw [corestrict_coact_apply φ.toCoalgHom, h, TensorProduct.map_tmul]
      exact congrArg (TensorProduct.tmul R r) (map_one φ))
      ((cohomologyRestrict R φ 1).hom z) : K) =
        φ (cohomologyOneEquivPrimitiveElements h z) := by
  let := Corestrict (M := R) φ.toCoalgHom
  obtain ⟨x, hx, rfl⟩ := exists_homologyπ_cocyclesMk_eq z
  rw [cohomologyRestrict_homologyπ_cocyclesMk,
    coe_cohomologyOneEquivPrimitiveElements_homologyπ_cocyclesMk,
    coe_cohomologyOneEquivPrimitiveElements_homologyπ_cocyclesMk]
  obtain ⟨a, rfl⟩ := (TensorProduct.lid R H).symm.surjective x
  simp [cochainsRestrict_succ, cochainsRestrict_zero]

/-- Inflation along an injective bialgebra map is injective on first cohomology
with trivial scalar coefficients. -/
theorem _root_.BialgHom.cohomologyRestrict_one_injective (φ : H →ₐc[R] K)
    (h : ∀ r : R, coact (R := R) (C := H) r = r ⊗ₜ[R] (1 : H))
    (hφ : Function.Injective φ) :
    letI := Corestrict (M := R) φ.toCoalgHom
    Function.Injective (cohomologyRestrict R φ 1).hom := by
  intro x y he
  apply (cohomologyOneEquivPrimitiveElements h).injective
  apply Subtype.ext
  apply hφ
  rw [← φ.coe_cohomologyOneEquivPrimitiveElements_cohomologyRestrict h,
    ← φ.coe_cohomologyOneEquivPrimitiveElements_cohomologyRestrict h, he]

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

variable [CommSemiring H] [Bialgebra R H] [CommSemiring K] [Bialgebra R K] [Comodule R H R]

/-- Pullback of a first cohomology class composes the coordinate map of its
additive character with the given bialgebra map. -/
theorem _root_.BialgHom.cohomologyOneEquivAdditiveCharacter_cohomologyRestrict
    (φ : H →ₐc[R] K)
    (h : ∀ r : R, coact (R := R) (C := H) r = r ⊗ₜ[R] (1 : H))
    (z : cohomology R H R 1) :
    letI := Corestrict (M := R) φ.toCoalgHom
    cohomologyOneEquivAdditiveCharacter (R := R) (H := K) (by
      intro r
      rw [corestrict_coact_apply φ.toCoalgHom, h, TensorProduct.map_tmul]
      exact congrArg (TensorProduct.tmul R r) (map_one φ))
      ((cohomologyRestrict R φ 1).hom z) =
        φ.comp (cohomologyOneEquivAdditiveCharacter h z) := by
  apply SymmetricAlgebra.bialgHomEquivPrimitive.injective
  ext
  simp [φ.coe_cohomologyOneEquivPrimitiveElements_cohomologyRestrict h]

end Pullback

end

end TauCeti.Comodule.Cohomology
