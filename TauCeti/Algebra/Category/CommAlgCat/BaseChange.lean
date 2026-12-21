/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Base change of commutative algebras

Extension of scalars sends a commutative `R`-algebra `A` to `S ⊗[R] A`. It is left adjoint
to restriction of scalars, and therefore preserves colimits. In particular, a filtered
presentation of an algebra base changes to a filtered presentation over the new base.

Tensoring with a fixed coefficient algebra gives coefficient maps and transports its
automorphisms to coefficient shifts.

The adjunction packages Mathlib's `Algebra.TensorProduct.liftEquivRight`, with the forward
map given by restriction to `1 ⊗ a` and the inverse by `s ⊗ a ↦ s • f(a)`.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w

section TensorCoefficients

variable {k : Type u} {K : Type v} [CommRing k] [Semiring K] [Algebra k K]

local notation "includeRight(" A₀ ")" =>
  Algebra.TensorProduct.includeRightRingHom (R := k) (A := A₀) (B := K)

namespace CommAlgCat.Hom

variable (K) in
/-- The induced ring homomorphism `f ⊗ id_K : R ⊗[k] K →+* S ⊗[k] K`. -/
def coeffMap {R S : CommAlgCat.{w} k} (f : R ⟶ S) : R ⊗[k] K →+* S ⊗[k] K :=
  (Algebra.TensorProduct.rTensor K f.hom).toRingHom

/-- The coefficient map applies the homomorphism to the left tensor factor. -/
@[simp] theorem coeffMap_tmul {R S : CommAlgCat.{w} k} (f : R ⟶ S) (r : R) (x : K) :
    coeffMap K f (r ⊗ₜ[k] x) = f.hom r ⊗ₜ[k] x := (rfl)

variable (K) in
/-- The coefficient map commutes with the right tensor inclusions. -/
@[simp] theorem coeffMap_comp_includeRightRingHom {R S : CommAlgCat.{w} k} (f : R ⟶ S) :
    (coeffMap K f).comp (includeRight(R)) = includeRight(S) :=
  congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeRight f.hom (AlgHom.id k K))

variable (K) in
/-- Coefficient maps respect composition of algebra homomorphisms. -/
theorem coeffMap_comp {R S T : CommAlgCat.{w} k} (f : R ⟶ S) (g : S ⟶ T) :
    coeffMap K (f ≫ g) = (coeffMap K g).comp (coeffMap K f) :=
  congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.map_comp g.hom f.hom (AlgHom.id k K) (AlgHom.id k K))

variable (K) in
/-- The identity on the coefficient algebra induces the identity on the tensor product. -/
@[simp] theorem coeffMap_id (R : CommAlgCat.{w} k) :
    CommAlgCat.Hom.coeffMap K (𝟙 R) = RingHom.id (R ⊗[k] K) :=
  congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_id (R := k) (A := R) (B := K))

end CommAlgCat.Hom

namespace AlgEquiv

/-- The coefficient-ring shift `id_R ⊗ σ` on `R ⊗[k] K`. -/
def coeffShift (σ : K ≃ₐ[k] K) (R : Type w) [Semiring R] [Algebra k R] : R ⊗[k] K ≃+* R ⊗[k] K :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R) σ).toRingEquiv

/-- The coefficient shift acts on the right tensor factor. -/
@[simp] theorem coeffShift_tmul (σ : K ≃ₐ[k] K) (R : Type w) [Semiring R] [Algebra k R]
    (r : R) (x : K) : coeffShift σ R (r ⊗ₜ[k] x) = r ⊗ₜ[k] σ x := (rfl)

/-- The right tensor inclusion intertwines `σ` with `coeffShift σ R`. -/
theorem includeRightRingHom_comp_eq_coeffShift_comp (σ : K ≃ₐ[k] K) (R : Type w)
    [Semiring R] [Algebra k R] :
    (includeRight(R)).comp σ.toRingEquiv.toRingHom =
      (coeffShift σ R).toRingHom.comp (includeRight(R)) := by
  ext x
  simp only [RingHom.comp_apply, Algebra.TensorProduct.includeRightRingHom_apply]
  exact (coeffShift_tmul σ R 1 x).symm

end AlgEquiv

namespace CommAlgCat.Hom

variable (K) in
/-- `coeffMap K f` intertwines the coefficient-ring shifts. -/
theorem coeffMap_comp_coeffShift
    {R S : CommAlgCat.{w} k} (f : R ⟶ S) (σ : K ≃ₐ[k] K) :
    (coeffMap K f).comp (σ.coeffShift R).toRingHom =
      (σ.coeffShift S).toRingHom.comp (coeffMap K f) := by
  apply Algebra.TensorProduct.ringHom_ext <;>
    ext x <;>
    simp [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      Algebra.TensorProduct.includeRight_apply]

end CommAlgCat.Hom

end TensorCoefficients

namespace CommAlgCat

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- Extension of scalars for commutative algebras, with scalar ring `S`. -/
noncomputable abbrev extendScalars : CommAlgCat.{w} R ⥤ CommAlgCat.{max v w} S where
  obj A := of S (S ⊗[R] A)
  map f := ofHom (Algebra.TensorProduct.map (AlgHom.id S S) f.hom)
  map_id A := by ext; simp
  map_comp f g := by ext; simp

/-- The algebra underlying extension of scalars is the tensor product. -/
lemma extendScalars_obj (A : CommAlgCat.{w} R) :
    (extendScalars R S).obj A = of S (S ⊗[R] A) :=
  (rfl)

/-- The morphism part of base change tensors a morphism with the identity on `S`. -/
lemma extendScalars_map_hom {A A' : CommAlgCat.{w} R} (f : A ⟶ A') :
    ((extendScalars R S).map f).hom = Algebra.TensorProduct.map (AlgHom.id S S) f.hom :=
  (rfl)

/-- As a map of rings, the base change of `f` along `R → S` is the `R`-algebra map
`S ⊗[R] A → S ⊗[R] A'` tensoring `f` with the identity on `S`. -/
lemma forget₂_commRingCat_map_extendScalars_map {A A' : CommAlgCat.{w} R} (f : A ⟶ A') :
    (forget₂ (CommAlgCat.{max v w} S) CommRingCat.{max v w}).map ((extendScalars R S).map f) =
      CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R S) f.hom).toRingHom := by
  rw [forget₂_commRingCat_map, extendScalars_map_hom]
  ext <;> simp

/-- The Hom equivalence for extension and restriction of scalars. -/
noncomputable def extendScalarsHomEquiv (A : CommAlgCat.{max v w} R)
    (B : CommAlgCat.{max v w} S) :
    ((extendScalars R S).obj A ⟶ B) ≃
      (A ⟶ (restrictScalars (algebraMap R S)).obj B) := by
  letI : Algebra R B := Algebra.compHom B (algebraMap R S)
  letI : IsScalarTower R S B := .of_algebraMap_eq' rfl
  exact (ConcreteCategory.homEquiv (C := CommAlgCat S)
    (X := (extendScalars R S).obj A) (Y := B)).trans
    ((Algebra.TensorProduct.liftEquivRight R S A B).symm.trans
      (ConcreteCategory.homEquiv (C := CommAlgCat R)
        (X := A) (Y := (restrictScalars (algebraMap R S)).obj B)).symm)

/-- The adjunction's forward map is evaluation on the second tensor factor. -/
@[simp]
lemma extendScalarsHomEquiv_apply (A : CommAlgCat.{max v w} R)
    (B : CommAlgCat.{max v w} S) (f : (extendScalars R S).obj A ⟶ B) (a : A) :
    (extendScalarsHomEquiv R S A B f).hom a = f.hom (1 ⊗ₜ[R] a) :=
  (rfl)

/-- The adjunction's inverse extends a map by `S`-linearity. -/
@[simp]
lemma extendScalarsHomEquiv_symm_tmul (A : CommAlgCat.{max v w} R)
    (B : CommAlgCat.{max v w} S)
    (f : A ⟶ (restrictScalars (algebraMap R S)).obj B) (s : S) (a : A) :
    ((extendScalarsHomEquiv R S A B).symm f).hom (s ⊗ₜ[R] a) = s • f.hom a := by
  simp [extendScalarsHomEquiv, ConcreteCategory.homEquiv,
    Algebra.TensorProduct.liftEquivRight, Algebra.smul_def]

/-- Tensor-product base change is left adjoint to restriction of scalars. -/
noncomputable def extendRestrictScalarsAdj :
    extendScalars.{u, v, max v w} R S ⊣ restrictScalars (algebraMap R S) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := extendScalarsHomEquiv R S
      homEquiv_naturality_left_symm := by
        intro A A' B f g
        apply (extendScalarsHomEquiv R S A B).injective
        ext a
        simp [extendScalarsHomEquiv_apply R S A B,
          extendScalarsHomEquiv_symm_tmul R S A' B, Algebra.TensorProduct.map_tmul]
      homEquiv_naturality_right := by
        intro A B B' f g
        ext a
        rfl }

/-- The adjunction uses the tensor-product Hom equivalence. -/
@[simp]
lemma extendRestrictScalarsAdj_homEquiv (A : CommAlgCat.{max v w} R)
    (B : CommAlgCat.{max v w} S) :
    (extendRestrictScalarsAdj R S).homEquiv A B = extendScalarsHomEquiv R S A B := by
  simp [extendRestrictScalarsAdj]

/-- Base change is a left adjoint, so the general adjunction API makes it preserve colimits. -/
noncomputable instance extendScalars_isLeftAdjoint :
    (extendScalars.{u, v, max v w} R S).IsLeftAdjoint :=
  (extendRestrictScalarsAdj R S).isLeftAdjoint

section Self

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Base change of `R` itself along `R → S` is `S`: the isomorphism `S ⊗[R] R ≅ S` of
`S`-algebras given by `Algebra.TensorProduct.rid`. -/
noncomputable def extendScalarsObjSelfIso :
    (extendScalars.{u, u, u} R S).obj (of R R) ≅ of S S :=
  isoMk (Algebra.TensorProduct.rid R S S)

/-- The isomorphism `S ⊗[R] R ≅ S` sends `s ⊗ r` to `r • s`. -/
@[simp]
lemma extendScalarsObjSelfIso_hom_hom :
    (extendScalarsObjSelfIso R S).hom.hom = (Algebra.TensorProduct.rid R S S).toAlgHom :=
  (rfl)

/-- The inverse of `S ⊗[R] R ≅ S` sends `s` to `s ⊗ 1`. -/
@[simp]
lemma extendScalarsObjSelfIso_inv_hom :
    (extendScalarsObjSelfIso R S).inv.hom = (Algebra.TensorProduct.rid R S S).symm.toAlgHom :=
  (rfl)

end Self

end CommAlgCat
