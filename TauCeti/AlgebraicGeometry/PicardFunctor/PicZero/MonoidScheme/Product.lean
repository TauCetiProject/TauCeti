/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Pullback
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel

/-!
# Translation-invariant rigidified Picard classes on products

Restriction to the two axes of a product of monoid schemes admits a natural section:
tensor product of the two projection pullbacks. These operations are inverse on a
class whose Mumford class on the whole family is trivial. In particular they give an
equivalence on geometric points. The fibrewise condition alone is not used to infer
triviality of the Mumford class over an arbitrary test scheme.

## References

* D. Mumford, *Abelian Varieties*, §8, for the `Pic⁰` identity used in the reverse law.
* J. S. Milne, *Abelian Varieties*, I §8, for the classical product formula.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G H : Over S} [MonObj G] [MonObj H]

variable (G H)

/-- The homomorphism restricting a translation-invariant class on a product to its two axes. -/
def rigidifiedPicardZeroProductRestrict (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardZeroFunctor (G ⊗ H)).obj T →*
      (rigidifiedPicardZeroFunctor G).obj T × (rigidifiedPicardZeroFunctor H).obj T :=
  ((Over.Hom.rigidifiedPicardZeroFunctorPullback (lift (𝟙 G) (1 : G ⟶ H))).app T).hom.prod
    ((Over.Hom.rigidifiedPicardZeroFunctorPullback (lift (1 : H ⟶ G) (𝟙 H))).app T).hom

/-- The homomorphism tensoring the two projection pullbacks. -/
def rigidifiedPicardZeroProductPullback (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardZeroFunctor G).obj T × (rigidifiedPicardZeroFunctor H).obj T →*
      (rigidifiedPicardZeroFunctor (G ⊗ H)).obj T :=
  ((Over.Hom.rigidifiedPicardZeroFunctorPullback (fst G H)).app T).hom.coprod
    ((Over.Hom.rigidifiedPicardZeroFunctorPullback (snd G H)).app T).hom

/-- Restriction to the axes is the pair of the two pullbacks. -/
theorem rigidifiedPicardZeroProductRestrict_apply (T : (Over S)ᵒᵖ)
    (a : (rigidifiedPicardZeroFunctor (G ⊗ H)).obj T) :
    rigidifiedPicardZeroProductRestrict G H T a =
      ((Over.Hom.rigidifiedPicardZeroFunctorPullback (lift (𝟙 G) (1 : G ⟶ H))).app T a,
        (Over.Hom.rigidifiedPicardZeroFunctorPullback (lift (1 : H ⟶ G) (𝟙 H))).app T a) := by
  unfold rigidifiedPicardZeroProductRestrict
  exact MonoidHom.prod_apply _ _ _

/-- Extending a pair of classes tensors their two projection pullbacks. -/
theorem rigidifiedPicardZeroProductPullback_apply (T : (Over S)ᵒᵖ)
    (a : (rigidifiedPicardZeroFunctor G).obj T × (rigidifiedPicardZeroFunctor H).obj T) :
    rigidifiedPicardZeroProductPullback G H T a =
      (Over.Hom.rigidifiedPicardZeroFunctorPullback (fst G H)).app T a.1 *
        (Over.Hom.rigidifiedPicardZeroFunctorPullback (snd G H)).app T a.2 := by
  unfold rigidifiedPicardZeroProductPullback
  exact MonoidHom.coprod_apply _ _ _

/-- Restriction to the axes commutes with change of test scheme. -/
theorem rigidifiedPicardZeroProductRestrict_naturality {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : (rigidifiedPicardZeroFunctor (G ⊗ H)).obj T) :
    rigidifiedPicardZeroProductRestrict G H T'
        ((rigidifiedPicardZeroFunctor (G ⊗ H)).map φ a) =
      ((rigidifiedPicardZeroFunctor G).map φ (rigidifiedPicardZeroProductRestrict G H T a).1,
        (rigidifiedPicardZeroFunctor H).map φ (rigidifiedPicardZeroProductRestrict G H T a).2) := by
  rw [rigidifiedPicardZeroProductRestrict_apply, rigidifiedPicardZeroProductRestrict_apply]
  apply Prod.ext
  · exact NatTrans.naturality_apply _ φ a
  · exact NatTrans.naturality_apply _ φ a

/-- Tensoring the projection pullbacks commutes with change of test scheme. -/
theorem rigidifiedPicardZeroProductPullback_naturality {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : (rigidifiedPicardZeroFunctor G).obj T) (b : (rigidifiedPicardZeroFunctor H).obj T) :
    rigidifiedPicardZeroProductPullback G H T'
        ((rigidifiedPicardZeroFunctor G).map φ a, (rigidifiedPicardZeroFunctor H).map φ b) =
      (rigidifiedPicardZeroFunctor (G ⊗ H)).map φ
        (rigidifiedPicardZeroProductPullback G H T (a, b)) := by
  rw [rigidifiedPicardZeroProductPullback_apply, rigidifiedPicardZeroProductPullback_apply, map_mul]
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]

/-- Restricting the tensor product of two projection pullbacks recovers both factors. -/
@[simp]
theorem rigidifiedPicardZeroProductRestrict_pullback (T : (Over S)ᵒᵖ)
    (a : (rigidifiedPicardZeroFunctor G).obj T × (rigidifiedPicardZeroFunctor H).obj T) :
    rigidifiedPicardZeroProductRestrict G H T
      (rigidifiedPicardZeroProductPullback G H T a) = a := by
  rcases a with ⟨a, b⟩
  rw [rigidifiedPicardZeroProductRestrict_apply, rigidifiedPicardZeroProductPullback_apply]
  apply Prod.ext <;> simp [map_mul, lift_fst, lift_snd]

/-- The tensor product of the two projection pullbacks recovers a rigidified class with trivial
Mumford class over the whole test scheme. -/
theorem rigidifiedPicardZeroProductPullback_restrict_of_mumfordClass_eq_one
    (T : (Over S)ᵒᵖ) (a : (rigidifiedPicardZeroFunctor (G ⊗ H)).obj T)
    (ha : mumfordClass (Over.mk (pullback.fst T.unop.hom (G ⊗ H).hom))
      (RigidifiedLineBundleClass.toLineBundleClass
        ((rigidifiedPicardZeroFunctorι (G ⊗ H)).app T a)) = 1) :
    rigidifiedPicardZeroProductPullback G H T
      (rigidifiedPicardZeroProductRestrict G H T a) = a := by
  let K := G ⊗ H
  let P := Over.mk (pullback.fst T.unop.hom K.hom)
  -- The functor object unfolds to the group of rigidified classes at default transparency.
  let c : RigidifiedLineBundleClass
      (baseChangeSection K.hom η[K].left (η[K].w.trans Over.tensorUnit_hom) T.unop) :=
    (rigidifiedPicardZeroFunctorι K).app T a
  let f := fst G H ≫ lift (𝟙 G) (1 : G ⟶ H)
  let g := snd G H ≫ lift (1 : H ⟶ G) (𝟙 H)
  have hmul : Over.pullbackLeftHom T.unop.hom f * Over.pullbackLeftHom T.unop.hom g = 𝟙 P := by
    rw [← Over.pullbackLeftHom_mul, fst_comp_lift_mul_snd_comp_lift_eq_id, Over.pullbackLeftHom_id]
  have hc : c.toLineBundleClass ∈ (mumfordClass P).ker := MonoidHom.mem_ker.mpr ha
  have h := pullback_mul_mul_pullback_one_of_mem_ker_mumfordClass (G := P) hc
    (Over.pullbackLeftHom T.unop.hom f) (Over.pullbackLeftHom T.unop.hom g)
  have hunit : LineBundleClass.pullback η[P].left c.toLineBundleClass = 1 :=
    RigidifiedLineBundleClass.lineBundleClassPullback_toLineBundleClass_eq_one c
  rw [hmul, Over.id_left, LineBundleClass.pullback_id, LineBundleClass.pullback_one_point hunit,
    _root_.mul_one] at h
  simp only [Over.pullbackLeftHom_left] at h
  apply rigidifiedPicardZeroFunctorι_app_injective K T
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst K.hom η[K].left _ T.unop)
  rw [rigidifiedPicardZeroProductRestrict_apply, rigidifiedPicardZeroProductPullback_apply]
  simp only [map_mul, Over.Hom.rigidifiedPicardZeroFunctorPullback_comp_app]
  -- Compose the equalities as terms so Lean unfolds the underlying class group when needed.
  exact (RigidifiedLineBundleClass.toLineBundleClass_mul _ _).trans
    ((congrArg₂ (· * ·) (f.toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app T a)
      (g.toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app T a)).trans h.symm)

/-- At a geometric point, tensoring the projection pullbacks of the two restrictions recovers
the original translation-invariant rigidified Picard class. -/
@[simp]
theorem rigidifiedPicardZeroProductPullback_restrict {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (a : (rigidifiedPicardZeroFunctor (G ⊗ H)).obj (op (Over.mk s))) :
    rigidifiedPicardZeroProductPullback G H (op (Over.mk s))
      (rigidifiedPicardZeroProductRestrict G H (op (Over.mk s)) a) = a :=
  rigidifiedPicardZeroProductPullback_restrict_of_mumfordClass_eq_one G H _ a
    ((mem_rigidifiedPicardZeroSubgroup_mk_iff (G ⊗ H) s _).mp
      (rigidifiedPicardZeroFunctorι_app_mem (G ⊗ H) a))

/-- At a geometric point, the translation-invariant rigidified Picard group of the product is
the product of the translation-invariant rigidified Picard groups of its factors. -/
def rigidifiedPicardZeroGeometricProductMulEquiv {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    (rigidifiedPicardZeroFunctor (G ⊗ H)).obj (op (Over.mk s)) ≃*
      (rigidifiedPicardZeroFunctor G).obj (op (Over.mk s)) ×
        (rigidifiedPicardZeroFunctor H).obj (op (Over.mk s)) where
  toFun := rigidifiedPicardZeroProductRestrict G H _
  invFun := rigidifiedPicardZeroProductPullback G H _
  left_inv := rigidifiedPicardZeroProductPullback_restrict G H s
  right_inv := rigidifiedPicardZeroProductRestrict_pullback G H _
  map_mul' := (rigidifiedPicardZeroProductRestrict G H _).map_mul

/-- The forward geometric-point equivalence restricts to the axes. -/
@[simp]
theorem rigidifiedPicardZeroGeometricProductMulEquiv_apply {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (a : (rigidifiedPicardZeroFunctor (G ⊗ H)).obj (op (Over.mk s))) :
    rigidifiedPicardZeroGeometricProductMulEquiv G H s a =
      rigidifiedPicardZeroProductRestrict G H _ a := by
  unfold rigidifiedPicardZeroGeometricProductMulEquiv
  rfl

/-- The inverse geometric-point equivalence tensors the projection pullbacks. -/
@[simp]
theorem rigidifiedPicardZeroGeometricProductMulEquiv_symm_apply {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (a : (rigidifiedPicardZeroFunctor G).obj (op (Over.mk s)) ×
      (rigidifiedPicardZeroFunctor H).obj (op (Over.mk s))) :
    (rigidifiedPicardZeroGeometricProductMulEquiv G H s).symm a =
      rigidifiedPicardZeroProductPullback G H _ a := by
  unfold rigidifiedPicardZeroGeometricProductMulEquiv
  rfl

end

end TauCeti.GroupScheme
