/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Morphisms of abelian varieties as translated homomorphisms

Every morphism of the underlying schemes of two abelian varieties over a field factors uniquely
as a homomorphism followed by translation by the image of zero. With the pointwise group law,
this identifies the group of scheme morphisms with the product of the homomorphism group and the
group of rational points of the target. In these coordinates composition uses the image of the
first translation point under the second homomorphism, and field extension acts on both factors.

## References

* J. S. Milne, *Abelian Varieties*, §2, Corollary 2.2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open Hom

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-- A morphism of abelian varieties as schemes over `K` is uniquely a homomorphism followed by
left translation by a `K`-point. This decomposition is multiplicative for the pointwise laws. -/
noncomputable def translationMulEquiv (A B : AbelianVariety K) :
    (A.toOver ⟶ B.toOver) ≃* (A ⟶ B) × (𝟙_ (Over (Spec (.of K))) ⟶ B.toOver) :=
  MulEquiv.symm
    { toFun := fun (h, b) ↦ toOverHom h ≫ (leftTranslation b).hom
      invFun := fun f ↦
        let b := η[A.toOver] ≫ f
        ((equivPointed A B).symm ⟨f ≫ (leftTranslation b).inv, by
          rw [← Category.assoc, leftTranslation_inv, comp_leftTranslation_hom]
          simp [b, GrpObj.comp_inv, MonObj.one_eq_one]⟩, b)
      left_inv := by
        rintro ⟨h, b⟩
        have hb : η[A.toOver] ≫ toOverHom h ≫ (leftTranslation b).hom = b := by
          rw [← Category.assoc, one_hom]
          simp [MonObj.one_eq_one]
        refine Prod.ext (toOverHom_injective ?_) hb
        simp only [toOverHom_equivPointed_symm_apply, Category.assoc, hb, Iso.hom_inv_id,
          Category.comp_id]
      right_inv := fun f ↦ by
        simp only [toOverHom_equivPointed_symm_apply, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      map_mul' := by
        rintro ⟨f, a⟩ ⟨g, b⟩
        simp only [comp_leftTranslation_hom, toOverHom_mul, MonObj.comp_mul]
        ac_rfl }

/-- The homomorphism component is the original morphism translated by the inverse of the image
of zero. -/
@[simp]
theorem toOverHom_translationMulEquiv_fst (f : A.toOver ⟶ B.toOver) :
    toOverHom (translationMulEquiv A B f).1 =
      f ≫ (leftTranslation (η[A.toOver] ≫ f)).inv :=
  toOverHom_equivPointed_symm_apply _

/-- The translation point of a morphism is its value at zero. -/
@[simp]
theorem translationMulEquiv_snd (f : A.toOver ⟶ B.toOver) :
    (translationMulEquiv A B f).2 = η[A.toOver] ≫ f :=
  (rfl)

/-- Recover the original morphism by translating the underlying morphism of the homomorphism. -/
@[simp]
theorem translationMulEquiv_symm_apply
    (p : (A ⟶ B) × (𝟙_ (Over (Spec (.of K))) ⟶ B.toOver)) :
    (translationMulEquiv A B).symm p = toOverHom p.1 ≫ (leftTranslation p.2).hom :=
  (rfl)

/-- A homomorphism has itself as its homomorphism component and has zero translation point. -/
@[simp]
theorem translationMulEquiv_toOverHom (h : A ⟶ B) :
    translationMulEquiv A B (toOverHom h) = (h, 1) := by
  apply (translationMulEquiv A B).symm.injective
  simp

/-- In translation coordinates, composition composes the homomorphisms and adds the image of
the first translation point under the second homomorphism to the second translation point. -/
theorem translationMulEquiv_symm_comp
    (p : (A ⟶ B) × (𝟙_ (Over (Spec (.of K))) ⟶ B.toOver))
    (q : (B ⟶ C) × (𝟙_ (Over (Spec (.of K))) ⟶ C.toOver)) :
    (translationMulEquiv A B).symm p ≫ (translationMulEquiv B C).symm q =
      (translationMulEquiv A C).symm (p.1 ≫ q.1, q.2 * (p.2 ≫ toOverHom q.1)) := by
  simp only [translationMulEquiv_symm_apply, comp_leftTranslation_hom, MonObj.mul_comp,
    MonObj.comp_mul, toOverHom_comp, Category.assoc, comp_toUnit_assoc, _root_.mul_assoc]

open scoped CategoryTheory.Obj in
/-- Extending the ground field of a translated homomorphism extends both its homomorphism and
its translation point. The unit comparison for pullback transports the source of the point. -/
theorem translationMulEquiv_symm_baseChange (h : A ⟶ B)
    (b : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver) (L : Type u) [Field L] [Algebra K L] :
    let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (translationMulEquiv (A.baseChange L) (B.baseChange L)).symm
        (Hom.baseChange h L,
          Functor.LaxMonoidal.ε F ≫ F.map b ≫ eqToHom (baseChange_toOver B L).symm) =
      eqToHom (baseChange_toOver A L) ≫ F.map ((translationMulEquiv A B).symm (h, b)) ≫
        eqToHom (baseChange_toOver B L).symm := by
  dsimp only
  simp only [translationMulEquiv_symm_apply, comp_leftTranslation_hom,
    Hom.toOverHom_baseChange, Functor.map_mul, Functor.map_comp, MonObj.comp_mul,
    MonObj.mul_comp, Category.assoc]
  rw [← Functor.Monoidal.toUnit_ε_assoc, comp_toUnit_assoc]

end TauCeti.AlgebraicGeometry.AbelianVariety
