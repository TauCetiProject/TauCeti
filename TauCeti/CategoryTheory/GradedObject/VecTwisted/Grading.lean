/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Braided
public import TauCeti.CategoryTheory.Monoidal.Grading.Braiding
import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous

/-!
# The grading of `Vec^ω_G`

The pointed category `Vec^ω_G` consists of the finitely supported `G`-graded modules with finite
projective components, with associator twisted by a `3`-cocycle `ω`. Its objects split into their
homogeneous components, and its tensor product adds degrees, so it is a graded monoidal category
in the sense of `TauCeti.MonoidalGrading` (`TauCeti.VecTwisted.monoidalGrading`). An object is
homogeneous of degree `g` exactly when its other components vanish, and `δ_g` has degree `g`.

If `G` is commutative, an abelian `3`-cocycle `σ` gives a braiding of `Vec^ω_G`, which multiplies
the symmetry of `R`-modules on the summand `X g ⊗ Y h` by `σ.c g h`. Correcting this braiding by a
bicharacter `χ` of `G` replaces the scalar by `χ g h * σ.c g h`
(`TauCeti.VecTwisted.ι_twistedBraiding_hom_hom`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.3 and §8.4
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CategoryTheory.GradedObject.Monoidal

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R]

section Monoid

variable [Monoid G] [DecidableEq G] (c : GradedObject.TwistingCocycle (Additive G) R)

omit [DecidableEq G] in
/-- Morphisms of `Vec^ω_G` are determined by their components. -/
private theorem hom_ext_apply {X Y : VecTwisted R G c} {f f' : X ⟶ Y}
    (h : ∀ i, f.hom i = f'.hom i) : f = f' :=
  ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ h)

/-- Taking the component of degree `i` is linear in the morphism. -/
private def homApply (X Y : VecTwisted R G c) (i : Additive G) :
    (X ⟶ Y) →ₗ[R] (X.obj i ⟶ Y.obj i) where
  toFun f := f.hom i
  -- Morphisms are added and scaled componentwise.
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq G] in
private theorem homApply_apply {X Y : VecTwisted R G c} (i : Additive G) (f : X ⟶ Y) :
    homApply c X Y i f = f.hom i := rfl

variable {c}

/-- The projection of an object of `Vec^ω_G` onto its component of degree `g`. -/
private def componentProj (X : VecTwisted R G c) (g : Additive G) : X ⟶ X :=
  ObjectProperty.homMk fun i ↦ if i = g then 𝟙 (X.obj i) else 0

private theorem componentProj_hom (X : VecTwisted R G c) (g i : Additive G) :
    (componentProj X g).hom i = if i = g then 𝟙 (X.obj i) else 0 := rfl

private theorem componentProj_eq_zero (X : VecTwisted R G c) {g : Additive G}
    (hg : IsZero (X.obj g)) : componentProj X g = 0 := by
  refine hom_ext_apply c fun i ↦ ?_
  rw [componentProj_hom, ← homApply_apply, map_zero]
  split_ifs with h
  · subst h
    exact hg.eq_of_src _ _
  · rfl

variable (R G c) in
/-- **The grading of `Vec^ω_G` by `G`.** The projection of degree `g` is the identity on the
component of degree `g` and vanishes on the other components. -/
def monoidalGrading : MonoidalGrading (Additive G) (VecTwisted R G c) where
  proj X := Finsupp.ofSupportFinite (componentProj X)
    (((GradedObject.hasFiniteSupport_iff_finite _).1 X.hasFiniteSupport).subset fun _ hg ↦
      (GradedObject.mem_support _ _).2 fun hX ↦ hg (componentProj_eq_zero X hX))
  proj_naturality {X Y} f g := hom_ext_apply c fun i ↦ by
    simp only [Finsupp.ofSupportFinite_coe, ObjectProperty.FullSubcategory.comp_hom,
      TwistedGradedObject.comp_apply, componentProj_hom]
    split_ifs <;> simp
  proj_comp_proj_of_ne X g h hgh := hom_ext_apply c fun i ↦ by
    simp only [Finsupp.ofSupportFinite_coe, ObjectProperty.FullSubcategory.comp_hom,
      TwistedGradedObject.comp_apply, componentProj_hom]
    split_ifs with h₁ h₂
    · exact absurd (h₁.symm.trans h₂) hgh
    all_goals simp [← homApply_apply]
  sum_proj X := hom_ext_apply c fun i ↦ by
    rw [← homApply_apply, map_finsuppSum, Finsupp.sum_congr (g2 := fun g _ ↦
        if i = g then 𝟙 (X.obj i) else 0) fun g _ ↦ componentProj_hom X g i, Finsupp.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff, Finsupp.ofSupportFinite_coe] at h
      rw [← map_zero (homApply c X X i), ← h, homApply_apply, componentProj_hom, ite_eq_left rfl]
      rfl
  tensorHom_proj_comp_proj_add X Y g h := hom_ext_apply c fun n ↦
    tensorObj_ext _ _ fun i j hij ↦ by
      simp only [Finsupp.ofSupportFinite_coe, ObjectProperty.FullSubcategory.comp_hom,
        TwistedGradedObject.comp_apply, ι_tensorHom_hom_assoc, ι_tensorHom_hom, componentProj_hom]
      by_cases hi : i = g
      · by_cases hj : j = h
        · rw [ite_eq_left (by rw [← hij, hi, hj] : n = g + h), Category.comp_id]
        · simp [hj, MonoidalCategory.tensorHom_def]
      · simp [hi, MonoidalCategory.tensorHom_def]
  proj_unit_zero := hom_ext_apply c fun i ↦ by
    rw [Finsupp.ofSupportFinite_coe, componentProj_hom]
    split_ifs with h
    · rfl
    · exact (isZero_tensorUnit_obj h).eq_of_src _ _

/-- The projections of the grading of `Vec^ω_G`, on components. -/
@[simp]
theorem monoidalGrading_proj_hom (X : VecTwisted R G c) (g i : Additive G) :
    ((monoidalGrading R G c).proj X g).hom i = if i = g then 𝟙 (X.obj i) else 0 := (rfl)

/-- An object of `Vec^ω_G` is homogeneous of degree `g` if and only if its components of the other
degrees vanish. -/
theorem homogeneous_monoidalGrading_iff {X : VecTwisted R G c} {g : Additive G} :
    (monoidalGrading R G c).homogeneous g X ↔ ∀ i ≠ g, IsZero (X.obj i) := by
  rw [MonoidalGrading.homogeneous_iff]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ hom_ext_apply c fun i ↦ ?_⟩
  · have := congr(($h).hom i)
    rw [monoidalGrading_proj_hom, ite_eq_right hi] at this
    exact (IsZero.iff_id_eq_zero _).2 this.symm
  · by_cases hi : i = g
    · rw [monoidalGrading_proj_hom, ite_eq_left hi]; rfl
    · exact (h i hi).eq_of_src _ _

/-- `δ_g` is homogeneous of degree `g`. -/
theorem homogeneous_delta (g : G) :
    (monoidalGrading R G c).homogeneous (Additive.ofMul g) (delta g) :=
  homogeneous_monoidalGrading_iff.2 fun i hi ↦ by
    rw [delta_obj]
    exact (GradedObject.isInitialSingleObjApply _ _ i hi).isZero

end Monoid

section CommGroup

variable [CommGroup G] [DecidableEq G] {σ : GradedObject.AbelianCocycle (Additive G) R}

/-- **The corrected braiding of `Vec^ω_G`**: on the summand `X g ⊗ Y h`, the correction by a
bicharacter `χ` of the braiding given by an abelian `3`-cocycle `σ` is `χ g h * σ.c g h` times the
symmetry of `R`-modules. -/
theorem ι_twistedBraiding_hom_hom (χ : AddChar (Additive G) (AddChar (Additive G) R))
    (X Y : VecTwisted R G σ.toTwistingCocycle) (g h k : Additive G) (hk : g + h = k) :
    ιTensorObj X.obj Y.obj g h k hk ≫
        (@MonoidalGrading.twistedBraiding _ _ R _ _ _ _ _ _ (braidedCategory σ) _
          (monoidalGrading R G _) χ X Y).hom.hom k =
      (χ g h * σ.c g h : R) • ((β_ (X.obj g) (Y.obj h)).hom ≫
        ιTensorObj Y.obj X.obj h g k (by rw [add_comm, hk])) := by
  let := braidedCategory σ
  have hι : ιTensorObj X.obj Y.obj g h k hk ≫ ((monoidalGrading R G _).proj X g ⊗ₘ
      (monoidalGrading R G _).proj Y h).hom k = ιTensorObj X.obj Y.obj g h k hk := by
    rw [ι_tensorHom_hom]
    simp
  have ht := congr(ιTensorObj X.obj Y.obj g h k hk ≫ homApply _ _ _ k
    $((monoidalGrading R G _).tensorHom_proj_comp_twistedBraiding_hom χ X Y g h))
  rw [map_smul, Linear.comp_smul] at ht
  simp only [homApply_apply, ObjectProperty.FullSubcategory.comp_hom,
    TwistedGradedObject.comp_apply] at ht
  rw [reassoc_of% hι, reassoc_of% hι] at ht
  rw [ht, ι_braiding_hom_hom, smul_smul]

end CommGroup

end TauCeti.VecTwisted
