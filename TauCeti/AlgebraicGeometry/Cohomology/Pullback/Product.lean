/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Slices

/-!
# Degree-one cohomology of a product over a field

For schemes over a field with rational base points and only constant global functions, assume
one factor's structure morphism is quasi-compact and quasi-separated. Restriction to the two
coordinate slices identifies first structure sheaf cohomology of their product with the product
of the first cohomology groups of the factors. The inverse adds the
pullbacks along the two projections. The crossed pullbacks vanish because the corresponding
scheme morphisms factor through the spectrum of the field.

This is the degree-one Künneth comparison used for the infinitesimal step of the theorem of the
cube. See [Stacks Project, Tag 0BED](https://stacks.math.columbia.edu/tag/0BED) and
[Tag 0BF3](https://stacks.math.columbia.edu/tag/0BF3).
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {K : Type u} [Field K] {X Y P : Scheme.{u}}
  {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of K)}
  {p : P ⟶ X} {q : P ⟶ Y} {i : X ⟶ P} {j : Y ⟶ P}

private theorem cohomologyPullbackUnitSlices_injective
    (H : IsPullback p q f g) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hg : Function.Surjective g.appTop)
    (hip : i ≫ p = 𝟙 X) {y : Spec (.of K) ⟶ Y} (hiq : i ≫ q = f ≫ y)
    (hjq : j ≫ q = 𝟙 Y) :
    Function.Injective ((i.cohomologyPullbackUnit 1).prod (j.cohomologyPullbackUnit 1)) := by
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  obtain ⟨hcX, hcY⟩ := Prod.ext_iff.mp hc
  exact H.eq_zero_of_cohomologyPullback_eq_zero hf hg hip hiq hjq
    ((i.cohomologyPullbackUnit_eq_zero_iff 1 c).1 hcX)
    ((j.cohomologyPullbackUnit_eq_zero_iff 1 c).1 hcY)

private theorem cohomologyPullbackUnit_slices_projections
    (hip : i ≫ p = 𝟙 X) (hjq : j ≫ q = 𝟙 Y)
    {x : Spec (.of K) ⟶ X} {y : Spec (.of K) ⟶ Y}
    (hiq : i ≫ q = f ≫ y) (hjp : j ≫ p = g ≫ x)
    (a : Cohomology (𝟙_ X.Modules) 1) (b : Cohomology (𝟙_ Y.Modules) 1) :
    ((i.cohomologyPullbackUnit 1).prod (j.cohomologyPullbackUnit 1))
        (p.cohomologyPullbackUnit 1 a + q.cohomologyPullbackUnit 1 b) = (a, b) := by
  have h₁ : (i.cohomologyPullbackUnit 1).comp (p.cohomologyPullbackUnit 1) =
      AddMonoidHom.id _ := by rw [← Scheme.Hom.cohomologyPullbackUnit_comp, hip]; simp
  have h₂ : (j.cohomologyPullbackUnit 1).comp (q.cohomologyPullbackUnit 1) =
      AddMonoidHom.id _ := by rw [← Scheme.Hom.cohomologyPullbackUnit_comp, hjq]; simp
  have h₃ : (i.cohomologyPullbackUnit 1).comp (q.cohomologyPullbackUnit 1) = 0 := by
    rw [← Scheme.Hom.cohomologyPullbackUnit_comp, hiq]
    exact Scheme.Hom.cohomologyPullbackUnit_comp_eq_zero_of_isAffine f y 0
  have h₄ : (j.cohomologyPullbackUnit 1).comp (p.cohomologyPullbackUnit 1) = 0 := by
    rw [← Scheme.Hom.cohomologyPullbackUnit_comp, hjp]
    exact Scheme.Hom.cohomologyPullbackUnit_comp_eq_zero_of_isAffine g x 0
  exact Prod.ext
    ((map_add _ _ _).trans (by rw [← AddMonoidHom.comp_apply, h₁,
      ← AddMonoidHom.comp_apply, h₃]; simp))
    ((map_add _ _ _).trans (by rw [← AddMonoidHom.comp_apply, h₄,
      ← AddMonoidHom.comp_apply, h₂]; simp))

/-- First cohomology of a product over a field is the product of the first cohomology groups,
via restriction to the two slices through the rational base points. -/
noncomputable def cohomologyOneProductAddEquiv
    (H : IsPullback p q f g) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hg : Function.Surjective g.appTop)
    {x : Spec (.of K) ⟶ X} {y : Spec (.of K) ⟶ Y}
    (hip : i ≫ p = 𝟙 X) (hjq : j ≫ q = 𝟙 Y)
    (hiq : i ≫ q = f ≫ y) (hjp : j ≫ p = g ≫ x) :
    Cohomology (𝟙_ P.Modules) 1 ≃+ Cohomology (𝟙_ X.Modules) 1 × Cohomology (𝟙_ Y.Modules) 1 :=
  AddEquiv.ofBijective ((i.cohomologyPullbackUnit 1).prod (j.cohomologyPullbackUnit 1))
    ⟨H.cohomologyPullbackUnitSlices_injective hf hg hip hiq hjq, by
      rintro ⟨a, b⟩
      exact ⟨_, cohomologyPullbackUnit_slices_projections hip hjq hiq hjp a b⟩⟩

/-- The forward comparison is the pair of restrictions to the chosen slices. -/
@[simp]
theorem cohomologyOneProductAddEquiv_apply
    (H : IsPullback p q f g) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hg : Function.Surjective g.appTop)
    {x : Spec (.of K) ⟶ X} {y : Spec (.of K) ⟶ Y}
    (hip : i ≫ p = 𝟙 X) (hjq : j ≫ q = 𝟙 Y)
    (hiq : i ≫ q = f ≫ y) (hjp : j ≫ p = g ≫ x) (c : Cohomology (𝟙_ P.Modules) 1) :
    H.cohomologyOneProductAddEquiv hf hg hip hjq hiq hjp c =
      (i.cohomologyPullbackUnit 1 c, j.cohomologyPullbackUnit 1 c) := (rfl)

/-- The inverse comparison adds the two projection pullbacks. -/
@[simp]
theorem cohomologyOneProductAddEquiv_symm_apply
    (H : IsPullback p q f g) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hg : Function.Surjective g.appTop)
    {x : Spec (.of K) ⟶ X} {y : Spec (.of K) ⟶ Y}
    (hip : i ≫ p = 𝟙 X) (hjq : j ≫ q = 𝟙 Y)
    (hiq : i ≫ q = f ≫ y) (hjp : j ≫ p = g ≫ x)
    (a : Cohomology (𝟙_ X.Modules) 1) (b : Cohomology (𝟙_ Y.Modules) 1) :
    (H.cohomologyOneProductAddEquiv hf hg hip hjq hiq hjp).symm (a, b) =
      p.cohomologyPullbackUnit 1 a + q.cohomologyPullbackUnit 1 b := by
  apply (H.cohomologyOneProductAddEquiv hf hg hip hjq hiq hjp).injective
  rw [AddEquiv.apply_symm_apply]
  exact (cohomologyPullbackUnit_slices_projections hip hjq hiq hjp a b).symm

/-- The degree-one product comparison for two schemes with chosen rational points.
The slice maps are induced by the two sections of the structure morphisms. -/
noncomputable def cohomologyOneProductAddEquivOfSections
    (H : IsPullback p q f g) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hg : Function.Surjective g.appTop)
    {x : Spec (.of K) ⟶ X} {y : Spec (.of K) ⟶ Y}
    (hx : x ≫ f = 𝟙 _) (hy : y ≫ g = 𝟙 _) :
    Cohomology (𝟙_ P.Modules) 1 ≃+ Cohomology (𝟙_ X.Modules) 1 × Cohomology (𝟙_ Y.Modules) 1 :=
  let hX : 𝟙 X ≫ f = (f ≫ y) ≫ g := by rw [Category.assoc, hy, Category.comp_id, Category.id_comp]
  let hY : (g ≫ x) ≫ f = 𝟙 Y ≫ g := by rw [Category.assoc, hx, Category.comp_id, Category.id_comp]
  H.cohomologyOneProductAddEquiv hf hg (H.lift_fst _ _ hX) (H.lift_snd _ _ hY)
    (H.lift_snd _ _ hX) (H.lift_fst _ _ hY)

/-- The forward comparison restricts to the slices induced by the given rational points. -/
@[simp]
theorem cohomologyOneProductAddEquivOfSections_apply
    (H : IsPullback p q f g) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hg : Function.Surjective g.appTop)
    {x : Spec (.of K) ⟶ X} {y : Spec (.of K) ⟶ Y}
    (hx : x ≫ f = 𝟙 _) (hy : y ≫ g = 𝟙 _) (c : Cohomology (𝟙_ P.Modules) 1) :
    H.cohomologyOneProductAddEquivOfSections hf hg hx hy c =
      (Scheme.Hom.cohomologyPullbackUnit
        (H.lift (𝟙 X) (f ≫ y)
          (by rw [Category.assoc, hy, Category.comp_id, Category.id_comp])) 1 c,
        Scheme.Hom.cohomologyPullbackUnit
          (H.lift (g ≫ x) (𝟙 Y)
            (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp])) 1 c) :=
  (rfl)

/-- The inverse comparison for the given rational points adds the two projection pullbacks. -/
@[simp]
theorem cohomologyOneProductAddEquivOfSections_symm_apply
    (H : IsPullback p q f g) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hg : Function.Surjective g.appTop)
    {x : Spec (.of K) ⟶ X} {y : Spec (.of K) ⟶ Y}
    (hx : x ≫ f = 𝟙 _) (hy : y ≫ g = 𝟙 _)
    (a : Cohomology (𝟙_ X.Modules) 1) (b : Cohomology (𝟙_ Y.Modules) 1) :
    (H.cohomologyOneProductAddEquivOfSections hf hg hx hy).symm (a, b) =
      p.cohomologyPullbackUnit 1 a + q.cohomologyPullbackUnit 1 b := by
  unfold cohomologyOneProductAddEquivOfSections
  apply cohomologyOneProductAddEquiv_symm_apply

end CategoryTheory.IsPullback
