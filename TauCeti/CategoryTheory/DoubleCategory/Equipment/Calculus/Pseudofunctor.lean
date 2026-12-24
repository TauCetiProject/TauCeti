/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# Restriction and extension as pseudofunctors

In an equipment `D`, restriction and extension along pairs of tight arrows assemble into
pseudofunctors out of the locally discrete bicategories on `(D × D)ᵒᵖ` and `D × D` into `Cat`,
sending each pair `(a, b)` to the globular hom-category `LooseHom a b`.

* `TauCeti.IsEquipment.restrictPseudofunctor`: the contravariant pseudofunctor
  `LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat` sending `(f, g)` to `restrictFunctor f g`.
* `TauCeti.IsEquipment.extendPseudofunctor`: the covariant pseudofunctor
  `LocallyDiscrete (D × D) ⥤ᵖ Cat` sending `(f, g)` to `extendFunctor f g`.
* `TauCeti.IsEquipment.restrictPseudofunctorToCleavage` and
  `TauCeti.IsEquipment.restrictPseudofunctorEquivCleavage`: the strong transformation and
  bicategorical equivalence identifying `restrictPseudofunctor` with
  `srcTgtCleavage.pseudofunctor` via `LooseArrow.looseHomToFiber`.
* `TauCeti.IsEquipment.extendPseudofunctorToCocleavage` and
  `TauCeti.IsEquipment.extendPseudofunctorEquivCocleavage`: the dual strong transformation and
  bicategorical equivalence identifying `extendPseudofunctor` with
  `srcTgtCocleavage.pseudofunctor`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory Opposite CategoryTheory.Bicategory PseudoDoubleCategoryStruct
  LooseArrow CategoryTheory.Pseudofunctor.StrongTrans

/-! ### Coherence of restriction and extension functor comparisons -/

section Coherence

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

private theorem restrictCompIso_assoc_lhs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃) (n : LooseHom a₃ b₃) :
    vcomp (vcomp (restrictCompIso f₁ (f₂ ≫ f₃) n g₁ (g₂ ≫ g₃)).hom
        (restrictMap f₁ g₁ (restrictCompIso f₂ f₃ n g₂ g₃).hom)
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (restrictCell f₁ (restrict f₂ (restrict f₃ n g₃) g₂) g₁)
        (vcomp (restrictCell f₂ (restrict f₃ n g₃) g₂) (restrictCell f₃ n g₃) rfl rfl) rfl rfl)
      (Category.id_comp _) (Category.id_comp _) =
    restrictCell (f₁ ≫ f₂ ≫ f₃) n (g₁ ≫ g₂ ≫ g₃) := by
  let c₃ := restrictCell f₃ n g₃
  let c₂ := restrictCell f₂ (restrict f₃ n g₃) g₂
  let c₁ := restrictCell f₁ (restrict f₂ (restrict f₃ n g₃) g₂) g₁
  let c₂₃ := vcomp c₂ c₃ rfl rfl
  rw [PseudoDoubleCategory.vcomp_assoc
      (restrictCompIso f₁ (f₂ ≫ f₃) n g₁ (g₂ ≫ g₃)).hom
      (restrictMap f₁ g₁ (restrictCompIso f₂ f₃ n g₂ g₃).hom) (vcomp c₁ c₂₃ rfl rfl)
      (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 b₀) (f₂₃ := f₁ ≫ f₂ ≫ f₃) (g₂₃ := g₁ ≫ g₂ ≫ g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃),
    ← PseudoDoubleCategory.vcomp_assoc
      (restrictMap f₁ g₁ (restrictCompIso f₂ f₃ n g₂ g₃).hom) c₁ c₂₃
      (f₁₂ := f₁) (g₁₂ := g₁) (f₂₃ := f₁ ≫ f₂ ≫ f₃) (g₂₃ := g₁ ≫ g₂ ≫ g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := rfl) (hg₂₃ := rfl) (hf := rfl) (hg := rfl)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc
      (restrictCell f₁ (restrict (f₂ ≫ f₃) n (g₂ ≫ g₃)) g₁)
      (restrictCompIso f₂ f₃ n g₂ g₃).hom c₂₃
      (f₁₂ := f₁) (g₁₂ := g₁) (f₂₃ := f₂ ≫ f₃) (g₂₃ := g₂ ≫ g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃)
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)
      (hf := rfl) (hg := rfl) (hf' := rfl) (hg' := rfl),
    restrictCompIso_hom_vcomp]
  exact restrictCompIso_hom_vcomp f₁ (f₂ ≫ f₃) n g₁ (g₂ ≫ g₃)

private theorem restrictCompIso_assoc_rhs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃) (n : LooseHom a₃ b₃)
    (hf₁₂₃ : (f₁ ≫ f₂) ≫ f₃ = f₁ ≫ f₂ ≫ f₃) (hg₁₂₃ : (g₁ ≫ g₂) ≫ g₃ = g₁ ≫ g₂ ≫ g₃)
    (β : Cell (restrict (f₁ ≫ f₂ ≫ f₃) n (g₁ ≫ g₂ ≫ g₃))
      (restrict (f₁ ≫ f₂) (restrict f₃ n g₃) (g₁ ≫ g₂)) (𝟙 a₀) (𝟙 b₀))
    (hβ : vcomp β
        (vcomp (restrictCell (f₁ ≫ f₂) (restrict f₃ n g₃) (g₁ ≫ g₂))
          (restrictCell f₃ n g₃) hf₁₂₃ hg₁₂₃)
        (Category.id_comp _) (Category.id_comp _) =
      restrictCell (f₁ ≫ f₂ ≫ f₃) n (g₁ ≫ g₂ ≫ g₃)) :
    vcomp (vcomp β (restrictCompIso f₁ f₂ (restrict f₃ n g₃) g₁ g₂).hom
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (restrictCell f₁ (restrict f₂ (restrict f₃ n g₃) g₂) g₁)
        (vcomp (restrictCell f₂ (restrict f₃ n g₃) g₂) (restrictCell f₃ n g₃) rfl rfl) rfl rfl)
      (Category.id_comp _) (Category.id_comp _) =
    restrictCell (f₁ ≫ f₂ ≫ f₃) n (g₁ ≫ g₂ ≫ g₃) := by
  let c₃ := restrictCell f₃ n g₃
  let c₂ := restrictCell f₂ (restrict f₃ n g₃) g₂
  let c₁ := restrictCell f₁ (restrict f₂ (restrict f₃ n g₃) g₂) g₁
  have hc123 :
      vcomp c₁ (vcomp c₂ c₃ rfl rfl) rfl rfl = vcomp (vcomp c₁ c₂ rfl rfl) c₃ hf₁₂₃ hg₁₂₃ :=
    (PseudoDoubleCategory.vcomp_assoc c₁ c₂ c₃
      (f₁₂ := f₁ ≫ f₂) (g₁₂ := g₁ ≫ g₂) (f₂₃ := f₂ ≫ f₃) (g₂₃ := g₂ ≫ g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃)).symm
  rw [PseudoDoubleCategory.vcomp_assoc β (restrictCompIso f₁ f₂ (restrict f₃ n g₃) g₁ g₂).hom
      (vcomp c₁ (vcomp c₂ c₃ rfl rfl) rfl rfl)
      (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 b₀) (f₂₃ := f₁ ≫ f₂ ≫ f₃) (g₂₃ := g₁ ≫ g₂ ≫ g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃),
    hc123,
    ← PseudoDoubleCategory.vcomp_assoc
      (restrictCompIso f₁ f₂ (restrict f₃ n g₃) g₁ g₂).hom (vcomp c₁ c₂ rfl rfl) c₃
      (f₁₂ := f₁ ≫ f₂) (g₁₂ := g₁ ≫ g₂) (f₂₃ := f₁ ≫ f₂ ≫ f₃) (g₂₃ := g₁ ≫ g₂ ≫ g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := hf₁₂₃) (hg₂₃ := hg₁₂₃) (hf := hf₁₂₃) (hg := hg₁₂₃)
      (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    restrictCompIso_hom_vcomp]
  exact hβ

/-- Associativity of the restriction functor composition comparisons. -/
theorem restrictFunctorCompIso'_assoc {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (f₁₂ : a₀ ⟶ a₂) (f₂₃ : a₁ ⟶ a₃) (f₁₂₃ : a₀ ⟶ a₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hf₂₃ : f₂ ≫ f₃ = f₂₃)
    (hf₁₂₃ : f₁₂ ≫ f₃ = f₁₂₃) (hf₁₂₃' : f₁ ≫ f₂₃ = f₁₂₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃)
    (g₁₂ : b₀ ⟶ b₂) (g₂₃ : b₁ ⟶ b₃) (g₁₂₃ : b₀ ⟶ b₃)
    (hg₁₂ : g₁ ≫ g₂ = g₁₂) (hg₂₃ : g₂ ≫ g₃ = g₂₃)
    (hg₁₂₃ : g₁₂ ≫ g₃ = g₁₂₃) (hg₁₂₃' : g₁ ≫ g₂₃ = g₁₂₃)
    (n : LooseHom a₃ b₃) :
    (restrictFunctorCompIso' f₁ f₂₃ f₁₂₃ hf₁₂₃' g₁ g₂₃ g₁₂₃ hg₁₂₃').hom.app n ≫
        (restrictFunctor f₁ g₁).map
          ((restrictFunctorCompIso' f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃).hom.app n) =
      (restrictFunctorCompIso' f₁₂ f₃ f₁₂₃ hf₁₂₃ g₁₂ g₃ g₁₂₃ hg₁₂₃).hom.app n ≫
        (restrictFunctorCompIso' f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂).hom.app (restrict f₃ n g₃) := by
  subst hf₁₂ hf₂₃ hf₁₂₃' hg₁₂ hg₂₃ hg₁₂₃'
  let c₃ := restrictCell f₃ n g₃
  let c₂ := restrictCell f₂ (restrict f₃ n g₃) g₂
  let c₁ := restrictCell f₁ (restrict f₂ (restrict f₃ n g₃) g₂) g₁
  let c₂₃ := vcomp c₂ c₃ rfl rfl
  let c₁₂₃ := vcomp c₁ c₂₃ rfl rfl
  have : IsCartesianCell c₂₃ := isCartesianCell_vcomp_of_eq c₂ c₃
  have : IsCartesianCell c₁₂₃ := isCartesianCell_vcomp_of_eq c₁ c₂₃
  rw [restrictFunctorCompIso'_rfl, restrictFunctorCompIso'_rfl, restrictFunctorCompIso'_rfl]
  refine IsCartesianCell.vcomp_ext c₁₂₃ (Category.id_comp _) (Category.id_comp _) ?_
  have hlhs :
      vcomp ((restrictFunctorCompIso f₁ (f₂ ≫ f₃) g₁ (g₂ ≫ g₃)).hom.app n ≫
          (restrictFunctor f₁ g₁).map ((restrictFunctorCompIso f₂ f₃ g₂ g₃).hom.app n))
        c₁₂₃ (Category.id_comp _) (Category.id_comp _) =
      restrictCell (f₁ ≫ f₂ ≫ f₃) n (g₁ ≫ g₂ ≫ g₃) := by
    -- Match the functor-object endpoints `(restrictFunctor _ _).obj _` with `restrict _ _ _`.
    erw [LooseHom.comp_def, restrictFunctorCompIso_hom_app, restrictFunctor_map,
      restrictFunctorCompIso_hom_app]
    exact restrictCompIso_assoc_lhs f₁ f₂ f₃ g₁ g₂ g₃ n
  have hrhs :
      vcomp ((restrictFunctorCompIso' (f₁ ≫ f₂) f₃ (f₁ ≫ f₂ ≫ f₃) hf₁₂₃
            (g₁ ≫ g₂) g₃ (g₁ ≫ g₂ ≫ g₃) hg₁₂₃).hom.app n ≫
          (restrictFunctorCompIso f₁ f₂ g₁ g₂).hom.app (restrict f₃ n g₃))
        c₁₂₃ (Category.id_comp _) (Category.id_comp _) =
      restrictCell (f₁ ≫ f₂ ≫ f₃) n (g₁ ≫ g₂ ≫ g₃) := by
    -- Match the functor-object endpoints `(restrictFunctor _ _).obj _` with `restrict _ _ _`.
    erw [LooseHom.comp_def, restrictFunctorCompIso_hom_app]
    exact restrictCompIso_assoc_rhs f₁ f₂ f₃ g₁ g₂ g₃ n hf₁₂₃ hg₁₂₃ _
      (restrictFunctorCompIso'_hom_app_vcomp (f₁ ≫ f₂) f₃ (f₁ ≫ f₂ ≫ f₃) hf₁₂₃
        (g₁ ≫ g₂) g₃ (g₁ ≫ g₂ ≫ g₃) hg₁₂₃ n)
  exact hlhs.trans hrhs.symm

/-- Left unit law of the restriction functor composition comparisons. -/
theorem restrictFunctorCompIso'_id_comp {a c b d : D}
    (f : a ⟶ c) (hf : 𝟙 a ≫ f = f) (g : b ⟶ d) (hg : 𝟙 b ≫ g = g) (n : LooseHom c d) :
    (restrictFunctorCompIso' (𝟙 a) f f hf (𝟙 b) g g hg).hom.app n ≫
        (restrictFunctorIdIso a b).hom.app (restrict f n g) =
      𝟙 ((restrictFunctor f g).obj n) := by
  refine IsCartesianCell.vcomp_ext (restrictCell f n g)
    (Category.id_comp f) (Category.id_comp g) ?_
  refine (congrArg (fun x ↦ vcomp x (restrictCell f n g) _ _) (LooseHom.comp_def _ _)).trans ?_
  refine Eq.trans ?_
    (congrArg (fun x ↦ vcomp x (restrictCell f n g) _ _) (LooseHom.id_def _)).symm
  rw [PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc
      ((restrictFunctorCompIso' (𝟙 a) f f hf (𝟙 b) g g hg).hom.app n)
      ((restrictFunctorIdIso a b).hom.app (restrict f n g)) (restrictCell f n g)
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g) (f₁₂₃ := f) (g₁₂₃ := g),
    restrictFunctorIdIso_hom_app]
  exact restrictFunctorCompIso'_hom_app_vcomp (𝟙 a) f f hf (𝟙 b) g g hg n

/-- Right unit law of the restriction functor composition comparisons. -/
theorem restrictFunctorCompIso'_comp_id {a c b d : D}
    (f : a ⟶ c) (hf : f ≫ 𝟙 c = f) (g : b ⟶ d) (hg : g ≫ 𝟙 d = g) (n : LooseHom c d) :
    (restrictFunctorCompIso' f (𝟙 c) f hf g (𝟙 d) g hg).hom.app n ≫
        (restrictFunctor f g).map ((restrictFunctorIdIso c d).hom.app n) =
      𝟙 ((restrictFunctor f g).obj n) := by
  refine IsCartesianCell.vcomp_ext (restrictCell f n g)
    (Category.id_comp f) (Category.id_comp g) ?_
  refine (congrArg (fun x ↦ vcomp x (restrictCell f n g) _ _) (LooseHom.comp_def _ _)).trans ?_
  refine Eq.trans ?_
    (congrArg (fun x ↦ vcomp x (restrictCell f n g) _ _) (LooseHom.id_def _)).symm
  rw [PseudoDoubleCategory.id_vcomp]
  refine (PseudoDoubleCategory.vcomp_assoc
      ((restrictFunctorCompIso' f (𝟙 c) f hf g (𝟙 d) g hg).hom.app n)
      ((restrictFunctor f g).map ((restrictFunctorIdIso c d).hom.app n)) (restrictCell f n g)
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g) (f₁₂₃ := f) (g₁₂₃ := g)).trans ?_
  have hstep :
      vcomp ((restrictFunctor f g).map ((restrictFunctorIdIso c d).hom.app n)) (restrictCell f n g)
          (Category.id_comp f) (Category.id_comp g) =
        vcomp (restrictCell f (restrict (𝟙 c) n (𝟙 d)) g) (restrictCell (𝟙 c) n (𝟙 d)) hf hg := by
    -- Match the functor-object endpoints `(restrictFunctor _ _).obj _` with `restrict _ _ _`.
    erw [restrictFunctor_map, restrictFunctorIdIso_hom_app, restrictMap_vcomp_restrictCell]
    rfl
  rw [hstep]
  exact restrictFunctorCompIso'_hom_app_vcomp f (𝟙 c) f hf g (𝟙 d) g hg n

private theorem extendCompIso_assoc_lhs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃) (m : LooseHom a₀ b₀)
    (hf₁₂₃ : (f₁ ≫ f₂) ≫ f₃ = f₁ ≫ f₂ ≫ f₃) (hg₁₂₃ : (g₁ ≫ g₂) ≫ g₃ = g₁ ≫ g₂ ≫ g₃)
    (α : Cell (extend (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃))
      (extend f₃ (extend (f₁ ≫ f₂) m (g₁ ≫ g₂)) g₃) (𝟙 a₃) (𝟙 b₃))
    (hα : vcomp (extendCell (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃)) α
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (extendCell (f₁ ≫ f₂) m (g₁ ≫ g₂))
        (extendCell f₃ (extend (f₁ ≫ f₂) m (g₁ ≫ g₂)) g₃) hf₁₂₃ hg₁₂₃) :
    vcomp (extendCell (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃))
      (vcomp α (extendMap f₃ g₃ (extendCompIso f₁ f₂ m g₁ g₂).hom)
        (Category.comp_id _) (Category.comp_id _))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (extendCell f₁ m g₁)
      (vcomp (extendCell f₂ (extend f₁ m g₁) g₂)
        (extendCell f₃ (extend f₂ (extend f₁ m g₁) g₂) g₃) rfl rfl) rfl rfl := by
  let e₁ := extendCell f₁ m g₁
  let e₂ := extendCell f₂ (extend f₁ m g₁) g₂
  let e₃ := extendCell f₃ (extend f₂ (extend f₁ m g₁) g₂) g₃
  rw [← PseudoDoubleCategory.vcomp_assoc
      (extendCell (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃)) α
      (extendMap f₃ g₃ (extendCompIso f₁ f₂ m g₁ g₂).hom)
      (f₁₂ := f₁ ≫ f₂ ≫ f₃) (g₁₂ := g₁ ≫ g₂ ≫ g₃) (f₂₃ := 𝟙 a₃) (g₂₃ := 𝟙 b₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃),
    hα,
    PseudoDoubleCategory.vcomp_assoc
      (extendCell (f₁ ≫ f₂) m (g₁ ≫ g₂))
      (extendCell f₃ (extend (f₁ ≫ f₂) m (g₁ ≫ g₂)) g₃)
      (extendMap f₃ g₃ (extendCompIso f₁ f₂ m g₁ g₂).hom)
      (f₁₂ := f₁ ≫ f₂ ≫ f₃) (g₁₂ := g₁ ≫ g₂ ≫ g₃) (f₂₃ := f₃) (g₂₃ := g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃)
      (hf₁₂ := hf₁₂₃) (hg₁₂ := hg₁₂₃)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := hf₁₂₃) (hg' := hg₁₂₃),
    extendCell_vcomp_extendMap,
    ← PseudoDoubleCategory.vcomp_assoc
      (extendCell (f₁ ≫ f₂) m (g₁ ≫ g₂))
      (extendCompIso f₁ f₂ m g₁ g₂).hom e₃
      (f₁₂ := f₁ ≫ f₂) (g₁₂ := g₁ ≫ g₂) (f₂₃ := f₃) (g₂₃ := g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃)
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)
      (hf := hf₁₂₃) (hg := hg₁₂₃) (hf' := hf₁₂₃) (hg' := hg₁₂₃),
    extendCell_vcomp_extendCompIso_hom]
  exact PseudoDoubleCategory.vcomp_assoc e₁ e₂ e₃
    (f₁₂ := f₁ ≫ f₂) (g₁₂ := g₁ ≫ g₂) (f₂₃ := f₂ ≫ f₃) (g₂₃ := g₂ ≫ g₃)
    (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃)

private theorem extendCompIso_assoc_rhs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃) (m : LooseHom a₀ b₀) :
    vcomp (extendCell (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃))
      (vcomp (extendCompIso f₁ (f₂ ≫ f₃) m g₁ (g₂ ≫ g₃)).hom
        (extendCompIso f₂ f₃ (extend f₁ m g₁) g₂ g₃).hom
        (Category.comp_id _) (Category.comp_id _))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (extendCell f₁ m g₁)
      (vcomp (extendCell f₂ (extend f₁ m g₁) g₂)
        (extendCell f₃ (extend f₂ (extend f₁ m g₁) g₂) g₃) rfl rfl) rfl rfl := by
  rw [← PseudoDoubleCategory.vcomp_assoc
      (extendCell (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃))
      (extendCompIso f₁ (f₂ ≫ f₃) m g₁ (g₂ ≫ g₃)).hom
      (extendCompIso f₂ f₃ (extend f₁ m g₁) g₂ g₃).hom
      (f₁₂ := f₁ ≫ f₂ ≫ f₃) (g₁₂ := g₁ ≫ g₂ ≫ g₃) (f₂₃ := 𝟙 a₃) (g₂₃ := 𝟙 b₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃),
    extendCell_vcomp_extendCompIso_hom,
    PseudoDoubleCategory.vcomp_assoc (extendCell f₁ m g₁)
      (extendCell (f₂ ≫ f₃) (extend f₁ m g₁) (g₂ ≫ g₃))
      (extendCompIso f₂ f₃ (extend f₁ m g₁) g₂ g₃).hom
      (f₁₂ := f₁ ≫ f₂ ≫ f₃) (g₁₂ := g₁ ≫ g₂ ≫ g₃) (f₂₃ := f₂ ≫ f₃) (g₂₃ := g₂ ≫ g₃)
      (f₁₂₃ := f₁ ≫ f₂ ≫ f₃) (g₁₂₃ := g₁ ≫ g₂ ≫ g₃)
      (hf₁₂ := rfl) (hg₁₂ := rfl)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := rfl) (hg' := rfl),
    extendCell_vcomp_extendCompIso_hom]

/-- Associativity of the extension functor composition comparisons. -/
theorem extendFunctorCompIso'_assoc {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (f₁₂ : a₀ ⟶ a₂) (f₂₃ : a₁ ⟶ a₃) (f₁₂₃ : a₀ ⟶ a₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hf₂₃ : f₂ ≫ f₃ = f₂₃)
    (hf₁₂₃ : f₁₂ ≫ f₃ = f₁₂₃) (hf₁₂₃' : f₁ ≫ f₂₃ = f₁₂₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃)
    (g₁₂ : b₀ ⟶ b₂) (g₂₃ : b₁ ⟶ b₃) (g₁₂₃ : b₀ ⟶ b₃)
    (hg₁₂ : g₁ ≫ g₂ = g₁₂) (hg₂₃ : g₂ ≫ g₃ = g₂₃)
    (hg₁₂₃ : g₁₂ ≫ g₃ = g₁₂₃) (hg₁₂₃' : g₁ ≫ g₂₃ = g₁₂₃)
    (m : LooseHom a₀ b₀) :
    (extendFunctorCompIso' f₁₂ f₃ f₁₂₃ hf₁₂₃ g₁₂ g₃ g₁₂₃ hg₁₂₃).hom.app m ≫
        (extendFunctor f₃ g₃).map
          ((extendFunctorCompIso' f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂).hom.app m) =
      (extendFunctorCompIso' f₁ f₂₃ f₁₂₃ hf₁₂₃' g₁ g₂₃ g₁₂₃ hg₁₂₃').hom.app m ≫
        (extendFunctorCompIso' f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃).hom.app (extend f₁ m g₁) := by
  subst hf₁₂ hf₂₃ hf₁₂₃' hg₁₂ hg₂₃ hg₁₂₃'
  let e₁ := extendCell f₁ m g₁
  let e₂ := extendCell f₂ (extend f₁ m g₁) g₂
  let e₃ := extendCell f₃ (extend f₂ (extend f₁ m g₁) g₂) g₃
  let e₁₂₃ := vcomp e₁ (vcomp e₂ e₃ rfl rfl) rfl rfl
  rw [extendFunctorCompIso'_rfl, extendFunctorCompIso'_rfl, extendFunctorCompIso'_rfl]
  refine IsOpcartesianCell.vcomp_ext (extendCell (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃))
    (Category.comp_id _) (Category.comp_id _) ?_
  have hlhs :
      vcomp (extendCell (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃))
        ((extendFunctorCompIso' (f₁ ≫ f₂) f₃ (f₁ ≫ f₂ ≫ f₃) hf₁₂₃
            (g₁ ≫ g₂) g₃ (g₁ ≫ g₂ ≫ g₃) hg₁₂₃).hom.app m ≫
          (extendFunctor f₃ g₃).map ((extendFunctorCompIso f₁ f₂ g₁ g₂).hom.app m))
        (Category.comp_id _) (Category.comp_id _) = e₁₂₃ := by
    -- Match the functor-object endpoints `(extendFunctor _ _).obj _` with `extend _ _ _`.
    erw [LooseHom.comp_def, extendFunctor_map, extendFunctorCompIso_hom_app]
    exact extendCompIso_assoc_lhs f₁ f₂ f₃ g₁ g₂ g₃ m hf₁₂₃ hg₁₂₃ _
      (extendCell_vcomp_extendFunctorCompIso'_hom_app (f₁ ≫ f₂) f₃ (f₁ ≫ f₂ ≫ f₃)
        hf₁₂₃ (g₁ ≫ g₂) g₃ (g₁ ≫ g₂ ≫ g₃) hg₁₂₃ m)
  have hrhs :
      vcomp (extendCell (f₁ ≫ f₂ ≫ f₃) m (g₁ ≫ g₂ ≫ g₃))
        ((extendFunctorCompIso f₁ (f₂ ≫ f₃) g₁ (g₂ ≫ g₃)).hom.app m ≫
          (extendFunctorCompIso f₂ f₃ g₂ g₃).hom.app (extend f₁ m g₁))
        (Category.comp_id _) (Category.comp_id _) = e₁₂₃ := by
    -- Match the functor-object endpoints `(extendFunctor _ _).obj _` with `extend _ _ _`.
    erw [LooseHom.comp_def, extendFunctorCompIso_hom_app, extendFunctorCompIso_hom_app]
    exact extendCompIso_assoc_rhs f₁ f₂ f₃ g₁ g₂ g₃ m
  exact hlhs.trans hrhs.symm

/-- Left unit law of the extension functor composition comparisons. -/
theorem extendFunctorCompIso'_id_comp {a c b d : D}
    (f : a ⟶ c) (hf : 𝟙 a ≫ f = f) (g : b ⟶ d) (hg : 𝟙 b ≫ g = g) (m : LooseHom a b) :
    (extendFunctorCompIso' (𝟙 a) f f hf (𝟙 b) g g hg).hom.app m ≫
        (extendFunctor f g).map ((extendFunctorIdIso a b).inv.app m) =
      𝟙 ((extendFunctor f g).obj m) := by
  refine IsOpcartesianCell.vcomp_ext (extendCell f m g)
    (Category.comp_id f) (Category.comp_id g) ?_
  refine (congrArg (fun x ↦ vcomp (extendCell f m g) x _ _) (LooseHom.comp_def _ _)).trans ?_
  refine Eq.trans ?_
    (congrArg (fun x ↦ vcomp (extendCell f m g) x _ _) (LooseHom.id_def _)).symm
  rw [PseudoDoubleCategory.vcomp_id]
  refine (PseudoDoubleCategory.vcomp_assoc
    (extendCell f m g)
    ((extendFunctorCompIso' (𝟙 a) f f hf (𝟙 b) g g hg).hom.app m)
    ((extendFunctor f g).map ((extendFunctorIdIso a b).inv.app m))
    (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d) (f₁₂₃ := f) (g₁₂₃ := g)).symm.trans ?_
  rw [extendCell_vcomp_extendFunctorCompIso'_hom_app]
  refine (PseudoDoubleCategory.vcomp_assoc
    (extendCell (𝟙 a) m (𝟙 b)) (extendCell f (extend (𝟙 a) m (𝟙 b)) g)
    ((extendFunctor f g).map ((extendFunctorIdIso a b).inv.app m))
    (f₁₂ := f) (g₁₂ := g) (f₂₃ := f) (g₂₃ := g) (f₁₂₃ := f) (g₁₂₃ := g)).trans ?_
  -- Match the functor-object endpoints `(extendFunctor _ _).obj _` with `extend _ _ _`.
  erw [extendFunctor_map, extendCell_vcomp_extendMap]
  refine (PseudoDoubleCategory.vcomp_assoc
    (extendCell (𝟙 a) m (𝟙 b)) ((extendFunctorIdIso a b).inv.app m) (extendCell f m g)
    (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := g) (f₁₂₃ := f) (g₁₂₃ := g)).symm.trans ?_
  rw [extendFunctorIdIso_inv_app,
    IsOpcartesianCell.vcomp_desc (extendCell (𝟙 a) m (𝟙 b)) (cellId m)
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp]

/-- Right unit law of the extension functor composition comparisons. -/
theorem extendFunctorCompIso'_comp_id {a c b d : D}
    (f : a ⟶ c) (hf : f ≫ 𝟙 c = f) (g : b ⟶ d) (hg : g ≫ 𝟙 d = g) (m : LooseHom a b) :
    (extendFunctorCompIso' f (𝟙 c) f hf g (𝟙 d) g hg).hom.app m ≫
        (extendFunctorIdIso c d).inv.app (extend f m g) =
      𝟙 ((extendFunctor f g).obj m) := by
  refine IsOpcartesianCell.vcomp_ext (extendCell f m g)
    (Category.comp_id f) (Category.comp_id g) ?_
  refine (congrArg (fun x ↦ vcomp (extendCell f m g) x _ _) (LooseHom.comp_def _ _)).trans ?_
  refine Eq.trans ?_
    (congrArg (fun x ↦ vcomp (extendCell f m g) x _ _) (LooseHom.id_def _)).symm
  rw [PseudoDoubleCategory.vcomp_id]
  refine (PseudoDoubleCategory.vcomp_assoc
    (extendCell f m g)
    ((extendFunctorCompIso' f (𝟙 c) f hf g (𝟙 d) g hg).hom.app m)
    ((extendFunctorIdIso c d).inv.app (extend f m g))
    (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d) (f₁₂₃ := f) (g₁₂₃ := g)).symm.trans ?_
  rw [extendCell_vcomp_extendFunctorCompIso'_hom_app, extendFunctorIdIso_inv_app]
  refine (PseudoDoubleCategory.vcomp_assoc
    (extendCell f m g) (extendCell (𝟙 c) (extend f m g) (𝟙 d))
    (IsOpcartesianCell.desc (extendCell (𝟙 c) (extend f m g) (𝟙 d)) (cellId (extend f m g))
      (Category.id_comp _) (Category.id_comp _))
    (f₁₂ := f) (g₁₂ := g) (f₂₃ := 𝟙 c) (g₂₃ := 𝟙 d) (f₁₂₃ := f) (g₁₂₃ := g)).trans ?_
  rw [IsOpcartesianCell.vcomp_desc (extendCell (𝟙 c) (extend f m g) (𝟙 d)) (cellId (extend f m g))
      (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_id]

end Coherence

/-! ### The restriction and extension pseudofunctors -/

section Pseudofunctors

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-- The contravariant restriction pseudofunctor `LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat` sending a pair
of objects `(a, b)` to `LooseHom a b` and a pair of tight arrows `(f, g)` to
`restrictFunctor f g`. -/
-- Exposed so objects and morphisms reduce to `Cat.of (LooseHom ...)` and `restrictFunctor`.
@[expose, simps! obj map mapId mapComp]
noncomputable def restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun S ↦ Cat.of (LooseHom S.unop.1 S.unop.2))
    (fun f ↦ restrictFunctor f.unop.1 f.unop.2)
    (fun S ↦ restrictFunctorIdIso S.unop.1 S.unop.2)
    (fun f g fg h ↦
      restrictFunctorCompIso' g.unop.1 f.unop.1 fg.unop.1 (congrArg (fun k ↦ k.unop.1) h)
        g.unop.2 f.unop.2 fg.unop.2 (congrArg (fun k ↦ k.unop.2) h))
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' n ↦
      restrictFunctorCompIso'_assoc
        h.unop.1 g.unop.1 f.unop.1 gh.unop.1 fg.unop.1 fgh.unop.1
        (congrArg (fun k ↦ k.unop.1) hgh) (congrArg (fun k ↦ k.unop.1) hfg)
        (congrArg (fun k ↦ k.unop.1) hfgh') (congrArg (fun k ↦ k.unop.1) hfgh)
        h.unop.2 g.unop.2 f.unop.2 gh.unop.2 fg.unop.2 fgh.unop.2
        (congrArg (fun k ↦ k.unop.2) hgh) (congrArg (fun k ↦ k.unop.2) hfg)
        (congrArg (fun k ↦ k.unop.2) hfgh') (congrArg (fun k ↦ k.unop.2) hfgh) n)
    (fun f hf n ↦
      restrictFunctorCompIso'_comp_id f.unop.1 (congrArg (fun k ↦ k.unop.1) hf)
        f.unop.2 (congrArg (fun k ↦ k.unop.2) hf) n)
    (fun f hf n ↦
      restrictFunctorCompIso'_id_comp f.unop.1 (congrArg (fun k ↦ k.unop.1) hf)
        f.unop.2 (congrArg (fun k ↦ k.unop.2) hf) n)

/-- The covariant extension pseudofunctor `LocallyDiscrete (D × D) ⥤ᵖ Cat` sending a pair of
objects `(a, b)` to `LooseHom a b` and a pair of tight arrows `(f, g)` to `extendFunctor f g`. -/
-- Exposed so objects and morphisms reduce to `Cat.of (LooseHom ...)` and `extendFunctor`.
@[expose, simps! obj map mapId mapComp]
noncomputable def extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun S ↦ Cat.of (LooseHom S.1 S.2))
    (fun f ↦ extendFunctor f.1 f.2)
    (fun S ↦ (extendFunctorIdIso S.1 S.2).symm)
    (fun f g fg h ↦
      extendFunctorCompIso' f.1 g.1 fg.1 (congrArg Prod.fst h)
        f.2 g.2 fg.2 (congrArg Prod.snd h))
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' m ↦
      extendFunctorCompIso'_assoc
        f.1 g.1 h.1 fg.1 gh.1 fgh.1
        (congrArg Prod.fst hfg) (congrArg Prod.fst hgh)
        (congrArg Prod.fst hfgh) (congrArg Prod.fst hfgh')
        f.2 g.2 h.2 fg.2 gh.2 fgh.2
        (congrArg Prod.snd hfg) (congrArg Prod.snd hgh)
        (congrArg Prod.snd hfgh) (congrArg Prod.snd hfgh') m)
    (fun f hf m ↦
      extendFunctorCompIso'_id_comp f.1 (congrArg Prod.fst hf)
        f.2 (congrArg Prod.snd hf) m)
    (fun f hf m ↦
      extendFunctorCompIso'_comp_id f.1 (congrArg Prod.fst hf)
        f.2 (congrArg Prod.snd hf) m)

variable {D}

/-- The forward flexible composition comparison of `restrictPseudofunctor`, on components. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_hom_toNatTrans_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor D).mapComp' f g fg h).hom.toNatTrans.app n =
      (restrictFunctorCompIso' g.as.unop.1 f.as.unop.1 fg.as.unop.1
        (congrArg (fun k ↦ k.as.unop.1) h) g.as.unop.2 f.as.unop.2 fg.as.unop.2
        (congrArg (fun k ↦ k.as.unop.2) h)).hom.app n := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `LocallyDiscrete.mkCatPseudofunctor` stores this component directly.
  rfl

/-- The inverse flexible composition comparison of `restrictPseudofunctor`, on components. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_inv_toNatTrans_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor D).mapComp' f g fg h).inv.toNatTrans.app n =
      (restrictFunctorCompIso' g.as.unop.1 f.as.unop.1 fg.as.unop.1
        (congrArg (fun k ↦ k.as.unop.1) h) g.as.unop.2 f.as.unop.2 fg.as.unop.2
        (congrArg (fun k ↦ k.as.unop.2) h)).inv.app n := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `LocallyDiscrete.mkCatPseudofunctor` stores this component directly.
  rfl

/-- The forward flexible composition comparison of `extendPseudofunctor`, on components. -/
@[simp]
theorem extendPseudofunctor_mapComp'_hom_toNatTrans_app {R S T : LocallyDiscrete (D × D)}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor D).mapComp' f g fg h).hom.toNatTrans.app m =
      (extendFunctorCompIso' f.as.1 g.as.1 fg.as.1 (congrArg (fun k ↦ k.as.1) h)
        f.as.2 g.as.2 fg.as.2 (congrArg (fun k ↦ k.as.2) h)).hom.app m := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `LocallyDiscrete.mkCatPseudofunctor` stores this component directly.
  rfl

/-- The inverse flexible composition comparison of `extendPseudofunctor`, on components. -/
@[simp]
theorem extendPseudofunctor_mapComp'_inv_toNatTrans_app {R S T : LocallyDiscrete (D × D)}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor D).mapComp' f g fg h).inv.toNatTrans.app m =
      (extendFunctorCompIso' f.as.1 g.as.1 fg.as.1 (congrArg (fun k ↦ k.as.1) h)
        f.as.2 g.as.2 fg.as.2 (congrArg (fun k ↦ k.as.2) h)).inv.app m := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `LocallyDiscrete.mkCatPseudofunctor` stores this component directly.
  rfl

end Pseudofunctors

/-! ### Comparison with the cleavage and cocleavage pseudofunctors -/

section FiberComparison

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, max u w, max v x} D]
  [IsEquipment D]

/-- The strong transformation from `restrictPseudofunctor D` to `srcTgtCleavage.pseudofunctor`,
whose component at `(a, b)` is `looseHomToFiber a b`. -/
-- Exposed so `app` and `naturality` simp lemmas reduce definitionally.
@[expose, simps app naturality]
noncomputable def restrictPseudofunctorToCleavage :
    restrictPseudofunctor.{u, v, max u w, max v x} D ⟶
      (srcTgtCleavage (D := D)).pseudofunctor where
  app S := (looseHomToFiber S.as.unop.1 S.as.unop.2).toCatHom
  naturality f := Cat.Hom.isoMk (restrictFunctorLooseHomToFiberIso f.as.unop.1 f.as.unop.2)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete
      (restrictPseudofunctor.{u, v, max u w, max v x} D) (srcTgtCleavage (D := D)).pseudofunctor
      (fun S ↦ (looseHomToFiber S.as.unop.1 S.as.unop.2).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (restrictFunctorLooseHomToFiberIso f.as.unop.1 f.as.unop.2)) η
  naturality_id S := by
    rcases S with ⟨⟨⟨a, b⟩⟩⟩
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun n ↦ ?_
    rw [restrictPseudofunctor_mapId, Functor.Cleavage.pseudofunctor_mapId]
    dsimp only [Cat.Hom.isoMk]
    simp only [NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor]
    -- `restrictFunctorLooseHomToFiberIso.hom.app` is `𝟙 _` and the composite functors agree.
    erw [restrictFunctorLooseHomToFiberIso_hom_app, Category.id_comp]
    exact (congrArg Iso.hom (srcTgtCleavage_pullbackId_app n)).trans (Functor.mapIso_hom _ _)
  naturality_comp f g := by
    rcases f with ⟨⟨⟨f₁, f₂⟩⟩⟩
    rcases g with ⟨⟨⟨g₁, g₂⟩⟩⟩
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun n ↦ ?_
    rw [restrictPseudofunctor_mapComp, Functor.Cleavage.pseudofunctor_mapComp]
    dsimp only [Cat.Hom.isoMk]
    simp only [NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor]
    -- `restrictFunctorLooseHomToFiberIso.hom.app` is `𝟙 _` and the composite functors agree.
    erw [restrictFunctorLooseHomToFiberIso_hom_app, restrictFunctorLooseHomToFiberIso_hom_app,
      restrictFunctorLooseHomToFiberIso_hom_app, Functor.map_id, Category.id_comp,
      Category.comp_id, restrictFunctorCompIso_hom_app]
    exact (congrArg Iso.hom (srcTgtCleavage_pullbackComp_app g₁ f₁ n g₂ f₂)).trans
      ((Functor.mapIso_hom _ _).trans
        ((congrArg _ (GlobularIso.toIso_hom _)).trans (Category.comp_id _).symm))

/-- Each component of `restrictPseudofunctorToCleavage` is an equivalence of categories. -/
instance isEquivalence_restrictPseudofunctorToCleavage_app (S : LocallyDiscrete (D × D)ᵒᵖ) :
    ((restrictPseudofunctorToCleavage (D := D)).app S).toFunctor.IsEquivalence := by
  rw [restrictPseudofunctorToCleavage_app, Functor.toCatHom_toFunctor,
    ← fiberEquivLooseHom_inverse]
  exact (fiberEquivLooseHom S.as.unop.1 S.as.unop.2).isEquivalence_inverse

/-- Bicategorical equivalence between `restrictPseudofunctor D` and the pseudofunctor of the
restriction cleavage `srcTgtCleavage`. -/
noncomputable def restrictPseudofunctorEquivCleavage :
    Bicategory.Equivalence
      (restrictPseudofunctor.{u, v, max u w, max v x} D)
      (srcTgtCleavage (D := D)).pseudofunctor :=
  (restrictPseudofunctorToCleavage (D := D)).equivalenceOfIsEquivalence

theorem restrictPseudofunctorEquivCleavage_def :
    restrictPseudofunctorEquivCleavage (D := D) =
      (restrictPseudofunctorToCleavage (D := D)).equivalenceOfIsEquivalence := (rfl)

@[simp]
theorem restrictPseudofunctorEquivCleavage_hom :
    (restrictPseudofunctorEquivCleavage (D := D)).hom = restrictPseudofunctorToCleavage := (rfl)

/-- The strong transformation from `extendPseudofunctor D` to `srcTgtCocleavage.pseudofunctor`,
whose component at `(a, b)` is `looseHomToFiber a b`. -/
-- Exposed so `app` and `naturality` simp lemmas reduce definitionally.
@[expose, simps app naturality]
noncomputable def extendPseudofunctorToCocleavage :
    extendPseudofunctor.{u, v, max u w, max v x} D ⟶
      (srcTgtCocleavage (D := D)).pseudofunctor where
  app S := (looseHomToFiber S.as.1 S.as.2).toCatHom
  naturality f := Cat.Hom.isoMk (extendFunctorLooseHomToFiberIso f.as.1 f.as.2)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete
      (extendPseudofunctor.{u, v, max u w, max v x} D) (srcTgtCocleavage (D := D)).pseudofunctor
      (fun S ↦ (looseHomToFiber S.as.1 S.as.2).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (extendFunctorLooseHomToFiberIso f.as.1 f.as.2)) η
  naturality_id S := by
    rcases S with ⟨⟨a, b⟩⟩
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun m ↦ ?_
    rw [extendPseudofunctor_mapId, Functor.Cocleavage.pseudofunctor_mapId]
    dsimp only [Cat.Hom.isoMk]
    simp only [NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor]
    -- `extendFunctorLooseHomToFiberIso.hom.app` is `𝟙 _` and the composite functors agree.
    erw [extendFunctorLooseHomToFiberIso_hom_app, Category.id_comp]
    exact (congrArg Iso.hom (srcTgtCocleavage_pushforwardId_app m)).trans (Functor.mapIso_hom _ _)
  naturality_comp f g := by
    rcases f with ⟨⟨f₁, f₂⟩⟩
    rcases g with ⟨⟨g₁, g₂⟩⟩
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun m ↦ ?_
    rw [extendPseudofunctor_mapComp, Functor.Cocleavage.pseudofunctor_mapComp]
    dsimp only [Cat.Hom.isoMk]
    simp only [NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor]
    -- `extendFunctorLooseHomToFiberIso.hom.app` is `𝟙 _` and the composite functors agree.
    erw [extendFunctorLooseHomToFiberIso_hom_app, extendFunctorLooseHomToFiberIso_hom_app,
      extendFunctorLooseHomToFiberIso_hom_app, Functor.map_id, Category.id_comp,
      Category.comp_id, extendFunctorCompIso_hom_app]
    exact (congrArg Iso.hom (srcTgtCocleavage_pushforwardComp_app f₁ g₁ m f₂ g₂)).trans
      ((Functor.mapIso_hom _ _).trans
        ((congrArg _ (GlobularIso.toIso_hom _)).trans (Category.comp_id _).symm))

/-- Each component of `extendPseudofunctorToCocleavage` is an equivalence of categories. -/
instance isEquivalence_extendPseudofunctorToCocleavage_app (S : LocallyDiscrete (D × D)) :
    ((extendPseudofunctorToCocleavage (D := D)).app S).toFunctor.IsEquivalence := by
  rw [extendPseudofunctorToCocleavage_app, Functor.toCatHom_toFunctor,
    ← fiberEquivLooseHom_inverse]
  exact (fiberEquivLooseHom S.as.1 S.as.2).isEquivalence_inverse

/-- Bicategorical equivalence between `extendPseudofunctor D` and the pseudofunctor of the
extension cocleavage `srcTgtCocleavage`. -/
noncomputable def extendPseudofunctorEquivCocleavage :
    Bicategory.Equivalence
      (extendPseudofunctor.{u, v, max u w, max v x} D)
      (srcTgtCocleavage (D := D)).pseudofunctor :=
  (extendPseudofunctorToCocleavage (D := D)).equivalenceOfIsEquivalence

theorem extendPseudofunctorEquivCocleavage_def :
    extendPseudofunctorEquivCocleavage (D := D) =
      (extendPseudofunctorToCocleavage (D := D)).equivalenceOfIsEquivalence := (rfl)

@[simp]
theorem extendPseudofunctorEquivCocleavage_hom :
    (extendPseudofunctorEquivCocleavage (D := D)).hom = extendPseudofunctorToCocleavage := (rfl)

end FiberComparison

end TauCeti.IsEquipment
