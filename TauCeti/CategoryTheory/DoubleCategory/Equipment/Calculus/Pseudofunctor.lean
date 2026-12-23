/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# Restriction and extension as pseudofunctors

In an equipment, restriction of loose arrows along a pair of tight arrows `(f, g)` is a functor
`IsEquipment.restrictFunctor f g` between the globular hom-categories, and extension is a functor
`IsEquipment.extendFunctor f g` in the other direction. This file shows that these functors are
pseudofunctorial in `(f, g)`: restriction along a composite is iterated restriction, coherently,
and dually for extension.

## Main definitions

* `IsEquipment.restrictFunctorCompIso`: restriction along `(h ≫ f, k ≫ g)` is restriction along
  `(f, g)` followed by restriction along `(h, k)`, for arbitrary composite frames.
* `IsEquipment.restrictPseudofunctor`: the pseudofunctor `LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat`
  sending `(a, b)` to `LooseHom a b` and `(f, g)` to restriction along `(f, g)`.
* `IsEquipment.extendFunctorCompIso` and `IsEquipment.extendPseudofunctor`: the dual statements
  for extension, giving a pseudofunctor `LocallyDiscrete (D × D) ⥤ᵖ Cat`.

## Main statements

* `IsEquipment.restrictFunctorCompIso_hom_app_comp_map_hom_app` and
  `IsEquipment.extendFunctorCompIso_hom_app_comp_map_hom_app`: associativity of the composition
  comparisons; the unitality statements follow them.
* `IsEquipment.looseHomToFiber_map_restrictPseudofunctor_mapId_hom_app` and
  `IsEquipment.looseHomToFiber_map_restrictPseudofunctor_mapComp'_hom_app`: under the
  equivalence `IsEquipment.looseHomToFiber` between the globular hom-categories and the fibers of
  the source–target functor, the comparisons of `IsEquipment.restrictPseudofunctor` are those of
  the pseudofunctor of fibers `Functor.Cleavage.pseudofunctor` of the restriction cleavage
  `IsEquipment.srcTgtCleavage`. The two pseudofunctors land in categories of different universe
  levels, so the identification is stated componentwise.

## Implementation notes

The composition comparisons take the composite tight arrows as separate arguments together with
equations `h ≫ f = f'` and `k ≫ g = g'`, matching the flexible composition data of
`LocallyDiscrete.mkCatPseudofunctor`. Each component is the comparison
`TauCeti.Restriction.compIso` (resp. `TauCeti.Extension.compIso`) of universal cells,
and all coherence equations are proved by testing against the cartesian (resp. opcartesian)
restriction (resp. extension) cells.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

section CompIso

variable {a₂ b₂ a₁ b₁ a₀ b₀ : D} (h : a₂ ⟶ a₁) (f : a₁ ⟶ a₀) (k : b₂ ⟶ b₁) (g : b₁ ⟶ b₀)
  {f' : a₂ ⟶ a₀} {g' : b₂ ⟶ b₀}

variable {h f k g}

/-- Sliding a globular cell through a composite of two restriction cells: restricting it twice
and pasting with the composite restriction cell agrees with pasting the composite restriction
cell with the cell itself. -/
theorem restrictMap_restrictMap_vcomp (hf : h ≫ f = f') (hg : k ≫ g = g')
    {n n' : Loose a₀ b₀} (α : Globular n n') :
    vcomp (restrictMap h k (restrictMap f g α))
        (vcomp (restrictCell h (restrict f n' g) k) (restrictCell f n' g) hf hg)
        (Category.id_comp f') (Category.id_comp g') =
      vcomp (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg) α
        (Category.comp_id f') (Category.comp_id g') := by
  subst hf hg
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ _ (Category.id_comp h) (Category.id_comp k),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc _ _ _ (Category.comp_id h) (Category.comp_id k)
      (Category.id_comp f) (Category.id_comp g),
    restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc _ _ _ rfl rfl (Category.comp_id f) (Category.comp_id g)]

/-- The component at `n` of the comparison between restriction along a composite and iterated
restriction, for arbitrary composite frames. -/
private noncomputable def restrictCompIsoAux (hf : h ≫ f = f') (hg : k ≫ g = g')
    (n : Loose a₀ b₀) : GlobularIso (restrict f' n g') (restrict h (restrict f n g) k) :=
  Restriction.compIso (Restriction.ofIsCartesianCell (restrictCell f n g))
    (Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k) :
      Restriction h (restrict f n g) k)
    (Restriction.ofIsCartesianCell (restrictCell f' n g')) hf hg

private theorem restrictCompIsoAux_hom_vcomp (hf : h ≫ f = f') (hg : k ≫ g = g')
    (n : Loose a₀ b₀) :
    vcomp (restrictCompIsoAux hf hg n).hom
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg)
        (Category.id_comp f') (Category.id_comp g') =
      restrictCell f' n g' :=
  Restriction.compIso_hom_vcomp_cell _ _ _ hf hg

private theorem restrictCompIsoAux_inv_vcomp (hf : h ≫ f = f') (hg : k ≫ g = g')
    (n : Loose a₀ b₀) :
    vcomp (restrictCompIsoAux hf hg n).inv (restrictCell f' n g')
        (Category.id_comp f') (Category.id_comp g') =
      vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg :=
  Restriction.compIso_inv_vcomp_cell _ _ _ hf hg

private theorem restrictCompIsoAux_naturality (hf : h ≫ f = f') (hg : k ≫ g = g')
    {n n' : Loose a₀ b₀} (α : Globular n n') :
    Globular.comp (restrictMap f' g' α) (restrictCompIsoAux hf hg n').hom =
      Globular.comp (restrictCompIsoAux hf hg n).hom (restrictMap h k (restrictMap f g α)) := by
  have := isCartesianCell_vcomp_of_eq (restrictCell h (restrict f n' g) k) (restrictCell f n' g)
    hf hg
  refine IsCartesianCell.vcomp_ext
    (vcomp (restrictCell h (restrict f n' g) k) (restrictCell f n' g) hf hg)
    (Category.id_comp f') (Category.id_comp g') ?_
  rw [Globular.comp_vcomp, Globular.comp_vcomp, restrictCompIsoAux_hom_vcomp,
    restrictMap_vcomp_restrictCell, restrictMap_restrictMap_vcomp, ← Globular.vcomp_assoc,
    restrictCompIsoAux_hom_vcomp]

variable (h f k g) in
/-- Restriction along `(f', g')` is restriction along `(f, g)` followed by restriction along
`(h, k)`, whenever `h ≫ f = f'` and `k ≫ g = g'`. The component at `n` is the unique globular
isomorphism compatible with the restriction cells, see
`IsEquipment.restrictFunctorCompIso_hom_app_vcomp`. -/
noncomputable def restrictFunctorCompIso (hf : h ≫ f = f') (hg : k ≫ g = g') :
    restrictFunctor f' g' ≅ restrictFunctor f g ⋙ restrictFunctor h k :=
  NatIso.ofComponents (fun n ↦ (restrictCompIsoAux hf hg n).toIso)
    (fun α ↦ by
      simp only [Functor.comp_map, restrictFunctor_map, GlobularIso.toIso_hom]
      exact (LooseHom.comp_def _ _).trans (((Globular.comp_def _ _).symm.trans
        (restrictCompIsoAux_naturality hf hg α)).trans
          ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm)))

/-- The composition comparison is the unique globular cell turning the composite of the two
restriction cells into the restriction cell along the composite frames. -/
@[simp]
theorem restrictFunctorCompIso_hom_app_vcomp (hf : h ≫ f = f') (hg : k ≫ g = g')
    (n : LooseHom a₀ b₀) :
    vcomp ((restrictFunctorCompIso h f k g hf hg).hom.app n)
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg)
        (Category.id_comp f') (Category.id_comp g') =
      restrictCell f' n g' := by
  -- Match the component through the dependent functor-object types.
  erw [restrictFunctorCompIso, NatIso.ofComponents_hom_app _ _ n, GlobularIso.toIso_hom]
  exact restrictCompIsoAux_hom_vcomp hf hg n

/-- The inverse composition comparison turns the restriction cell along the composite frames
into the composite of the two restriction cells. -/
@[simp]
theorem restrictFunctorCompIso_inv_app_vcomp (hf : h ≫ f = f') (hg : k ≫ g = g')
    (n : LooseHom a₀ b₀) :
    vcomp ((restrictFunctorCompIso h f k g hf hg).inv.app n) (restrictCell f' n g')
        (Category.id_comp f') (Category.id_comp g') =
      vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg := by
  -- Match the component through the dependent functor-object types.
  erw [restrictFunctorCompIso, NatIso.ofComponents_inv_app _ _ n, GlobularIso.toIso_inv]
  exact restrictCompIsoAux_inv_vcomp hf hg n

/-- For the definitional composite frames, the composition comparison is `restrictCompIso`. -/
theorem restrictFunctorCompIso_hom_app_eq (n : LooseHom a₀ b₀) :
    (restrictFunctorCompIso h f k g rfl rfl).hom.app n = (restrictCompIso h f n k g).hom :=
  IsCartesianCell.vcomp_ext
    (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl)
    (Category.id_comp _) (Category.id_comp _)
    ((restrictFunctorCompIso_hom_app_vcomp rfl rfl n).trans
      (restrictCompIso_hom_vcomp h f n k g).symm)

end CompIso

section Coherence

variable {a₃ b₃ a₂ b₂ a₁ b₁ a₀ b₀ : D}

variable (h₃ : a₃ ⟶ a₂) (h₂ : a₂ ⟶ a₁) (h₁ : a₁ ⟶ a₀) (k₃ : b₃ ⟶ b₂) (k₂ : b₂ ⟶ b₁)
  (k₁ : b₁ ⟶ b₀) (n : Loose a₀ b₀)

/-- Pasting with the three restriction cells determines the comparison along `h₃ ≫ h₂ ≫ h₁`
through `h₃` and `h₂ ≫ h₁`, followed by the restricted comparison through `h₂` and `h₁`. -/
private theorem comp_restrictMap_vcomp_restrictCell
    {A : Globular (restrict (h₃ ≫ h₂ ≫ h₁) n (k₃ ≫ k₂ ≫ k₁))
      (restrict h₃ (restrict (h₂ ≫ h₁) n (k₂ ≫ k₁)) k₃)}
    (hA : vcomp A (vcomp (restrictCell h₃ (restrict (h₂ ≫ h₁) n (k₂ ≫ k₁)) k₃)
        (restrictCell (h₂ ≫ h₁) n (k₂ ≫ k₁)) rfl rfl) (Category.id_comp _) (Category.id_comp _) =
      restrictCell (h₃ ≫ h₂ ≫ h₁) n (k₃ ≫ k₂ ≫ k₁))
    {B : Globular (restrict (h₂ ≫ h₁) n (k₂ ≫ k₁)) (restrict h₂ (restrict h₁ n k₁) k₂)}
    (hB : vcomp B (vcomp (restrictCell h₂ (restrict h₁ n k₁) k₂) (restrictCell h₁ n k₁) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) = restrictCell (h₂ ≫ h₁) n (k₂ ≫ k₁)) :
    vcomp (Globular.comp A (restrictMap h₃ k₃ B))
        (vcomp (restrictCell h₃ (restrict h₂ (restrict h₁ n k₁) k₂) k₃)
          (vcomp (restrictCell h₂ (restrict h₁ n k₁) k₂) (restrictCell h₁ n k₁) rfl rfl) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) =
      restrictCell (h₃ ≫ h₂ ≫ h₁) n (k₃ ≫ k₂ ≫ k₁) := by
  rw [Globular.comp_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (restrictMap h₃ k₃ B) _ _ (Category.id_comp h₃)
      (Category.id_comp k₃) rfl rfl rfl rfl (Category.id_comp _) (Category.id_comp _),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc _ B _ (Category.comp_id h₃) (Category.comp_id k₃)
      (Category.id_comp _) (Category.id_comp _) rfl rfl rfl rfl,
    hB, hA]

/-- Pasting with the three restriction cells determines the comparison along `h₃ ≫ h₂ ≫ h₁`
through `h₃ ≫ h₂` and `h₁`, followed by the comparison through `h₃` and `h₂`. -/
private theorem comp_vcomp_restrictCell
    {A : Globular (restrict (h₃ ≫ h₂ ≫ h₁) n (k₃ ≫ k₂ ≫ k₁))
      (restrict (h₃ ≫ h₂) (restrict h₁ n k₁) (k₃ ≫ k₂))}
    (hA : vcomp A (vcomp (restrictCell (h₃ ≫ h₂) (restrict h₁ n k₁) (k₃ ≫ k₂))
        (restrictCell h₁ n k₁) (Category.assoc _ _ _) (Category.assoc _ _ _))
        (Category.id_comp _) (Category.id_comp _) =
      restrictCell (h₃ ≫ h₂ ≫ h₁) n (k₃ ≫ k₂ ≫ k₁))
    {B : Globular (restrict (h₃ ≫ h₂) (restrict h₁ n k₁) (k₃ ≫ k₂))
      (restrict h₃ (restrict h₂ (restrict h₁ n k₁) k₂) k₃)}
    (hB : vcomp B (vcomp (restrictCell h₃ (restrict h₂ (restrict h₁ n k₁) k₂) k₃)
        (restrictCell h₂ (restrict h₁ n k₁) k₂) rfl rfl) (Category.id_comp _)
        (Category.id_comp _) = restrictCell (h₃ ≫ h₂) (restrict h₁ n k₁) (k₃ ≫ k₂)) :
    vcomp (Globular.comp A B)
        (vcomp (restrictCell h₃ (restrict h₂ (restrict h₁ n k₁) k₂) k₃)
          (vcomp (restrictCell h₂ (restrict h₁ n k₁) k₂) (restrictCell h₁ n k₁) rfl rfl) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) =
      restrictCell (h₃ ≫ h₂ ≫ h₁) n (k₃ ≫ k₂ ≫ k₁) := by
  rw [Globular.comp_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc _ _ (restrictCell h₁ n k₁) rfl rfl rfl rfl
      (Category.assoc _ _ _) (Category.assoc _ _ _) rfl rfl,
    ← PseudoDoubleCategory.vcomp_assoc B _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)
      (Category.assoc _ _ _) (Category.id_comp _) (Category.id_comp _),
    hB, hA]

/-- Associativity of the composition comparisons of restriction functors. -/
theorem restrictFunctorCompIso_hom_app_comp_map_hom_app (n : LooseHom a₀ b₀) :
    (restrictFunctorCompIso h₃ (h₂ ≫ h₁) k₃ (k₂ ≫ k₁) rfl rfl).hom.app n ≫
        (restrictFunctor h₃ k₃).map ((restrictFunctorCompIso h₂ h₁ k₂ k₁ rfl rfl).hom.app n) =
      (restrictFunctorCompIso (h₃ ≫ h₂) h₁ (k₃ ≫ k₂) k₁ (Category.assoc _ _ _)
          (Category.assoc _ _ _)).hom.app n ≫
        (restrictFunctorCompIso h₃ h₂ k₃ k₂ rfl rfl).hom.app ((restrictFunctor h₁ k₁).obj n) :=
  IsCartesianCell.vcomp_ext
    (vcomp (restrictCell h₃ (restrict h₂ (restrict h₁ n k₁) k₂) k₃)
      (vcomp (restrictCell h₂ (restrict h₁ n k₁) k₂) (restrictCell h₁ n k₁) rfl rfl) rfl rfl)
    (Category.id_comp _) (Category.id_comp _)
    ((comp_restrictMap_vcomp_restrictCell h₃ h₂ h₁ k₃ k₂ k₁ n
      (restrictFunctorCompIso_hom_app_vcomp rfl rfl n)
      (restrictFunctorCompIso_hom_app_vcomp rfl rfl n)).trans
    (comp_vcomp_restrictCell h₃ h₂ h₁ k₃ k₂ k₁ n
      (restrictFunctorCompIso_hom_app_vcomp _ _ n)
      (restrictFunctorCompIso_hom_app_vcomp rfl rfl _)).symm)

end Coherence

section Unitality

variable {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (n : Loose c d)

private theorem comp_restrictMap_restrictCell_id
    {C : Globular (restrict f n g) (restrict f (restrict (𝟙 c) n (𝟙 d)) g)}
    (hC : vcomp C (vcomp (restrictCell f (restrict (𝟙 c) n (𝟙 d)) g) (restrictCell (𝟙 c) n (𝟙 d))
        (Category.comp_id f) (Category.comp_id g)) (Category.id_comp f) (Category.id_comp g) =
      restrictCell f n g) :
    Globular.comp C (restrictMap f g (restrictCell (𝟙 c) n (𝟙 d))) = Globular.id _ :=
  IsCartesianCell.vcomp_ext (restrictCell f n g) (Category.id_comp f) (Category.id_comp g) (by
    rw [Globular.comp_vcomp, restrictMap_vcomp_restrictCell, hC, Globular.id_def,
      PseudoDoubleCategory.id_vcomp])

private theorem comp_restrictCell_id
    {C : Globular (restrict f n g) (restrict (𝟙 a) (restrict f n g) (𝟙 b))}
    (hC : vcomp C (vcomp (restrictCell (𝟙 a) (restrict f n g) (𝟙 b)) (restrictCell f n g)
        (Category.id_comp f) (Category.id_comp g)) (Category.id_comp f) (Category.id_comp g) =
      restrictCell f n g) :
    Globular.comp C (restrictCell (𝟙 a) (restrict f n g) (𝟙 b)) = Globular.id _ :=
  IsCartesianCell.vcomp_ext (restrictCell f n g) (Category.id_comp f) (Category.id_comp g) (by
    rw [Globular.comp_vcomp, hC, Globular.id_def, PseudoDoubleCategory.id_vcomp])

/-- Left unitality of the restriction comparisons: the comparison for `f ≫ 𝟙 = f` followed by
restriction of the identity comparison is the identity. -/
theorem restrictFunctorCompIso_hom_app_comp_map_restrictFunctorIdIso_hom_app
    (n : LooseHom c d) :
    (restrictFunctorCompIso f (𝟙 c) g (𝟙 d) (Category.comp_id f) (Category.comp_id g)).hom.app n ≫
        (restrictFunctor f g).map ((restrictFunctorIdIso c d).hom.app n) = 𝟙 _ := by
  rw [restrictFunctorIdIso_hom_app]
  exact comp_restrictMap_restrictCell_id f g n (restrictFunctorCompIso_hom_app_vcomp _ _ n)

/-- Right unitality of the restriction comparisons: the comparison for `𝟙 ≫ f = f` followed by
the identity comparison of the restricted arrow is the identity. -/
theorem restrictFunctorCompIso_hom_app_comp_restrictFunctorIdIso_hom_app
    (n : LooseHom c d) :
    (restrictFunctorCompIso (𝟙 a) f (𝟙 b) g (Category.id_comp f) (Category.id_comp g)).hom.app n ≫
        (restrictFunctorIdIso a b).hom.app ((restrictFunctor f g).obj n) = 𝟙 _ := by
  rw [restrictFunctorIdIso_hom_app]
  exact comp_restrictCell_id f g n (restrictFunctorCompIso_hom_app_vcomp _ _ n)

end Unitality

section Pseudofunctor

open CategoryTheory.Bicategory

variable (D) in
/-- Restriction as a pseudofunctor `(D × D)ᵒᵖ ⥤ Cat`: a pair of objects `(a, b)` goes to the
globular hom-category `LooseHom a b`, and a pair of tight arrows `(f, g)` to restriction along
`(f, g)`. The identity and composition isomorphisms are `IsEquipment.restrictFunctorIdIso` and
`IsEquipment.restrictFunctorCompIso`. -/
-- The body is exposed so that the hom-categories and the functors of the pseudofunctor are
-- definitionally `LooseHom a b` and `restrictFunctor f g`, as needed to state their formulas.
@[expose]
noncomputable def restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun S ↦ Cat.of (LooseHom S.unop.1 S.unop.2))
    (fun f ↦ restrictFunctor f.unop.1 f.unop.2)
    (fun S ↦ restrictFunctorIdIso S.unop.1 S.unop.2)
    (fun f g _ hfg ↦ restrictFunctorCompIso g.unop.1 f.unop.1 g.unop.2 f.unop.2
      (by rw [← hfg]; rfl) (by rw [← hfg]; rfl))
    (fun f g h _ _ _ hfg hgh hfgh n ↦ by
      subst hfg hgh hfgh
      exact restrictFunctorCompIso_hom_app_comp_map_hom_app h.unop.1 g.unop.1 f.unop.1
        h.unop.2 g.unop.2 f.unop.2 n)
    (fun f n ↦ restrictFunctorCompIso_hom_app_comp_map_restrictFunctorIdIso_hom_app
      f.unop.1 f.unop.2 n)
    (fun f n ↦ restrictFunctorCompIso_hom_app_comp_restrictFunctorIdIso_hom_app
      f.unop.1 f.unop.2 n)

/-- The hom-category of `IsEquipment.restrictPseudofunctor` at `(a, b)` is `LooseHom a b`. -/
@[simp]
theorem restrictPseudofunctor_obj (S : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctor D).obj S = Cat.of (LooseHom S.as.unop.1 S.as.unop.2) := (rfl)

/-- The functor of `IsEquipment.restrictPseudofunctor` at `(f, g)` is restriction along
`(f, g)`. -/
@[simp]
theorem restrictPseudofunctor_map_toFunctor {S T : LocallyDiscrete (D × D)ᵒᵖ} (f : S ⟶ T) :
    ((restrictPseudofunctor D).map f).toFunctor = restrictFunctor f.as.unop.1 f.as.unop.2 :=
  (rfl)

/-- The identity comparison of `IsEquipment.restrictPseudofunctor` is
`IsEquipment.restrictFunctorIdIso`. -/
@[simp]
theorem restrictPseudofunctor_mapId_hom_toNatTrans_app (S : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    ((restrictPseudofunctor D).mapId S).hom.toNatTrans.app n =
      (restrictFunctorIdIso S.as.unop.1 S.as.unop.2).hom.app n :=
  (rfl)

/-- The inverse identity comparison of `IsEquipment.restrictPseudofunctor` is the inverse of
`IsEquipment.restrictFunctorIdIso`. -/
@[simp]
theorem restrictPseudofunctor_mapId_inv_toNatTrans_app (S : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    ((restrictPseudofunctor D).mapId S).inv.toNatTrans.app n =
      (restrictFunctorIdIso S.as.unop.1 S.as.unop.2).inv.app n :=
  (rfl)

/-- The composition comparison of `IsEquipment.restrictPseudofunctor` is
`IsEquipment.restrictFunctorCompIso`. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_hom_toNatTrans_app {S T U : LocallyDiscrete (D × D)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    ((restrictPseudofunctor D).mapComp' f g fg hfg).hom.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2
        (f' := fg.as.unop.1) (g' := fg.as.unop.2) (by rw [← hfg]; rfl)
        (by rw [← hfg]; rfl)).hom.app n := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The inverse composition comparison of `IsEquipment.restrictPseudofunctor` is the inverse of
`IsEquipment.restrictFunctorCompIso`. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_inv_toNatTrans_app {S T U : LocallyDiscrete (D × D)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    ((restrictPseudofunctor D).mapComp' f g fg hfg).inv.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2
        (f' := fg.as.unop.1) (g' := fg.as.unop.2) (by rw [← hfg]; rfl)
        (by rw [← hfg]; rfl)).inv.app n := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

end Pseudofunctor

section ExtendCompIso

variable {a₀ b₀ a₁ b₁ a₂ b₂ : D} {f : a₀ ⟶ a₁} {h : a₁ ⟶ a₂} {g : b₀ ⟶ b₁} {k : b₁ ⟶ b₂}
  {f' : a₀ ⟶ a₂} {g' : b₀ ⟶ b₂}

/-- Sliding a globular cell through a composite of two extension cells: pasting the composite
extension cell with the cell extended twice agrees with pasting the cell itself with the composite
extension cell. -/
theorem vcomp_extendMap_extendMap (hf : f ≫ h = f') (hg : g ≫ k = g')
    {m m' : Loose a₀ b₀} (α : Globular m m') :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg)
        (extendMap h k (extendMap f g α)) (Category.comp_id f') (Category.comp_id g') =
      vcomp α (vcomp (extendCell f m' g) (extendCell h (extend f m' g) k) hf hg)
        (Category.id_comp f') (Category.id_comp g') := by
  subst hf hg
  rw [PseudoDoubleCategory.vcomp_assoc _ _ _ rfl rfl (Category.comp_id h) (Category.comp_id k),
    extendCell_vcomp_extendMap,
    ← PseudoDoubleCategory.vcomp_assoc _ _ _ (Category.comp_id f) (Category.comp_id g)
      (Category.id_comp h) (Category.id_comp k),
    extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc _ _ _ (Category.id_comp f) (Category.id_comp g) rfl rfl]

/-- The component at `m` of the comparison between extension along a composite and iterated
extension, for arbitrary composite frames. -/
private noncomputable def extendCompIsoAux (hf : f ≫ h = f') (hg : g ≫ k = g')
    (m : Loose a₀ b₀) : GlobularIso (extend f' m g') (extend h (extend f m g) k) :=
  Extension.compIso (Extension.ofIsOpcartesianCell (extendCell f m g))
    (Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k) :
      Extension h (extend f m g) k)
    (Extension.ofIsOpcartesianCell (extendCell f' m g')) hf hg

private theorem extendCell_vcomp_extendCompIsoAux_hom (hf : f ≫ h = f') (hg : g ≫ k = g')
    (m : Loose a₀ b₀) :
    vcomp (extendCell f' m g') (extendCompIsoAux hf hg m).hom
        (Category.comp_id f') (Category.comp_id g') =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg :=
  Extension.cell_vcomp_compIso_hom (Extension.ofIsOpcartesianCell (extendCell f m g))
    (Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k) :
      Extension h (extend f m g) k)
    (Extension.ofIsOpcartesianCell (extendCell f' m g')) hf hg

private theorem extendCell_vcomp_extendCompIsoAux_inv (hf : f ≫ h = f') (hg : g ≫ k = g')
    (m : Loose a₀ b₀) :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg)
        (extendCompIsoAux hf hg m).inv (Category.comp_id f') (Category.comp_id g') =
      extendCell f' m g' :=
  Extension.cell_vcomp_compIso_inv (Extension.ofIsOpcartesianCell (extendCell f m g))
    (Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k) :
      Extension h (extend f m g) k)
    (Extension.ofIsOpcartesianCell (extendCell f' m g')) hf hg

private theorem extendCompIsoAux_naturality (hf : f ≫ h = f') (hg : g ≫ k = g')
    {m m' : Loose a₀ b₀} (α : Globular m m') :
    Globular.comp (extendMap f' g' α) (extendCompIsoAux hf hg m').hom =
      Globular.comp (extendCompIsoAux hf hg m).hom (extendMap h k (extendMap f g α)) := by
  refine IsOpcartesianCell.vcomp_ext (extendCell f' m g')
    (Category.comp_id f') (Category.comp_id g') ?_
  rw [Globular.vcomp_comp, Globular.vcomp_comp, extendCell_vcomp_extendMap,
    extendCell_vcomp_extendCompIsoAux_hom, vcomp_extendMap_extendMap, Globular.vcomp_assoc,
    extendCell_vcomp_extendCompIsoAux_hom]

variable (f h g k) in
/-- Extension along `(f', g')` is extension along `(f, g)` followed by extension along `(h, k)`,
whenever `f ≫ h = f'` and `g ≫ k = g'`. The component at `m` is the unique globular isomorphism
compatible with the extension cells, see
`IsEquipment.extendCell_vcomp_extendFunctorCompIso_hom_app`. -/
noncomputable def extendFunctorCompIso (hf : f ≫ h = f') (hg : g ≫ k = g') :
    extendFunctor f' g' ≅ extendFunctor f g ⋙ extendFunctor h k :=
  NatIso.ofComponents (fun m ↦ (extendCompIsoAux hf hg m).toIso)
    (fun α ↦ by
      simp only [Functor.comp_map, extendFunctor_map, GlobularIso.toIso_hom]
      exact (LooseHom.comp_def _ _).trans (((Globular.comp_def _ _).symm.trans
        (extendCompIsoAux_naturality hf hg α)).trans
          ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm)))

/-- The composition comparison is the unique globular cell turning the extension cell along the
composite frames into the composite of the two extension cells. -/
@[simp]
theorem extendCell_vcomp_extendFunctorCompIso_hom_app (hf : f ≫ h = f') (hg : g ≫ k = g')
    (m : LooseHom a₀ b₀) :
    vcomp (extendCell f' m g') ((extendFunctorCompIso f h g k hf hg).hom.app m)
        (Category.comp_id f') (Category.comp_id g') =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg := by
  -- Match the component through the dependent functor-object types.
  erw [extendFunctorCompIso, NatIso.ofComponents_hom_app _ _ m, GlobularIso.toIso_hom]
  exact extendCell_vcomp_extendCompIsoAux_hom hf hg m

/-- The inverse composition comparison turns the composite of the two extension cells into the
extension cell along the composite frames. -/
@[simp]
theorem extendCell_vcomp_extendFunctorCompIso_inv_app (hf : f ≫ h = f') (hg : g ≫ k = g')
    (m : LooseHom a₀ b₀) :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg)
        ((extendFunctorCompIso f h g k hf hg).inv.app m)
        (Category.comp_id f') (Category.comp_id g') =
      extendCell f' m g' := by
  -- Match the component through the dependent functor-object types.
  erw [extendFunctorCompIso, NatIso.ofComponents_inv_app _ _ m, GlobularIso.toIso_inv]
  exact extendCell_vcomp_extendCompIsoAux_inv hf hg m

variable (f h g k) in
/-- For the definitional composite frames, the composition comparison is `extendCompIso`. -/
theorem extendFunctorCompIso_hom_app_eq (m : LooseHom a₀ b₀) :
    (extendFunctorCompIso f h g k rfl rfl).hom.app m = (extendCompIso f h m g k).hom :=
  IsOpcartesianCell.vcomp_ext (extendCell (f ≫ h) m (g ≫ k))
    (Category.comp_id _) (Category.comp_id _)
    ((extendCell_vcomp_extendFunctorCompIso_hom_app rfl rfl m).trans
      (extendCell_vcomp_extendCompIso_hom f h m g k).symm)

end ExtendCompIso

section ExtendCoherence

variable {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : D} (p₁ : a₀ ⟶ a₁) (p₂ : a₁ ⟶ a₂) (p₃ : a₂ ⟶ a₃)
  (q₁ : b₀ ⟶ b₁) (q₂ : b₁ ⟶ b₂) (q₃ : b₂ ⟶ b₃) (m : Loose a₀ b₀)

/-- Pasting with the extension cell along `(p₁ ≫ p₂) ≫ p₃` determines the comparison through
`p₁ ≫ p₂` and `p₃`, followed by the extended comparison through `p₁` and `p₂`. -/
private theorem extendCell_vcomp_comp_extendMap
    {A : Globular (extend ((p₁ ≫ p₂) ≫ p₃) m ((q₁ ≫ q₂) ≫ q₃))
      (extend p₃ (extend (p₁ ≫ p₂) m (q₁ ≫ q₂)) q₃)}
    (hA : vcomp (extendCell ((p₁ ≫ p₂) ≫ p₃) m ((q₁ ≫ q₂) ≫ q₃)) A (Category.comp_id _)
        (Category.comp_id _) =
      vcomp (extendCell (p₁ ≫ p₂) m (q₁ ≫ q₂)) (extendCell p₃ (extend (p₁ ≫ p₂) m (q₁ ≫ q₂)) q₃)
        rfl rfl)
    {B : Globular (extend (p₁ ≫ p₂) m (q₁ ≫ q₂)) (extend p₂ (extend p₁ m q₁) q₂)}
    (hB : vcomp (extendCell (p₁ ≫ p₂) m (q₁ ≫ q₂)) B (Category.comp_id _) (Category.comp_id _) =
      vcomp (extendCell p₁ m q₁) (extendCell p₂ (extend p₁ m q₁) q₂) rfl rfl) :
    vcomp (extendCell ((p₁ ≫ p₂) ≫ p₃) m ((q₁ ≫ q₂) ≫ q₃)) (Globular.comp A (extendMap p₃ q₃ B))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp (extendCell p₁ m q₁) (extendCell p₂ (extend p₁ m q₁) q₂) rfl rfl)
        (extendCell p₃ (extend p₂ (extend p₁ m q₁) q₂) q₃) rfl rfl := by
  rw [Globular.vcomp_comp, hA,
    PseudoDoubleCategory.vcomp_assoc _ _ (extendMap p₃ q₃ B) rfl rfl (Category.comp_id p₃)
      (Category.comp_id q₃) (Category.comp_id _) (Category.comp_id _) rfl rfl,
    extendCell_vcomp_extendMap,
    ← PseudoDoubleCategory.vcomp_assoc _ B _ (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp p₃) (Category.id_comp q₃) rfl rfl rfl rfl,
    hB]

/-- Pasting with the extension cell along `(p₁ ≫ p₂) ≫ p₃` determines the comparison through
`p₁` and `p₂ ≫ p₃`, followed by the comparison through `p₂` and `p₃`. -/
private theorem extendCell_vcomp_comp
    {A : Globular (extend ((p₁ ≫ p₂) ≫ p₃) m ((q₁ ≫ q₂) ≫ q₃))
      (extend (p₂ ≫ p₃) (extend p₁ m q₁) (q₂ ≫ q₃))}
    (hA : vcomp (extendCell ((p₁ ≫ p₂) ≫ p₃) m ((q₁ ≫ q₂) ≫ q₃)) A (Category.comp_id _)
        (Category.comp_id _) =
      vcomp (extendCell p₁ m q₁) (extendCell (p₂ ≫ p₃) (extend p₁ m q₁) (q₂ ≫ q₃))
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
    {B : Globular (extend (p₂ ≫ p₃) (extend p₁ m q₁) (q₂ ≫ q₃))
      (extend p₃ (extend p₂ (extend p₁ m q₁) q₂) q₃)}
    (hB : vcomp (extendCell (p₂ ≫ p₃) (extend p₁ m q₁) (q₂ ≫ q₃)) B (Category.comp_id _)
        (Category.comp_id _) =
      vcomp (extendCell p₂ (extend p₁ m q₁) q₂) (extendCell p₃ (extend p₂ (extend p₁ m q₁) q₂) q₃)
        rfl rfl) :
    vcomp (extendCell ((p₁ ≫ p₂) ≫ p₃) m ((q₁ ≫ q₂) ≫ q₃)) (Globular.comp A B)
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp (extendCell p₁ m q₁) (extendCell p₂ (extend p₁ m q₁) q₂) rfl rfl)
        (extendCell p₃ (extend p₂ (extend p₁ m q₁) q₂) q₃) rfl rfl := by
  rw [Globular.vcomp_comp, hA,
    PseudoDoubleCategory.vcomp_assoc _ _ B (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm,
    hB, ← PseudoDoubleCategory.vcomp_assoc _ _ _ rfl rfl rfl rfl rfl rfl
      (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm]

/-- Associativity of the composition comparisons of extension functors. -/
theorem extendFunctorCompIso_hom_app_comp_map_hom_app (m : LooseHom a₀ b₀) :
    (extendFunctorCompIso (p₁ ≫ p₂) p₃ (q₁ ≫ q₂) q₃ rfl rfl).hom.app m ≫
        (extendFunctor p₃ q₃).map ((extendFunctorCompIso p₁ p₂ q₁ q₂ rfl rfl).hom.app m) =
      (extendFunctorCompIso p₁ (p₂ ≫ p₃) q₁ (q₂ ≫ q₃) (Category.assoc _ _ _).symm
          (Category.assoc _ _ _).symm).hom.app m ≫
        (extendFunctorCompIso p₂ p₃ q₂ q₃ rfl rfl).hom.app ((extendFunctor p₁ q₁).obj m) :=
  IsOpcartesianCell.vcomp_ext (extendCell ((p₁ ≫ p₂) ≫ p₃) m ((q₁ ≫ q₂) ≫ q₃))
    (Category.comp_id _) (Category.comp_id _)
    ((extendCell_vcomp_comp_extendMap p₁ p₂ p₃ q₁ q₂ q₃ m
      (extendCell_vcomp_extendFunctorCompIso_hom_app rfl rfl m)
      (extendCell_vcomp_extendFunctorCompIso_hom_app rfl rfl m)).trans
    (extendCell_vcomp_comp p₁ p₂ p₃ q₁ q₂ q₃ m
      (extendCell_vcomp_extendFunctorCompIso_hom_app _ _ m)
      (extendCell_vcomp_extendFunctorCompIso_hom_app rfl rfl _)).symm)

end ExtendCoherence

section ExtendUnitality

variable {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : Loose a b)

private theorem comp_extendMap_id
    {C : Globular (extend f m g) (extend f (extend (𝟙 a) m (𝟙 b)) g)}
    (hC : vcomp (extendCell f m g) C (Category.comp_id f) (Category.comp_id g) =
      vcomp (extendCell (𝟙 a) m (𝟙 b)) (extendCell f (extend (𝟙 a) m (𝟙 b)) g)
        (Category.id_comp f) (Category.id_comp g))
    {ι : Globular (extend (𝟙 a) m (𝟙 b)) m}
    (hι : vcomp (extendCell (𝟙 a) m (𝟙 b)) ι (Category.id_comp _) (Category.id_comp _) =
      cellId m) :
    Globular.comp C (extendMap f g ι) = Globular.id _ :=
  IsOpcartesianCell.vcomp_ext (extendCell f m g) (Category.comp_id f) (Category.comp_id g) (by
    rw [Globular.vcomp_comp, hC,
      PseudoDoubleCategory.vcomp_assoc _ _ (extendMap f g ι) (Category.id_comp f)
        (Category.id_comp g) (Category.comp_id f) (Category.comp_id g) (Category.comp_id f)
        (Category.comp_id g) (Category.id_comp f) (Category.id_comp g),
      extendCell_vcomp_extendMap, ← Globular.comp_vcomp, Globular.comp_def, hι,
      PseudoDoubleCategory.id_vcomp, Globular.id_def, PseudoDoubleCategory.vcomp_id])

private theorem comp_id_of_extendCell_vcomp
    {C : Globular (extend f m g) (extend (𝟙 c) (extend f m g) (𝟙 d))}
    (hC : vcomp (extendCell f m g) C (Category.comp_id f) (Category.comp_id g) =
      vcomp (extendCell f m g) (extendCell (𝟙 c) (extend f m g) (𝟙 d))
        (Category.comp_id f) (Category.comp_id g))
    {ι : Globular (extend (𝟙 c) (extend f m g) (𝟙 d)) (extend f m g)}
    (hι : vcomp (extendCell (𝟙 c) (extend f m g) (𝟙 d)) ι (Category.id_comp _)
      (Category.id_comp _) = cellId _) :
    Globular.comp C ι = Globular.id _ :=
  IsOpcartesianCell.vcomp_ext (extendCell f m g) (Category.comp_id f) (Category.comp_id g) (by
    rw [Globular.vcomp_comp, hC, ← Globular.vcomp_comp, Globular.comp_def, hι, Globular.id_def])

/-- Left unitality of the extension comparisons: the comparison for `𝟙 ≫ f = f` followed by
extension of the inverse identity comparison is the identity. -/
theorem extendFunctorCompIso_hom_app_comp_map_extendFunctorIdIso_inv_app (m : LooseHom a b) :
    (extendFunctorCompIso (𝟙 a) f (𝟙 b) g (Category.id_comp f) (Category.id_comp g)).hom.app m ≫
        (extendFunctor f g).map ((extendFunctorIdIso a b).inv.app m) = 𝟙 _ :=
  comp_extendMap_id f g m (extendCell_vcomp_extendFunctorCompIso_hom_app _ _ m)
    (by
      have := (extendFunctorIdIso a b).hom_inv_id_app m
      rw [LooseHom.comp_def, LooseHom.id_def, extendFunctorIdIso_hom_app] at this
      exact this)

/-- Right unitality of the extension comparisons: the comparison for `f ≫ 𝟙 = f` followed by
the inverse identity comparison of the extended arrow is the identity. -/
theorem extendFunctorCompIso_hom_app_comp_extendFunctorIdIso_inv_app (m : LooseHom a b) :
    (extendFunctorCompIso f (𝟙 c) g (𝟙 d) (Category.comp_id f) (Category.comp_id g)).hom.app m ≫
        (extendFunctorIdIso c d).inv.app ((extendFunctor f g).obj m) = 𝟙 _ :=
  comp_id_of_extendCell_vcomp f g m (extendCell_vcomp_extendFunctorCompIso_hom_app _ _ m)
    (by
      have := (extendFunctorIdIso c d).hom_inv_id_app ((extendFunctor f g).obj m)
      rw [LooseHom.comp_def, LooseHom.id_def, extendFunctorIdIso_hom_app] at this
      exact this)

end ExtendUnitality

section ExtendPseudofunctor

open CategoryTheory.Bicategory

variable (D) in
/-- Extension as a pseudofunctor `D × D ⥤ Cat`: a pair of objects `(a, b)` goes to the globular
hom-category `LooseHom a b`, and a pair of tight arrows `(f, g)` to extension along `(f, g)`.
The identity and composition isomorphisms are the inverse of
`IsEquipment.extendFunctorIdIso` and `IsEquipment.extendFunctorCompIso`. -/
-- The body is exposed so that the hom-categories and the functors of the pseudofunctor are
-- definitionally `LooseHom a b` and `extendFunctor f g`, as needed to state their formulas.
@[expose]
noncomputable def extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun S ↦ Cat.of (LooseHom S.1 S.2))
    (fun f ↦ extendFunctor f.1 f.2)
    (fun S ↦ (extendFunctorIdIso S.1 S.2).symm)
    (fun f g _ hfg ↦ extendFunctorCompIso f.1 g.1 f.2 g.2 (by rw [← hfg]; rfl)
      (by rw [← hfg]; rfl))
    (fun f g h _ _ _ hfg hgh hfgh m ↦ by
      subst hfg hgh hfgh
      exact extendFunctorCompIso_hom_app_comp_map_hom_app f.1 g.1 h.1 f.2 g.2 h.2 m)
    (fun f m ↦ extendFunctorCompIso_hom_app_comp_map_extendFunctorIdIso_inv_app f.1 f.2 m)
    (fun f m ↦ extendFunctorCompIso_hom_app_comp_extendFunctorIdIso_inv_app f.1 f.2 m)

/-- The hom-category of `IsEquipment.extendPseudofunctor` at `(a, b)` is `LooseHom a b`. -/
@[simp]
theorem extendPseudofunctor_obj (S : LocallyDiscrete (D × D)) :
    (extendPseudofunctor D).obj S = Cat.of (LooseHom S.as.1 S.as.2) := (rfl)

/-- The functor of `IsEquipment.extendPseudofunctor` at `(f, g)` is extension along `(f, g)`. -/
@[simp]
theorem extendPseudofunctor_map_toFunctor {S T : LocallyDiscrete (D × D)} (f : S ⟶ T) :
    ((extendPseudofunctor D).map f).toFunctor = extendFunctor f.as.1 f.as.2 :=
  (rfl)

/-- The identity comparison of `IsEquipment.extendPseudofunctor` is the inverse of
`IsEquipment.extendFunctorIdIso`. -/
@[simp]
theorem extendPseudofunctor_mapId_hom_toNatTrans_app (S : LocallyDiscrete (D × D))
    (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapId S).hom.toNatTrans.app m =
      (extendFunctorIdIso S.as.1 S.as.2).inv.app m :=
  (rfl)

/-- The inverse identity comparison of `IsEquipment.extendPseudofunctor` is
`IsEquipment.extendFunctorIdIso`. -/
@[simp]
theorem extendPseudofunctor_mapId_inv_toNatTrans_app (S : LocallyDiscrete (D × D))
    (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapId S).inv.toNatTrans.app m =
      (extendFunctorIdIso S.as.1 S.as.2).hom.app m :=
  (rfl)

/-- The composition comparison of `IsEquipment.extendPseudofunctor` is
`IsEquipment.extendFunctorCompIso`. -/
@[simp]
theorem extendPseudofunctor_mapComp'_hom_toNatTrans_app {S T U : LocallyDiscrete (D × D)}
    (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg) (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapComp' f g fg hfg).hom.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2 (f' := fg.as.1) (g' := fg.as.2)
        (by rw [← hfg]; rfl) (by rw [← hfg]; rfl)).hom.app m := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The inverse composition comparison of `IsEquipment.extendPseudofunctor` is the inverse of
`IsEquipment.extendFunctorCompIso`. -/
@[simp]
theorem extendPseudofunctor_mapComp'_inv_toNatTrans_app {S T U : LocallyDiscrete (D × D)}
    (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg) (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapComp' f g fg hfg).inv.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2 (f' := fg.as.1) (g' := fg.as.2)
        (by rw [← hfg]; rfl) (by rw [← hfg]; rfl)).inv.app m := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

end ExtendPseudofunctor

section Fiber

open LooseArrow

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the identity comparison of restriction is the identity comparison of the
restriction cleavage. -/
theorem srcTgtCleavage_pullbackId_app (a b : D) (n : LooseHom a b) :
    (srcTgtCleavage.pullbackId (a, b)).app ((looseHomToFiber a b).obj n) =
      (looseHomToFiber a b).mapIso ((restrictFunctorIdIso a b).app n) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  rw [Iso.app_hom, Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app, Functor.mapIso_hom,
    Iso.app_hom, restrictFunctorIdIso_hom_app]
  rfl

variable {a₂ b₂ a₁ b₁ a₀ b₀ : D} (h : a₂ ⟶ a₁) (f : a₁ ⟶ a₀) (k : b₂ ⟶ b₁) (g : b₁ ⟶ b₀)
  {f' : a₂ ⟶ a₀} {g' : b₂ ⟶ b₀}

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the composition comparison of restriction is the composition comparison
of the restriction cleavage. -/
theorem srcTgtCleavage_pullbackComp'_app (hf : h ≫ f = f') (hg : k ≫ g = g')
    (n : LooseHom a₀ b₀) :
    (srcTgtCleavage.pullbackComp' (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
        (CategoryTheory.Prod.mkHom f' g') (by rw [← hf, ← hg]; rfl)).app
        ((looseHomToFiber a₀ b₀).obj n) =
      (looseHomToFiber a₂ b₂).mapIso ((restrictFunctorCompIso h f k g hf hg).app n) := by
  subst hf hg
  apply Iso.ext
  have := srcTgtCleavage.isCartesian_hom_comp_hom (CategoryTheory.Prod.mkHom h k)
    (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom (h ≫ f) (k ≫ g)) rfl
    ((looseHomToFiber a₀ b₀).obj n)
  apply Functor.Fiber.hom_ext_of_isCartesian (CategoryTheory.Prod.mkHom (h ≫ f) (k ≫ g))
    (srcTgtCleavage.hom (CategoryTheory.Prod.mkHom h k)
        (srcTgtCleavage.obj (CategoryTheory.Prod.mkHom f g) ((looseHomToFiber a₀ b₀).obj n)) ≫
      srcTgtCleavage.hom (CategoryTheory.Prod.mkHom f g) ((looseHomToFiber a₀ b₀).obj n))
  rw [Iso.app_hom, Functor.Cleavage.pullbackComp'_hom_app_fac]
  simp only [Functor.mapIso_hom, Iso.app_hom, looseHomToFiber_map]
  -- The canonical fiber inclusions and the two chosen lifts reduce to triples, whose
  -- composite is the pasting equation characterizing the composition comparison.
  exact ((mk_comp_mk_eq_mk_iff
    (X := ⟨a₂, b₂, restrict (h ≫ f) n (k ≫ g)⟩)
    (Y := ⟨a₂, b₂, restrict h (restrict f n g) k⟩) (Z := ⟨a₀, b₀, n⟩)
    (α := (restrictFunctorCompIso h f k g rfl rfl).hom.app n)
    (β := vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl)
    (θ := restrictCell (h ≫ f) n (k ≫ g))
    (Category.id_comp _) (Category.id_comp _)).mpr
      (restrictFunctorCompIso_hom_app_vcomp rfl rfl n)).symm

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the identity comparisons of `IsEquipment.restrictPseudofunctor` are those
of the pseudofunctor of fibers of the restriction cleavage. -/
theorem looseHomToFiber_map_restrictPseudofunctor_mapId_hom_app
    (S : LocallyDiscrete (D × D)ᵒᵖ) (n : LooseHom S.as.unop.1 S.as.unop.2) :
    (looseHomToFiber _ _).map (((restrictPseudofunctor D).mapId S).hom.toNatTrans.app n) =
      (srcTgtCleavage.pseudofunctor.mapId S).hom.toNatTrans.app ((looseHomToFiber _ _).obj n) := by
  rw [restrictPseudofunctor_mapId_hom_toNatTrans_app]
  -- The identity comparison of the pseudofunctor of a cleavage is, componentwise and by
  -- definition, the identity comparison `pullbackId` of the cleavage.
  exact (congrArg Iso.hom (srcTgtCleavage_pullbackId_app S.as.unop.1 S.as.unop.2 n)).symm

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the composition comparisons of `IsEquipment.restrictPseudofunctor` are
those of the pseudofunctor of fibers of the restriction cleavage. -/
theorem looseHomToFiber_map_restrictPseudofunctor_mapComp'_hom_app
    {S T U : LocallyDiscrete (D × D)ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    (looseHomToFiber _ _).map
        (((restrictPseudofunctor D).mapComp' f g fg hfg).hom.toNatTrans.app n) =
      (srcTgtCleavage.pseudofunctor.mapComp' f g fg hfg).hom.toNatTrans.app
        ((looseHomToFiber _ _).obj n) := by
  rw [restrictPseudofunctor_mapComp'_hom_toNatTrans_app,
    Functor.Cleavage.pseudofunctor_mapComp'_hom_toNatTrans_app]
  exact (congrArg Iso.hom (srcTgtCleavage_pullbackComp'_app g.as.unop.1 f.as.unop.1
    g.as.unop.2 f.as.unop.2 (f' := fg.as.unop.1) (g' := fg.as.unop.2) (by rw [← hfg]; rfl)
    (by rw [← hfg]; rfl) n)).symm

end Fiber

end TauCeti.IsEquipment
