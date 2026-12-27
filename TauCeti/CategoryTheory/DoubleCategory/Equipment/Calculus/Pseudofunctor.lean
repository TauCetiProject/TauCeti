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

* `IsEquipment.srcTgtCleavage_pullbackId_app`, `IsEquipment.srcTgtCleavage_pullbackComp'_app`,
  `IsEquipment.srcTgtCocleavage_pushforwardId_app` and
  `IsEquipment.srcTgtCocleavage_pushforwardComp'_app`: under the functor
  `LooseArrow.looseHomToFiber` from the globular hom-categories to the fibers of the
  source–target functor, the identity and composition comparisons of restriction (resp.
  extension) are those of the restriction cleavage `IsEquipment.srcTgtCleavage` (resp. the
  extension cocleavage `IsEquipment.srcTgtCocleavage`).
* `IsEquipment.restrictFunctorCompIso_hom_app_comp_map_hom_app` and
  `IsEquipment.extendFunctorCompIso_hom_app_comp_map_hom_app`: associativity of the composition
  comparisons; the unitality statements follow them.
* `IsEquipment.looseHomToFiber_map_restrictPseudofunctor_mapId_hom_app` and
  `IsEquipment.looseHomToFiber_map_restrictPseudofunctor_mapComp'_hom_app`: under the
  equivalence `LooseArrow.fiberEquivLooseHom` between the fibers of the source–target functor and
  the globular hom-categories, whose inverse functor is `LooseArrow.looseHomToFiber`, the
  comparisons of `IsEquipment.restrictPseudofunctor` are those of the pseudofunctor of fibers
  `Functor.Cleavage.pseudofunctor` of the restriction cleavage `IsEquipment.srcTgtCleavage`.
  The two pseudofunctors land in categories of different universe levels, so the identification
  is stated componentwise.
* `IsEquipment.looseHomToFiber_map_extendPseudofunctor_mapId_hom_app` and
  `IsEquipment.looseHomToFiber_map_extendPseudofunctor_mapComp'_hom_app`: dually, the
  comparisons of `IsEquipment.extendPseudofunctor` are those of the pseudofunctor of fibers
  `Functor.Cocleavage.pseudofunctor` of the extension cocleavage `IsEquipment.srcTgtCocleavage`.

## Implementation notes

The composition comparisons take the composite tight arrows as separate arguments together with
equations `h ≫ f = f'` and `k ≫ g = g'`, matching the flexible composition data of
`LocallyDiscrete.mkCatPseudofunctor`. After substituting these equations, each component is the
canonical comparison `IsEquipment.restrictCompIso` (resp. `IsEquipment.extendCompIso`).

The associativity and unitality equations are not proved again: the faithful functor
`LooseArrow.looseHomToFiber` carries them to the coherence laws of the restriction cleavage
(resp. extension cocleavage), such as
`Functor.Cleavage.pullbackComp'_hom_app_map_pullbackComp'_hom_app`.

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

variable (h f k g) in
/-- Restriction along `(f', g')` is restriction along `(f, g)` followed by restriction along
`(h, k)`, whenever `h ≫ f = f'` and `k ≫ g = g'`. After substituting the frame equations, the
component at `n` is `IsEquipment.restrictCompIso`, see
`IsEquipment.restrictFunctorCompIso_hom_app_eq`. -/
noncomputable def restrictFunctorCompIso (hf : h ≫ f = f') (hg : k ≫ g = g') :
    restrictFunctor f' g' ≅ restrictFunctor f g ⋙ restrictFunctor h k := by
  subst hf hg
  exact NatIso.ofComponents (fun n ↦ (restrictCompIso h f n k g).toIso)
    (fun α ↦ by
      simp only [Functor.comp_map, restrictFunctor_map, GlobularIso.toIso_hom]
      exact (LooseHom.comp_def _ _).trans (((Globular.comp_def _ _).symm.trans
        (restrictCompIso_naturality h f k g α)).trans
          ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm)))

/-- For the definitional composite frames, the composition comparison is `restrictCompIso`. -/
@[simp]
theorem restrictFunctorCompIso_hom_app_eq (n : LooseHom a₀ b₀) :
    (restrictFunctorCompIso h f k g rfl rfl).hom.app n = (restrictCompIso h f n k g).hom :=
  GlobularIso.toIso_hom _

/-- For the definitional composite frames, the inverse composition comparison is the inverse of
`restrictCompIso`. -/
@[simp]
theorem restrictFunctorCompIso_inv_app_eq (n : LooseHom a₀ b₀) :
    (restrictFunctorCompIso h f k g rfl rfl).inv.app n = (restrictCompIso h f n k g).inv :=
  GlobularIso.toIso_inv _

/-- Pasting the composition comparison with the composite of the two restriction cells gives
the restriction cell along the composite frames. -/
@[simp]
theorem restrictFunctorCompIso_hom_app_vcomp (hf : h ≫ f = f') (hg : k ≫ g = g')
    (n : LooseHom a₀ b₀) :
    vcomp ((restrictFunctorCompIso h f k g hf hg).hom.app n)
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg)
        (Category.id_comp f') (Category.id_comp g') =
      restrictCell f' n g' := by
  subst hf hg
  rw [restrictFunctorCompIso_hom_app_eq]
  exact restrictCompIso_hom_vcomp h f n k g

/-- The inverse composition comparison turns the restriction cell along the composite frames
into the composite of the two restriction cells. -/
@[simp]
theorem restrictFunctorCompIso_inv_app_vcomp (hf : h ≫ f = f') (hg : k ≫ g = g')
    (n : LooseHom a₀ b₀) :
    vcomp ((restrictFunctorCompIso h f k g hf hg).inv.app n) (restrictCell f' n g')
        (Category.id_comp f') (Category.id_comp g') =
      vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg := by
  subst hf hg
  rw [restrictFunctorCompIso_inv_app_eq]
  exact restrictCompIso_inv_vcomp h f n k g

end CompIso

section ExtendCompIso

variable {a₀ b₀ a₁ b₁ a₂ b₂ : D} {f : a₀ ⟶ a₁} {h : a₁ ⟶ a₂} {g : b₀ ⟶ b₁} {k : b₁ ⟶ b₂}
  {f' : a₀ ⟶ a₂} {g' : b₀ ⟶ b₂}

variable (f h g k) in
/-- Extension along `(f', g')` is extension along `(f, g)` followed by extension along `(h, k)`,
whenever `f ≫ h = f'` and `g ≫ k = g'`. After substituting the frame equations, the component at
`m` is `IsEquipment.extendCompIso`, see `IsEquipment.extendFunctorCompIso_hom_app_eq`. -/
noncomputable def extendFunctorCompIso (hf : f ≫ h = f') (hg : g ≫ k = g') :
    extendFunctor f' g' ≅ extendFunctor f g ⋙ extendFunctor h k := by
  subst hf hg
  exact NatIso.ofComponents (fun m ↦ (extendCompIso f h m g k).toIso)
    (fun α ↦ by
      simp only [Functor.comp_map, extendFunctor_map, GlobularIso.toIso_hom]
      exact (LooseHom.comp_def _ _).trans (((Globular.comp_def _ _).symm.trans
        (extendCompIso_naturality f h g k α)).trans
          ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm)))

variable (f h g k) in
/-- For the definitional composite frames, the composition comparison is `extendCompIso`. -/
@[simp]
theorem extendFunctorCompIso_hom_app_eq (m : LooseHom a₀ b₀) :
    (extendFunctorCompIso f h g k rfl rfl).hom.app m = (extendCompIso f h m g k).hom :=
  GlobularIso.toIso_hom _

variable (f h g k) in
/-- For the definitional composite frames, the inverse composition comparison is the inverse of
`extendCompIso`. -/
@[simp]
theorem extendFunctorCompIso_inv_app_eq (m : LooseHom a₀ b₀) :
    (extendFunctorCompIso f h g k rfl rfl).inv.app m = (extendCompIso f h m g k).inv :=
  GlobularIso.toIso_inv _

/-- Pasting the extension cell along the composite frames with the composition comparison gives
the composite of the two extension cells. -/
@[simp]
theorem extendCell_vcomp_extendFunctorCompIso_hom_app (hf : f ≫ h = f') (hg : g ≫ k = g')
    (m : LooseHom a₀ b₀) :
    vcomp (extendCell f' m g') ((extendFunctorCompIso f h g k hf hg).hom.app m)
        (Category.comp_id f') (Category.comp_id g') =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg := by
  subst hf hg
  rw [extendFunctorCompIso_hom_app_eq]
  exact extendCell_vcomp_extendCompIso_hom f h m g k

/-- The inverse composition comparison turns the composite of the two extension cells into the
extension cell along the composite frames. -/
@[simp]
theorem extendCell_vcomp_extendFunctorCompIso_inv_app (hf : f ≫ h = f') (hg : g ≫ k = g')
    (m : LooseHom a₀ b₀) :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg)
        ((extendFunctorCompIso f h g k hf hg).inv.app m)
        (Category.comp_id f') (Category.comp_id g') =
      extendCell f' m g' := by
  subst hf hg
  rw [extendFunctorCompIso_inv_app_eq]
  exact extendCell_vcomp_extendCompIso_inv f h m g k

end ExtendCompIso

section Fiber

open LooseArrow

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the identity comparison of restriction is the identity comparison of the
restriction cleavage. -/
@[simp]
theorem srcTgtCleavage_pullbackId_app (a b : D) (n : LooseHom a b) :
    (srcTgtCleavage.pullbackId (a, b)).app ((looseHomToFiber a b).obj n) =
      (looseHomToFiber a b).mapIso ((restrictFunctorIdIso a b).app n) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  rw [Iso.app_hom, Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app, Functor.mapIso_hom,
    Iso.app_hom, restrictFunctorIdIso_hom_app]
  -- The identity frame `𝟙 (a, b)` is the product frame `(𝟙 a, 𝟙 b)`, along which the chosen lift
  -- is the restriction triple, and the fiber inclusion of `looseHomToFiber` is the inclusion.
  exact (srcTgtCleavage_hom (𝟙 a) (𝟙 b) n).trans ((looseHomInclusion_map _).symm.trans
    (Functor.Fiber.inducedFunctor_comp_map (F := looseHomInclusion a b) rfl _).symm)

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the identity comparison of the extension cocleavage is the inverse of the
identity comparison of extension. -/
@[simp]
theorem srcTgtCocleavage_pushforwardId_app (a b : D) (m : LooseHom a b) :
    (srcTgtCocleavage.pushforwardId (a, b)).app ((looseHomToFiber a b).obj m) =
      (looseHomToFiber a b).mapIso ((extendFunctorIdIso a b).symm.app m) := by
  -- The cocleavage provides the inverse comparison, so compare the inverses first.
  have h : ((srcTgtCocleavage.pushforwardId (a, b)).app ((looseHomToFiber a b).obj m)).symm =
      (looseHomToFiber a b).mapIso ((extendFunctorIdIso a b).app m) := by
    apply Iso.ext
    apply Functor.Fiber.hom_ext
    rw [Iso.symm_hom, Iso.app_inv, Functor.Cocleavage.fiberInclusion_map_pushforwardId_inv_app,
      Functor.mapIso_hom, Iso.app_hom, extendFunctorIdIso_hom_app]
    -- As for restriction, the chosen lift along `(𝟙 a, 𝟙 b)` is the extension triple.
    exact (srcTgtCocleavage_hom (𝟙 a) (𝟙 b) m).trans ((looseHomInclusion_map _).symm.trans
      (Functor.Fiber.inducedFunctor_comp_map (F := looseHomInclusion a b) rfl _).symm)
  exact Iso.ext (congrArg Iso.inv h)

section Restrict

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
  exact srcTgtCleavage_pullbackComp_app h f n k g

private theorem looseHomToFiber_map_restrictFunctorCompIso_hom_app (hf : h ≫ f = f')
    (hg : k ≫ g = g') (n : LooseHom a₀ b₀) :
    (looseHomToFiber a₂ b₂).map ((restrictFunctorCompIso h f k g hf hg).hom.app n) =
      (srcTgtCleavage.pullbackComp' (CategoryTheory.Prod.mkHom h k)
        (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom f' g')
        (by rw [← hf, ← hg]; rfl)).hom.app ((looseHomToFiber a₀ b₀).obj n) :=
  (congrArg Iso.hom (srcTgtCleavage_pullbackComp'_app h f k g hf hg n)).symm

end Restrict

section Extend

variable {a₀ b₀ a₁ b₁ a₂ b₂ : D} (f : a₀ ⟶ a₁) (h : a₁ ⟶ a₂) (g : b₀ ⟶ b₁) (k : b₁ ⟶ b₂)
  {f' : a₀ ⟶ a₂} {g' : b₀ ⟶ b₂}

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the composition comparison of extension is the composition comparison
of the extension cocleavage. -/
theorem srcTgtCocleavage_pushforwardComp'_app (hf : f ≫ h = f') (hg : g ≫ k = g')
    (m : LooseHom a₀ b₀) :
    (srcTgtCocleavage.pushforwardComp' (CategoryTheory.Prod.mkHom f g)
        (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f' g')
        (by rw [← hf, ← hg]; rfl)).app ((looseHomToFiber a₀ b₀).obj m) =
      (looseHomToFiber a₂ b₂).mapIso ((extendFunctorCompIso f h g k hf hg).app m) := by
  subst hf hg
  exact srcTgtCocleavage_pushforwardComp_app f h m g k

private theorem looseHomToFiber_map_extendFunctorCompIso_hom_app (hf : f ≫ h = f')
    (hg : g ≫ k = g') (m : LooseHom a₀ b₀) :
    (looseHomToFiber a₂ b₂).map ((extendFunctorCompIso f h g k hf hg).hom.app m) =
      (srcTgtCocleavage.pushforwardComp' (CategoryTheory.Prod.mkHom f g)
        (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f' g')
        (by rw [← hf, ← hg]; rfl)).hom.app ((looseHomToFiber a₀ b₀).obj m) :=
  (congrArg Iso.hom (srcTgtCocleavage_pushforwardComp'_app f h g k hf hg m)).symm

end Extend

variable {a b c d : D}

private theorem looseHomToFiber_map_restrictFunctorIdIso_hom_app (n : LooseHom a b) :
    (looseHomToFiber a b).map ((restrictFunctorIdIso a b).hom.app n) =
      (srcTgtCleavage.pullbackId (a, b)).hom.app ((looseHomToFiber a b).obj n) :=
  (congrArg Iso.hom (srcTgtCleavage_pullbackId_app a b n)).symm

private theorem looseHomToFiber_map_extendFunctorIdIso_inv_app (m : LooseHom a b) :
    (looseHomToFiber a b).map ((extendFunctorIdIso a b).inv.app m) =
      (srcTgtCocleavage.pushforwardId (a, b)).hom.app ((looseHomToFiber a b).obj m) :=
  (congrArg Iso.hom (srcTgtCocleavage_pushforwardId_app a b m)).symm

private theorem looseHomToFiber_map_restrictFunctor_map (f : a ⟶ c) (g : b ⟶ d)
    {n n' : LooseHom c d} (α : n ⟶ n') :
    (looseHomToFiber a b).map ((restrictFunctor f g).map α) =
      (srcTgtCleavage.pullback (CategoryTheory.Prod.mkHom f g)).map
        ((looseHomToFiber c d).map α) :=
  (srcTgtCleavage_pullback_map f g α).symm

private theorem looseHomToFiber_map_extendFunctor_map (f : a ⟶ c) (g : b ⟶ d)
    {m m' : LooseHom a b} (α : m ⟶ m') :
    (looseHomToFiber c d).map ((extendFunctor f g).map α) =
      (srcTgtCocleavage.pushforward (CategoryTheory.Prod.mkHom f g)).map
        ((looseHomToFiber a b).map α) :=
  (srcTgtCocleavage_pushforward_map f g α).symm

end Fiber

section Coherence

open LooseArrow

variable {a₃ b₃ a₂ b₂ a₁ b₁ a₀ b₀ : D}

variable (h₃ : a₃ ⟶ a₂) (h₂ : a₂ ⟶ a₁) (h₁ : a₁ ⟶ a₀) (k₃ : b₃ ⟶ b₂) (k₂ : b₂ ⟶ b₁)
  (k₁ : b₁ ⟶ b₀)

/-- Associativity of the composition comparisons of restriction functors. -/
theorem restrictFunctorCompIso_hom_app_comp_map_hom_app (n : LooseHom a₀ b₀) :
    (restrictFunctorCompIso h₃ (h₂ ≫ h₁) k₃ (k₂ ≫ k₁) rfl rfl).hom.app n ≫
        (restrictFunctor h₃ k₃).map ((restrictFunctorCompIso h₂ h₁ k₂ k₁ rfl rfl).hom.app n) =
      (restrictFunctorCompIso (h₃ ≫ h₂) h₁ (k₃ ≫ k₂) k₁ (Category.assoc _ _ _)
          (Category.assoc _ _ _)).hom.app n ≫
        (restrictFunctorCompIso h₃ h₂ k₃ k₂ rfl rfl).hom.app ((restrictFunctor h₁ k₁).obj n) := by
  apply (fiberEquivLooseHom _ _).inverse.map_injective
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_comp,
    looseHomToFiber_map_restrictFunctor_map, looseHomToFiber_map_restrictFunctorCompIso_hom_app,
    looseHomToFiber_map_restrictFunctorCompIso_hom_app,
    looseHomToFiber_map_restrictFunctorCompIso_hom_app,
    looseHomToFiber_map_restrictFunctorCompIso_hom_app]
  exact srcTgtCleavage.pullbackComp'_hom_app_map_pullbackComp'_hom_app _ _ _ _ _ _ _ _ _ _

end Coherence

section Unitality

open LooseArrow

variable {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)

/-- Left unitality of the restriction comparisons: the comparison for `f ≫ 𝟙 = f` followed by
restriction of the identity comparison is the identity. -/
theorem restrictFunctorCompIso_hom_app_comp_map_restrictFunctorIdIso_hom_app
    (n : LooseHom c d) :
    (restrictFunctorCompIso f (𝟙 c) g (𝟙 d) (Category.comp_id f) (Category.comp_id g)).hom.app n ≫
        (restrictFunctor f g).map ((restrictFunctorIdIso c d).hom.app n) = 𝟙 _ := by
  apply (fiberEquivLooseHom _ _).inverse.map_injective
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, CategoryTheory.Functor.map_id,
    looseHomToFiber_map_restrictFunctor_map, looseHomToFiber_map_restrictFunctorCompIso_hom_app,
    looseHomToFiber_map_restrictFunctorIdIso_hom_app]
  exact srcTgtCleavage.pullbackComp'_hom_app_map_pullbackId_hom_app _ _ _

/-- Right unitality of the restriction comparisons: the comparison for `𝟙 ≫ f = f` followed by
the identity comparison of the restricted arrow is the identity. -/
theorem restrictFunctorCompIso_hom_app_comp_restrictFunctorIdIso_hom_app
    (n : LooseHom c d) :
    (restrictFunctorCompIso (𝟙 a) f (𝟙 b) g (Category.id_comp f) (Category.id_comp g)).hom.app n ≫
        (restrictFunctorIdIso a b).hom.app ((restrictFunctor f g).obj n) = 𝟙 _ := by
  apply (fiberEquivLooseHom _ _).inverse.map_injective
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, CategoryTheory.Functor.map_id,
    looseHomToFiber_map_restrictFunctorCompIso_hom_app,
    looseHomToFiber_map_restrictFunctorIdIso_hom_app]
  exact srcTgtCleavage.pullbackComp'_hom_app_pullbackId_hom_app _ _ _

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
    -- The unit laws are proved against the stated goals, so that their proofs have the types of
    -- the constructor's hypotheses on the nose and the `LocallyDiscrete.mkCatPseudofunctor_*`
    -- component lemmas can recover them by unification.
    (fun f n ↦ by
      exact restrictFunctorCompIso_hom_app_comp_map_restrictFunctorIdIso_hom_app
        f.unop.1 f.unop.2 n)
    (fun f n ↦ by
      exact restrictFunctorCompIso_hom_app_comp_restrictFunctorIdIso_hom_app
        f.unop.1 f.unop.2 n)

/-- The hom-category of `IsEquipment.restrictPseudofunctor` at `(a, b)` is `LooseHom a b`. -/
@[simp]
theorem restrictPseudofunctor_obj (S : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctor D).obj S = Cat.of (LooseHom S.as.unop.1 S.as.unop.2) :=
  LocallyDiscrete.mkCatPseudofunctor_obj ..

/-- The functor of `IsEquipment.restrictPseudofunctor` at `(f, g)` is restriction along
`(f, g)`. -/
@[simp]
theorem restrictPseudofunctor_map_toFunctor {S T : LocallyDiscrete (D × D)ᵒᵖ} (f : S ⟶ T) :
    ((restrictPseudofunctor D).map f).toFunctor = restrictFunctor f.as.unop.1 f.as.unop.2 :=
  LocallyDiscrete.mkCatPseudofunctor_map_toFunctor ..

/-- The identity comparison of `IsEquipment.restrictPseudofunctor` is
`IsEquipment.restrictFunctorIdIso`. -/
@[simp]
theorem restrictPseudofunctor_mapId_hom_toNatTrans_app (S : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    ((restrictPseudofunctor D).mapId S).hom.toNatTrans.app n =
      (restrictFunctorIdIso S.as.unop.1 S.as.unop.2).hom.app n :=
  LocallyDiscrete.mkCatPseudofunctor_mapId_hom_toNatTrans_app ..

/-- The inverse identity comparison of `IsEquipment.restrictPseudofunctor` is the inverse of
`IsEquipment.restrictFunctorIdIso`. -/
@[simp]
theorem restrictPseudofunctor_mapId_inv_toNatTrans_app (S : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    ((restrictPseudofunctor D).mapId S).inv.toNatTrans.app n =
      (restrictFunctorIdIso S.as.unop.1 S.as.unop.2).inv.app n :=
  LocallyDiscrete.mkCatPseudofunctor_mapId_inv_toNatTrans_app ..

/-- The composition comparison of `IsEquipment.restrictPseudofunctor` along `f ≫ g` is
`IsEquipment.restrictFunctorCompIso` with the definitional composite frames. -/
@[simp]
theorem restrictPseudofunctor_mapComp_hom_toNatTrans_app {S T U : LocallyDiscrete (D × D)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) (n : LooseHom S.as.unop.1 S.as.unop.2) :
    ((restrictPseudofunctor D).mapComp f g).hom.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2 rfl
        rfl).hom.app n :=
  LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app ..

/-- The inverse composition comparison of `IsEquipment.restrictPseudofunctor` along `f ≫ g` is
the inverse of `IsEquipment.restrictFunctorCompIso` with the definitional composite frames. -/
@[simp]
theorem restrictPseudofunctor_mapComp_inv_toNatTrans_app {S T U : LocallyDiscrete (D × D)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) (n : LooseHom S.as.unop.1 S.as.unop.2) :
    ((restrictPseudofunctor D).mapComp f g).inv.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2 rfl
        rfl).inv.app n :=
  LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app ..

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
  rw [Pseudofunctor.mapComp'_eq_mapComp, restrictPseudofunctor_mapComp_hom_toNatTrans_app]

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
  rw [Pseudofunctor.mapComp'_eq_mapComp, restrictPseudofunctor_mapComp_inv_toNatTrans_app]

end Pseudofunctor

section ExtendCoherence

open LooseArrow

variable {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : D} (p₁ : a₀ ⟶ a₁) (p₂ : a₁ ⟶ a₂) (p₃ : a₂ ⟶ a₃)
  (q₁ : b₀ ⟶ b₁) (q₂ : b₁ ⟶ b₂) (q₃ : b₂ ⟶ b₃)

/-- Associativity of the composition comparisons of extension functors. -/
theorem extendFunctorCompIso_hom_app_comp_map_hom_app (m : LooseHom a₀ b₀) :
    (extendFunctorCompIso (p₁ ≫ p₂) p₃ (q₁ ≫ q₂) q₃ rfl rfl).hom.app m ≫
        (extendFunctor p₃ q₃).map ((extendFunctorCompIso p₁ p₂ q₁ q₂ rfl rfl).hom.app m) =
      (extendFunctorCompIso p₁ (p₂ ≫ p₃) q₁ (q₂ ≫ q₃) (Category.assoc _ _ _).symm
          (Category.assoc _ _ _).symm).hom.app m ≫
        (extendFunctorCompIso p₂ p₃ q₂ q₃ rfl rfl).hom.app ((extendFunctor p₁ q₁).obj m) := by
  apply (fiberEquivLooseHom _ _).inverse.map_injective
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, Functor.map_comp,
    looseHomToFiber_map_extendFunctor_map, looseHomToFiber_map_extendFunctorCompIso_hom_app,
    looseHomToFiber_map_extendFunctorCompIso_hom_app,
    looseHomToFiber_map_extendFunctorCompIso_hom_app,
    looseHomToFiber_map_extendFunctorCompIso_hom_app]
  exact srcTgtCocleavage.pushforwardComp'_hom_app_map_pushforwardComp'_hom_app
    _ _ _ _ _ _ _ _ _ _ _

end ExtendCoherence

section ExtendUnitality

open LooseArrow

variable {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)

/-- Left unitality of the extension comparisons: the comparison for `𝟙 ≫ f = f` followed by
extension of the inverse identity comparison is the identity. -/
theorem extendFunctorCompIso_hom_app_comp_map_extendFunctorIdIso_inv_app (m : LooseHom a b) :
    (extendFunctorCompIso (𝟙 a) f (𝟙 b) g (Category.id_comp f) (Category.id_comp g)).hom.app m ≫
        (extendFunctor f g).map ((extendFunctorIdIso a b).inv.app m) = 𝟙 _ := by
  apply (fiberEquivLooseHom _ _).inverse.map_injective
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, CategoryTheory.Functor.map_id,
    looseHomToFiber_map_extendFunctor_map, looseHomToFiber_map_extendFunctorCompIso_hom_app,
    looseHomToFiber_map_extendFunctorIdIso_inv_app]
  exact srcTgtCocleavage.pushforwardComp'_hom_app_map_pushforwardId_hom_app _ _ _

/-- Right unitality of the extension comparisons: the comparison for `f ≫ 𝟙 = f` followed by
the inverse identity comparison of the extended arrow is the identity. -/
theorem extendFunctorCompIso_hom_app_comp_extendFunctorIdIso_inv_app (m : LooseHom a b) :
    (extendFunctorCompIso f (𝟙 c) g (𝟙 d) (Category.comp_id f) (Category.comp_id g)).hom.app m ≫
        (extendFunctorIdIso c d).inv.app ((extendFunctor f g).obj m) = 𝟙 _ := by
  apply (fiberEquivLooseHom _ _).inverse.map_injective
  rw [fiberEquivLooseHom_inverse, Functor.map_comp, CategoryTheory.Functor.map_id,
    looseHomToFiber_map_extendFunctorCompIso_hom_app,
    looseHomToFiber_map_extendFunctorIdIso_inv_app]
  exact srcTgtCocleavage.pushforwardComp'_hom_app_pushforwardId_hom_app _ _ _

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
    -- As for restriction, the unit laws are proved against the stated goals.
    (fun f m ↦ by
      exact extendFunctorCompIso_hom_app_comp_map_extendFunctorIdIso_inv_app f.1 f.2 m)
    (fun f m ↦ by exact extendFunctorCompIso_hom_app_comp_extendFunctorIdIso_inv_app f.1 f.2 m)

/-- The hom-category of `IsEquipment.extendPseudofunctor` at `(a, b)` is `LooseHom a b`. -/
@[simp]
theorem extendPseudofunctor_obj (S : LocallyDiscrete (D × D)) :
    (extendPseudofunctor D).obj S = Cat.of (LooseHom S.as.1 S.as.2) :=
  LocallyDiscrete.mkCatPseudofunctor_obj ..

/-- The functor of `IsEquipment.extendPseudofunctor` at `(f, g)` is extension along `(f, g)`. -/
@[simp]
theorem extendPseudofunctor_map_toFunctor {S T : LocallyDiscrete (D × D)} (f : S ⟶ T) :
    ((extendPseudofunctor D).map f).toFunctor = extendFunctor f.as.1 f.as.2 :=
  LocallyDiscrete.mkCatPseudofunctor_map_toFunctor ..

/-- The identity comparison of `IsEquipment.extendPseudofunctor` is the inverse of
`IsEquipment.extendFunctorIdIso`. -/
@[simp]
theorem extendPseudofunctor_mapId_hom_toNatTrans_app (S : LocallyDiscrete (D × D))
    (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapId S).hom.toNatTrans.app m =
      (extendFunctorIdIso S.as.1 S.as.2).inv.app m :=
  LocallyDiscrete.mkCatPseudofunctor_mapId_hom_toNatTrans_app ..

/-- The inverse identity comparison of `IsEquipment.extendPseudofunctor` is
`IsEquipment.extendFunctorIdIso`. -/
@[simp]
theorem extendPseudofunctor_mapId_inv_toNatTrans_app (S : LocallyDiscrete (D × D))
    (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapId S).inv.toNatTrans.app m =
      (extendFunctorIdIso S.as.1 S.as.2).hom.app m :=
  LocallyDiscrete.mkCatPseudofunctor_mapId_inv_toNatTrans_app ..

/-- The composition comparison of `IsEquipment.extendPseudofunctor` along `f ≫ g` is
`IsEquipment.extendFunctorCompIso` with the definitional composite frames. -/
@[simp]
theorem extendPseudofunctor_mapComp_hom_toNatTrans_app {S T U : LocallyDiscrete (D × D)}
    (f : S ⟶ T) (g : T ⟶ U) (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapComp f g).hom.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2 rfl rfl).hom.app m :=
  LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app ..

/-- The inverse composition comparison of `IsEquipment.extendPseudofunctor` along `f ≫ g` is
the inverse of `IsEquipment.extendFunctorCompIso` with the definitional composite frames. -/
@[simp]
theorem extendPseudofunctor_mapComp_inv_toNatTrans_app {S T U : LocallyDiscrete (D × D)}
    (f : S ⟶ T) (g : T ⟶ U) (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapComp f g).inv.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2 rfl rfl).inv.app m :=
  LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app ..

/-- The composition comparison of `IsEquipment.extendPseudofunctor` is
`IsEquipment.extendFunctorCompIso`. -/
@[simp]
theorem extendPseudofunctor_mapComp'_hom_toNatTrans_app {S T U : LocallyDiscrete (D × D)}
    (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg) (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapComp' f g fg hfg).hom.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2 (f' := fg.as.1) (g' := fg.as.2)
        (by rw [← hfg]; rfl) (by rw [← hfg]; rfl)).hom.app m := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp, extendPseudofunctor_mapComp_hom_toNatTrans_app]

/-- The inverse composition comparison of `IsEquipment.extendPseudofunctor` is the inverse of
`IsEquipment.extendFunctorCompIso`. -/
@[simp]
theorem extendPseudofunctor_mapComp'_inv_toNatTrans_app {S T U : LocallyDiscrete (D × D)}
    (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg) (m : LooseHom S.as.1 S.as.2) :
    ((extendPseudofunctor D).mapComp' f g fg hfg).inv.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2 (f' := fg.as.1) (g' := fg.as.2)
        (by rw [← hfg]; rfl) (by rw [← hfg]; rfl)).inv.app m := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp, extendPseudofunctor_mapComp_inv_toNatTrans_app]

end ExtendPseudofunctor

section PseudofunctorFiber

open LooseArrow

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

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the identity comparisons of `IsEquipment.extendPseudofunctor` are those
of the pseudofunctor of fibers of the extension cocleavage. -/
theorem looseHomToFiber_map_extendPseudofunctor_mapId_hom_app
    (S : LocallyDiscrete (D × D)) (m : LooseHom S.as.1 S.as.2) :
    (looseHomToFiber _ _).map (((extendPseudofunctor D).mapId S).hom.toNatTrans.app m) =
      (srcTgtCocleavage.pseudofunctor.mapId S).hom.toNatTrans.app
        ((looseHomToFiber _ _).obj m) := by
  rw [extendPseudofunctor_mapId_hom_toNatTrans_app]
  -- The identity comparison of `IsEquipment.extendPseudofunctor` is the inverse of
  -- `IsEquipment.extendFunctorIdIso`, which `srcTgtCocleavage_pushforwardId_app` identifies with
  -- the identity comparison `pushforwardId` of the cocleavage; the latter is, by
  -- definition, the identity comparison of the pseudofunctor of the cocleavage.
  exact (congrArg Iso.hom (srcTgtCocleavage_pushforwardId_app S.as.1 S.as.2 m)).symm

/-- Under the identification of the globular hom-categories with the fibers of the
source–target functor, the composition comparisons of `IsEquipment.extendPseudofunctor` are
those of the pseudofunctor of fibers of the extension cocleavage. -/
theorem looseHomToFiber_map_extendPseudofunctor_mapComp'_hom_app
    {S T U : LocallyDiscrete (D × D)} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg)
    (m : LooseHom S.as.1 S.as.2) :
    (looseHomToFiber _ _).map
        (((extendPseudofunctor D).mapComp' f g fg hfg).hom.toNatTrans.app m) =
      (srcTgtCocleavage.pseudofunctor.mapComp' f g fg hfg).hom.toNatTrans.app
        ((looseHomToFiber _ _).obj m) := by
  rw [extendPseudofunctor_mapComp'_hom_toNatTrans_app,
    Functor.Cocleavage.pseudofunctor_mapComp'_hom_toNatTrans_app]
  exact (congrArg Iso.hom (srcTgtCocleavage_pushforwardComp'_app f.as.1 g.as.1 f.as.2 g.as.2
    (f' := fg.as.1) (g' := fg.as.2) (by rw [← hfg]; rfl) (by rw [← hfg]; rfl) m)).symm

end PseudofunctorFiber

end TauCeti.IsEquipment
