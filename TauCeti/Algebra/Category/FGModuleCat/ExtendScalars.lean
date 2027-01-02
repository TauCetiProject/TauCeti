/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Extension of scalars of finitely generated modules

Extension of scalars `ModuleCat.extendScalars f` along a homomorphism `f : R →+* S` of commutative
rings preserves finitely generated modules. So it restricts to a functor
`FGModuleCat R ⥤ FGModuleCat S`, which is braided monoidal when `R` and `S` are in one universe.
For a commutative `R`-algebra `S`, its values are the modules `S ⊗[R] M`.

For a field extension `L / K` this is the tensor functor `V ↦ L ⊗[K] V` on finite-dimensional vector
spaces. It extends the scalars of a fibre functor of a Tannakian category from `K` to `L`.

## Main definitions

* `RingHom.finiteModulesExtendScalars`: extension of scalars of finitely generated modules.
* `FGModuleCat.extendScalarsAlgebraMapIso`: along `algebraMap R S`, its value at `M` is
  `S ⊗[R] M`.

## Main results

* `RingHom.finiteModulesExtendScalars_additive`: the functor is additive.
* `RingHom.finiteModulesExtendScalarsBraided`: for `R` and `S` in one universe, the functor is
  braided monoidal. Its comparisons `RingHom.finiteModulesExtendScalars_ε_hom` and
  `RingHom.finiteModulesExtendScalars_μ_hom` are those of `ModuleCat.extendScalars f`, and so are
  their inverses `RingHom.finiteModulesExtendScalars_η_hom` and
  `RingHom.finiteModulesExtendScalars_δ_hom`.
* `FGModuleCat.extendScalarsAlgebraMapIso_hom_naturality`: on morphisms, extension of scalars is
  `LinearMap.baseChange`.
* `FGModuleCat.extendScalarsAlgebraMapIso_ε_apply`, `FGModuleCat.extendScalarsAlgebraMapIso_μ_tmul`:
  on the modules `S ⊗[R] M`, the unit comparison is `s ↦ s ⊗ 1` and the tensor comparison is
  `(s ⊗ m) ⊗ (t ⊗ n) ↦ st ⊗ (m ⊗ n)`.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, §4.7, p. 16,
  [arXiv:2205.06510](https://arxiv.org/abs/2205.06510), for the fibre functor `V ↦ F̄ ⊗_K V` on
  representations of the Kottwitz gerbes.
-/

public section

open CategoryTheory Functor.LaxMonoidal
open scoped MonoidalCategory TensorProduct ChangeOfRings

universe u u₁ u₂ v

/-- **Extension of scalars of finitely generated modules** along `f : R →+* S`: the restriction of
`ModuleCat.extendScalars f`.

For finitely generated projective modules, `RingHom.finiteProjectiveModulesExtendScalars` also
covers noncommutative rings, through `TauCeti.BalancedExtension.functor`. The present
functor is built on `ModuleCat.extendScalars`, for commutative rings, because the braided structure
lives there. -/
-- Reducible, so that the monoidal structure of `ObjectProperty.lift` and its lemmas apply.
noncomputable abbrev RingHom.finiteModulesExtendScalars {R : Type u₁} {S : Type u₂} [CommRing R]
    [CommRing S] (f : R →+* S) : FGModuleCat.{v} R ⥤ FGModuleCat.{max v u₂} S :=
  (ModuleCat.isFG S).lift ((ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars f)
    fun M ↦ @ModuleCat.finite_extendScalars_obj R S _ _ f M.obj M.property

/-- Extension of scalars of finitely generated modules is additive. -/
instance RingHom.finiteModulesExtendScalars_additive {R : Type u₁} {S : Type u₂} [CommRing R]
    [CommRing S] (f : R →+* S) : (finiteModulesExtendScalars.{u₁, u₂, v} f).Additive :=
  -- Instance search does not find additivity of `ObjectProperty.lift` here, so it is read off the
  -- composite with the faithful inclusion.
  have : (f.finiteModulesExtendScalars ⋙ (ModuleCat.isFG S).ι).Additive :=
    inferInstanceAs ((ModuleCat.isFG.{v} R).ι ⋙ ModuleCat.extendScalars f).Additive
  Functor.additive_of_comp_faithful _ (ModuleCat.isFG S).ι

/-- Extension of scalars of finitely generated modules is braided monoidal. -/
noncomputable instance RingHom.finiteModulesExtendScalarsBraided {R S : Type u} [CommRing R]
    [CommRing S] (f : R →+* S) : f.finiteModulesExtendScalars.Braided :=
  (ModuleCat.isFG S).braidedLift ((ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars f) _

/-- The unit comparison of `RingHom.finiteModulesExtendScalars` is that of
`ModuleCat.extendScalars`. -/
@[simp]
theorem RingHom.finiteModulesExtendScalars_ε_hom {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : (ε f.finiteModulesExtendScalars).hom = ε (ModuleCat.extendScalars f) :=
  ObjectProperty.lift_ι_comp_ε_hom _ _ _ _

/-- The tensor comparison of `RingHom.finiteModulesExtendScalars` is that of
`ModuleCat.extendScalars`. -/
@[simp]
theorem RingHom.finiteModulesExtendScalars_μ_hom {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (M N : FGModuleCat.{u} R) :
    (μ f.finiteModulesExtendScalars M N).hom = μ (ModuleCat.extendScalars f) M.obj N.obj :=
  ObjectProperty.lift_ι_comp_μ_hom _ _ _ _ M N

/-- The inverse of the unit comparison of `RingHom.finiteModulesExtendScalars` is that of
`ModuleCat.extendScalars`. -/
@[simp]
theorem RingHom.finiteModulesExtendScalars_η_hom {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : (Functor.OplaxMonoidal.η f.finiteModulesExtendScalars).hom =
      Functor.OplaxMonoidal.η (ModuleCat.extendScalars f) :=
  ObjectProperty.lift_ι_comp_η_hom _ _ _ _

/-- The inverse of the tensor comparison of `RingHom.finiteModulesExtendScalars` is that of
`ModuleCat.extendScalars`. -/
@[simp]
theorem RingHom.finiteModulesExtendScalars_δ_hom {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (M N : FGModuleCat.{u} R) :
    (Functor.OplaxMonoidal.δ f.finiteModulesExtendScalars M N).hom =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars f) M.obj N.obj :=
  ObjectProperty.lift_ι_comp_δ_hom _ _ _ _ M N

namespace FGModuleCat

section Iso

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] [Algebra R S]

/-- Extension of scalars of a finitely generated module `M` along `algebraMap R S` is `S ⊗[R] M`. -/
noncomputable def extendScalarsAlgebraMapIso (M : FGModuleCat.{v} R) :
    (algebraMap R S).finiteModulesExtendScalars.obj M ≅ FGModuleCat.of S (S ⊗[R] M) :=
  (ModuleCat.isFG S).isoMk (ModuleCat.extendScalarsAlgebraMapIso M.obj)

/-- The morphism underlying `extendScalarsAlgebraMapIso` is that of
`ModuleCat.extendScalarsAlgebraMapIso`. -/
@[simp]
theorem extendScalarsAlgebraMapIso_hom_hom (M : FGModuleCat.{v} R) :
    (extendScalarsAlgebraMapIso (S := S) M).hom.hom =
      (ModuleCat.extendScalarsAlgebraMapIso M.obj).hom :=
  (rfl)

/-- The morphism underlying the inverse of `extendScalarsAlgebraMapIso` is that of
`ModuleCat.extendScalarsAlgebraMapIso`. -/
@[simp]
theorem extendScalarsAlgebraMapIso_inv_hom (M : FGModuleCat.{v} R) :
    (extendScalarsAlgebraMapIso (S := S) M).inv.hom =
      (ModuleCat.extendScalarsAlgebraMapIso M.obj).inv :=
  (rfl)

/-- `extendScalarsAlgebraMapIso` is natural: it carries the extension of scalars of `g` to the base
change `S ⊗[R] g`. -/
@[reassoc]
theorem extendScalarsAlgebraMapIso_hom_naturality {M N : FGModuleCat.{v} R} (g : M ⟶ N) :
    (algebraMap R S).finiteModulesExtendScalars.map g ≫ (extendScalarsAlgebraMapIso N).hom =
      (extendScalarsAlgebraMapIso M).hom ≫ FGModuleCat.ofHom (g.hom.hom.baseChange S) :=
  ObjectProperty.hom_ext _ (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality g.hom)

end Iso

section Monoidal

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The unit comparison of extension of scalars sends `s` to `s ⊗ 1`. -/
theorem extendScalarsAlgebraMapIso_ε_apply (s : S) :
    (ε (algebraMap R S).finiteModulesExtendScalars ≫
      (extendScalarsAlgebraMapIso (𝟙_ (FGModuleCat.{u} R))).hom).hom.hom s = s ⊗ₜ[R] (1 : R) := by
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    RingHom.finiteModulesExtendScalars_ε_hom, extendScalarsAlgebraMapIso_hom_hom]
  exact ModuleCat.extendScalarsAlgebraMapIso_ε_apply s

/-- The tensor comparison of extension of scalars sends `(s ⊗ m) ⊗ (t ⊗ n)` to
`st ⊗ (m ⊗ n)`. -/
theorem extendScalarsAlgebraMapIso_μ_tmul (M N : FGModuleCat.{u} R) (s t : S) (m : M) (n : N) :
    (((extendScalarsAlgebraMapIso M).inv ⊗ₘ (extendScalarsAlgebraMapIso N).inv) ≫
      μ (algebraMap R S).finiteModulesExtendScalars M N ≫
        (extendScalarsAlgebraMapIso (M ⊗ N)).hom).hom.hom ((s ⊗ₜ[R] m) ⊗ₜ[S] (t ⊗ₜ[R] n)) =
      (s * t) ⊗ₜ[R] (m ⊗ₜ[R] n) := by
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.tensorHom_def,
    ObjectProperty.homMk_hom, extendScalarsAlgebraMapIso_inv_hom,
    RingHom.finiteModulesExtendScalars_μ_hom, extendScalarsAlgebraMapIso_hom_hom]
  exact ModuleCat.extendScalarsAlgebraMapIso_μ_tmul M.obj N.obj s t m n

end Monoidal

end FGModuleCat
