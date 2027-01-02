/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Extension of scalars of finitely generated modules

Extension of scalars `ModuleCat.extendScalars f` along a homomorphism `f : R →+* S` of commutative
rings preserves finitely generated modules. So it restricts to a functor from finitely generated
`R`-modules to finitely generated `S`-modules. When `R` and `S` are in one universe `u`, its
restriction `FGModuleCat.{u} R ⥤ FGModuleCat.{u} S` to modules in the same universe is braided
monoidal. When `S` is finite over `R`, the functor is left adjoint to restriction of scalars.

For a commutative `R`-algebra `S`, the value of the functor at `M` is isomorphic to the tensor
product `S ⊗[R] M`, by `FGModuleCat.extendScalarsAlgebraMapIso`. The formulas below for morphisms,
for the unit comparison and for the tensor comparison are read through this isomorphism.

For a field extension `L / K`, this identifies the functor with the tensor functor `V ↦ L ⊗[K] V` on
finite-dimensional vector spaces. It extends the scalars of a fibre functor of a Tannakian category
from `K` to `L`.

## Main definitions

* `RingHom.finiteModulesExtendScalars`: extension of scalars of finitely generated modules.
* `RingHom.finiteModulesExtendScalarsCompιIso`: on underlying modules it is
  `ModuleCat.extendScalars f`.
* `RingHom.finiteModulesExtendRestrictScalarsAdj`: if `S` is finite over `R`, it is left adjoint to
  `RingHom.finiteModulesRestrictScalars`.
* `FGModuleCat.extendScalarsAlgebraMapIso`: the isomorphism from its value at `M`, along
  `algebraMap R S`, to `S ⊗[R] M`.

## Main results

* `RingHom.finiteModulesExtendScalars_additive`: the functor is additive.
* `RingHom.finiteModulesExtendScalars_map_smul`: on morphisms it is semilinear along `f`.
* `RingHom.isMonoidal_finiteModulesExtendScalarsCompιIso_hom`: the comparison with
  `ModuleCat.extendScalars f` is monoidal.
* `RingHom.finiteModulesExtendScalarsBraided`: for `R S : Type u`, the functor
  `FGModuleCat.{u} R ⥤ FGModuleCat.{u} S` is braided monoidal. Its comparisons
  `RingHom.finiteModulesExtendScalars_ε_hom` and `RingHom.finiteModulesExtendScalars_μ_hom` are
  those of `ModuleCat.extendScalars f`, and so are their inverses
  `RingHom.finiteModulesExtendScalars_η_hom` and `RingHom.finiteModulesExtendScalars_δ_hom`.
* `FGModuleCat.extendScalarsAlgebraMapIso_hom_naturality`: under `extendScalarsAlgebraMapIso`,
  extension of scalars of a morphism is its `LinearMap.baseChange`.
* `FGModuleCat.extendScalarsAlgebraMapIso_ε_apply`, `FGModuleCat.extendScalarsAlgebraMapIso_μ_tmul`:
  under `extendScalarsAlgebraMapIso`, the unit comparison is `s ↦ s ⊗ 1` and the tensor comparison
  is `(s ⊗ m) ⊗ (t ⊗ n) ↦ st ⊗ (m ⊗ n)`.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, §5.3, pp. 17–18,
  [arXiv:2205.06510](https://arxiv.org/abs/2205.06510), for the representations of the Kottwitz
  gerbes at finite levels `K / F` and the transition functors between them. A representation has an
  underlying finite-dimensional `K`-vector space, and the functor `V ↦ L ⊗[K] V` above extends the
  scalars of this space.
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

/-- The underlying module of the extension of scalars of a finitely generated module is its
extension of scalars by `ModuleCat.extendScalars f`, naturally in the module. -/
noncomputable def RingHom.finiteModulesExtendScalarsCompιIso {R : Type u₁} {S : Type u₂}
    [CommRing R] [CommRing S] (f : R →+* S) :
    finiteModulesExtendScalars.{u₁, u₂, v} f ⋙ (ModuleCat.isFG S).ι ≅
      (ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars f :=
  ObjectProperty.liftCompιIso _ _ _

/-- The components of `RingHom.finiteModulesExtendScalarsCompιIso` are identities. -/
@[simp]
theorem RingHom.finiteModulesExtendScalarsCompιIso_hom_app {R : Type u₁} {S : Type u₂}
    [CommRing R] [CommRing S] (f : R →+* S) (M : FGModuleCat.{v} R) :
    (finiteModulesExtendScalarsCompιIso.{u₁, u₂, v} f).hom.app M = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `RingHom.finiteModulesExtendScalarsCompιIso` are
identities. -/
@[simp]
theorem RingHom.finiteModulesExtendScalarsCompιIso_inv_app {R : Type u₁} {S : Type u₂}
    [CommRing R] [CommRing S] (f : R →+* S) (M : FGModuleCat.{v} R) :
    (finiteModulesExtendScalarsCompιIso.{u₁, u₂, v} f).inv.app M = 𝟙 _ :=
  (rfl)

/-- Extension of scalars of finitely generated modules is additive. -/
instance RingHom.finiteModulesExtendScalars_additive {R : Type u₁} {S : Type u₂} [CommRing R]
    [CommRing S] (f : R →+* S) : (finiteModulesExtendScalars.{u₁, u₂, v} f).Additive :=
  -- Instance search does not find additivity of `ObjectProperty.lift` here, so it is read off the
  -- composite with the faithful inclusion.
  have := Functor.additive_of_iso (finiteModulesExtendScalarsCompιIso.{u₁, u₂, v} f).symm
  Functor.additive_of_comp_faithful _ (ModuleCat.isFG S).ι

/-- Extension of scalars of a finitely generated module morphism is semilinear along `f`. -/
@[simp]
theorem RingHom.finiteModulesExtendScalars_map_smul {R : Type u₁} {S : Type u₂} [CommRing R]
    [CommRing S] (f : R →+* S) {M N : FGModuleCat.{v} R} (r : R) (g : M ⟶ N) :
    (finiteModulesExtendScalars.{u₁, u₂, v} f).map (r • g) =
      f r • (finiteModulesExtendScalars.{u₁, u₂, v} f).map g :=
  ObjectProperty.hom_ext _ (ModuleCat.extendScalars_map_smul f r g.hom)

section Adjunction

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] (f : R →+* S)
  (hf : letI := f.toModule; Module.Finite R S)

/-- If `f : R →+* S` makes `S` a finitely generated `R`-module, then extension of scalars of
finitely generated modules along `f` is left adjoint to restriction of scalars. This is the
restriction of `ModuleCat.extendRestrictScalarsAdj f`. -/
noncomputable def RingHom.finiteModulesExtendRestrictScalarsAdj :
    finiteModulesExtendScalars.{u₁, u₂, max v u₂} f ⊣
      f.finiteModulesRestrictScalars.{max v u₂} hf :=
  (ModuleCat.extendRestrictScalarsAdj.{v} f).restrictFullyFaithful
    (ModuleCat.isFG R).fullyFaithfulι (ModuleCat.isFG S).fullyFaithfulι
    (f.finiteModulesExtendScalarsCompιIso).symm (f.finiteModulesRestrictScalarsCompιIso hf).symm

/-- The unit of `RingHom.finiteModulesExtendRestrictScalarsAdj` is that of
`ModuleCat.extendRestrictScalarsAdj`, followed by the identification
`RingHom.finiteModulesRestrictScalarsCompιIso` of the underlying module. -/
@[simp]
theorem RingHom.finiteModulesExtendRestrictScalarsAdj_unit_app_hom
    (M : FGModuleCat.{max v u₂} R) :
    ((finiteModulesExtendRestrictScalarsAdj.{u₁, u₂, v} f hf).unit.app M).hom =
      (ModuleCat.extendRestrictScalarsAdj.{v} f).unit.app M.obj ≫
        (f.finiteModulesRestrictScalarsCompιIso hf).inv.app
          (f.finiteModulesExtendScalars.obj M) := by
  refine (Adjunction.map_restrictFullyFaithful_unit_app
    (ModuleCat.extendRestrictScalarsAdj.{v} f) (ModuleCat.isFG R).fullyFaithfulι
    (ModuleCat.isFG S).fullyFaithfulι (f.finiteModulesExtendScalarsCompιIso).symm
    (f.finiteModulesRestrictScalarsCompιIso hf).symm M).trans ?_
  rw [Iso.symm_hom, Iso.symm_hom, finiteModulesExtendScalarsCompιIso_inv_app]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) ((ModuleCat.restrictScalars f).map_id _)).trans
    (Category.id_comp _))

/-- The counit of `RingHom.finiteModulesExtendRestrictScalarsAdj` is that of
`ModuleCat.extendRestrictScalarsAdj`, after the identification
`RingHom.finiteModulesRestrictScalarsCompιIso` of the underlying module. -/
@[simp]
theorem RingHom.finiteModulesExtendRestrictScalarsAdj_counit_app_hom
    (N : FGModuleCat.{max v u₂} S) :
    ((finiteModulesExtendRestrictScalarsAdj.{u₁, u₂, v} f hf).counit.app N).hom =
      (ModuleCat.extendScalars f).map ((f.finiteModulesRestrictScalarsCompιIso hf).hom.app N) ≫
        (ModuleCat.extendRestrictScalarsAdj.{v} f).counit.app N.obj := by
  refine (Adjunction.map_restrictFullyFaithful_counit_app
    (ModuleCat.extendRestrictScalarsAdj.{v} f) (ModuleCat.isFG R).fullyFaithfulι
    (ModuleCat.isFG S).fullyFaithfulι (f.finiteModulesExtendScalarsCompιIso).symm
    (f.finiteModulesRestrictScalarsCompιIso hf).symm N).trans ?_
  simp only [Iso.symm_inv, finiteModulesExtendScalarsCompιIso_hom_app]
  exact Category.id_comp _

end Adjunction

/-- For `R S : Type u`, extension of scalars `FGModuleCat.{u} R ⥤ FGModuleCat.{u} S` of finitely
generated modules is braided monoidal. -/
noncomputable instance RingHom.finiteModulesExtendScalarsBraided {R S : Type u} [CommRing R]
    [CommRing S] (f : R →+* S) : f.finiteModulesExtendScalars.Braided :=
  (ModuleCat.isFG S).braidedLift ((ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars f) _

/-- `RingHom.finiteModulesExtendScalarsCompιIso` is an isomorphism of monoidal functors. -/
instance RingHom.isMonoidal_finiteModulesExtendScalarsCompιIso_hom {R S : Type u} [CommRing R]
    [CommRing S] (f : R →+* S) :
    NatTrans.IsMonoidal (finiteModulesExtendScalarsCompιIso.{u, u, u} f).hom :=
  ObjectProperty.isMonoidal_liftCompιIso_hom _ _ _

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

/-- Extension of scalars of a finitely generated module `M` along `algebraMap R S` is
isomorphic to `S ⊗[R] M`. -/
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

/-- Under the isomorphism `extendScalarsAlgebraMapIso` with `S ⊗[R] R`, the unit comparison of
extension of scalars sends `s` to `s ⊗ 1`. -/
@[simp↓]
theorem extendScalarsAlgebraMapIso_ε_apply (s : S) :
    (ε (algebraMap R S).finiteModulesExtendScalars ≫
      (extendScalarsAlgebraMapIso (𝟙_ (FGModuleCat.{u} R))).hom).hom.hom s = s ⊗ₜ[R] (1 : R) := by
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    RingHom.finiteModulesExtendScalars_ε_hom, extendScalarsAlgebraMapIso_hom_hom]
  exact ModuleCat.extendScalarsAlgebraMapIso_ε_apply s

/-- Under the isomorphisms `extendScalarsAlgebraMapIso` with `S ⊗[R] M`, `S ⊗[R] N` and
`S ⊗[R] (M ⊗[R] N)`, the tensor comparison of extension of scalars sends `(s ⊗ m) ⊗ (t ⊗ n)` to
`st ⊗ (m ⊗ n)`. -/
@[simp↓]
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
