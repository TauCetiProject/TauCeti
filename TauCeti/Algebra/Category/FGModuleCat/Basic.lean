/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Retract

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finitely generated modules

This file provides general results about Mathlib's category of finitely generated modules.
Additivity of finite-free rank on biproducts makes dimension a split-additive invariant, which
feeds the Grothendieck-group computation for finite-dimensional vector spaces.

## Main results

* `ModuleCat.isFG_isClosedUnderQuotients`, `ModuleCat.isFG_isClosedUnderSubobjects`: finitely
  generated modules are closed under quotients (hence under isomorphisms and retracts), and over
  a left Noetherian ring under subobjects. They also contain zero and are closed under finite
  products, so `FGModuleCat R` inherits binary and finite biproducts.
* `FGModuleCat.hom_hom_ofHom`: the linear map underlying `FGModuleCat.ofHom f` is `f`, the
  analogue of Mathlib's `ModuleCat.hom_ofHom`.
* `FGModuleCat.forget₂_obj`, `FGModuleCat.forget₂_map`: the forgetful functor to `ModuleCat R`
  takes underlying modules and morphisms.
* `FGModuleCat.forget₂_additive`, `FGModuleCat.forget₂_linear`: the forgetful functor to
  `ModuleCat R` is additive over any ring and `S`-linear whenever `ModuleCat R` is.
* `FGModuleCat.finite_comp_forget₂_obj`, `FGModuleCat.finite_forget₂_obj`: the values of the
  forgetful functor to `ModuleCat R` (and of any functor composed with it) are finitely generated
  modules.
* `FGModuleCat.hom_hom_add`, `FGModuleCat.hom_hom_smul`: morphisms of finitely generated modules
  add and scale pointwise, the companions of Mathlib's `FGModuleCat.hom_hom_comp` and
  `FGModuleCat.hom_hom_id`.
* `FGModuleCat.mono_iff_injective`, `FGModuleCat.preservesMonomorphisms_ι`,
  `FGModuleCat.preservesEpimorphisms_ι`, `FGModuleCat.epi_iff_surjective`, `FGModuleCat.balanced`:
  monomorphisms and epimorphisms in `FGModuleCat R` are precisely the injective and surjective
  linear maps, so `FGModuleCat R` is a balanced category over any ring.
* `FGModuleCat.preservesLimitsOfSize_ι`: over any ring, the inclusion of `FGModuleCat R` into
  `ModuleCat R` preserves all limits that exist in `FGModuleCat R`.
* `FGModuleCat.biprodIsoProd`: the biproduct of two finitely generated modules is their product,
  the analogue of Mathlib's `ModuleCat.biprodIsoProd`, with its projection lemmas
  `FGModuleCat.biprodIsoProd_inv_comp_fst` and `FGModuleCat.biprodIsoProd_inv_comp_snd`.
* `FGModuleCat.finrank_biprod`: rank is additive on biproducts of finite free modules.
* `FGModuleCat.homLinearEquivOfIsScalarTower`: for an algebra `R` over a commutative semiring `k`,
  morphisms into `X : FGModuleCat R` identify `k`-linearly with the `R`-linear maps into `X` for
  any compatible `k`-action on `X`, rather than the category's restricted scalar action.
* `FGModuleCat.forget₂Braided`: over a commutative ring, the forgetful functor to `ModuleCat R`
  is braided.
* `FGModuleCat.braiding_hom_hom_hom`: the braiding of finitely generated modules is the swap
  `TensorProduct.comm` of the tensor product.
* `FGModuleCat.whiskerRight_hom_hom`: right whiskering of finitely generated modules is
  `LinearMap.rTensor`.
* `FGModuleCat.tensorUnitHomLinearEquiv`: morphisms `𝟙_ (FGModuleCat R) ⟶ W` identify `R`-linearly
  with `W` by evaluation at `1`, intertwining postcomposition with the underlying linear map
  (`FGModuleCat.tensorUnitHomLinearEquiv_comp_rightComp`,
  `FGModuleCat.conj_tensorUnitHomLinearEquiv_rightComp`).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace ModuleCat

/-! ### Closure properties of `ModuleCat.isFG` -/

variable (R : Type u) [Ring R]

/-- **Finitely generated modules are closed under quotients**: a quotient of a finitely generated
module is finitely generated. This also yields closure under isomorphisms and stability under
retracts. -/
instance isFG_isClosedUnderQuotients :
    (ModuleCat.isFG.{v} R).IsClosedUnderQuotients where
  prop_of_epi f _ hX := by
    rw [ModuleCat.isFG_iff] at hX ⊢
    exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).1 inferInstance)

/-- **Over a left Noetherian ring, finitely generated modules are closed under subobjects**: a
submodule of a finitely generated module is finitely generated. -/
instance isFG_isClosedUnderSubobjects [IsNoetherianRing R] :
    (ModuleCat.isFG.{v} R).IsClosedUnderSubobjects where
  prop_of_mono f _ hY := by
    rw [ModuleCat.isFG_iff] at hY ⊢
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).1 inferInstance)

/-- The zero module `PUnit` is finitely generated. -/
instance isFG_containsZero : (ModuleCat.isFG.{v} R).ContainsZero where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    (ModuleCat.isFG_iff _).mpr inferInstance⟩

/-- Finitely generated modules are closed under binary products. -/
instance isFG_isClosedUnderBinaryProducts : (ModuleCat.isFG.{v} R).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦ by
    have : Module.Finite R M := (ModuleCat.isFG_iff M).mp hM
    have : Module.Finite R N := (ModuleCat.isFG_iff N).mp hN
    exact (ModuleCat.isFG_iff _).mpr
      (Module.Finite.equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm)

/-- Finitely generated modules are closed under finite products. -/
instance isFG_isClosedUnderFiniteProducts : (ModuleCat.isFG.{v} R).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

end ModuleCat

namespace FGModuleCat

section Ring

/-- The inclusion of finitely generated modules into all modules is additive, over any ring.
Mathlib provides this only over a commutative ring and in a single universe. -/
instance forget₂_additive (R : Type u) [Ring R] :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).Additive :=
  -- The full-subcategory `HasForget₂` instance defines `forget₂` as the inclusion `P.ι`, so the
  -- instance of `(ModuleCat.isFG R).ι` transfers by `inferInstanceAs`.
  inferInstanceAs ((ModuleCat.isFG.{v} R).ι.Additive)

/-- The inclusion of finitely generated modules into all modules is `S`-linear whenever
`ModuleCat R` is, over any ring and in any universe. Mathlib provides this only over a commutative
ring in a single universe. -/
instance forget₂_linear (R : Type u) [Ring R] (S : Type w) [Semiring S]
    [Linear S (ModuleCat.{v} R)] :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).Linear S :=
  inferInstanceAs ((ModuleCat.isFG.{v} R).ι.Linear S)

variable {R : Type u} [Ring R]

/-- The linear map underlying `FGModuleCat.ofHom f` is `f`. -/
@[simp]
theorem hom_hom_ofHom {V W : Type v} [AddCommGroup V] [Module R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Finite R W] (f : V →ₗ[R] W) :
    (FGModuleCat.ofHom f).hom.hom = f :=
  (rfl)

/-- The forgetful functor from finitely generated modules sends an object to its underlying
module: it is the inclusion of a full subcategory. -/
@[simp]
theorem forget₂_obj (X : FGModuleCat.{v} R) :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X = X.obj :=
  rfl

/-- The forgetful functor from finitely generated modules sends a morphism to its underlying
morphism of modules. -/
@[simp]
theorem forget₂_map {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f = f.hom :=
  rfl

/-- The values of a functor to finitely generated modules, regarded as modules, are finitely
generated. This lets results stated for functors `F : D ⥤ ModuleCat R` with finitely generated
values, such as `CategoryTheory.Functor.reconstructionEquivalence`, apply to a functor
`w : D ⥤ FGModuleCat R` through `w ⋙ forget₂ (FGModuleCat R) (ModuleCat R)`. -/
instance finite_comp_forget₂_obj {D : Type*} [Category* D] (F : D ⥤ FGModuleCat.{v} R) (X : D) :
    Module.Finite R ((F ⋙ forget₂ (FGModuleCat R) (ModuleCat R)).obj X) :=
  (F.obj X).property

/-- The values of the forgetful functor from finitely generated modules are finitely generated
modules. -/
instance finite_forget₂_obj (X : FGModuleCat.{v} R) :
    Module.Finite R ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X) :=
  X.property

/-- The linear map underlying a sum of morphisms of finitely generated modules is the sum of the
linear maps underlying them: addition of morphisms in a full subcategory of `ModuleCat R` is the
addition of the underlying linear maps. -/
@[simp]
theorem hom_hom_add {V W : FGModuleCat.{v} R} (f g : V ⟶ W) :
    (f + g).hom.hom = f.hom.hom + g.hom.hom :=
  (rfl)

end Ring

section EpiMono

variable {R : Type u} [Ring R]

/-- **Testing on a cyclic submodule**: a morphism out of `X` composes to zero with the inclusion of
the cyclic submodule `R ∙ x` exactly when it kills `x`. -/
@[simp]
theorem span_singleton_subtype_comp_eq_zero_iff (X : FGModuleCat.{v} R)
    {Y : FGModuleCat.{v} R} (x : X.obj) (f : X ⟶ Y) :
    (ObjectProperty.homMk (ModuleCat.ofHom (R ∙ x).subtype) : FGModuleCat.of R (R ∙ x) ⟶ X) ≫ f =
      0 ↔ f.hom.hom x = 0 := by
  rw [FGModuleCat.hom_ext_iff, hom_hom_comp, ObjectProperty.zero_hom, ModuleCat.hom_zero]
  simp only [ObjectProperty.homMk_hom, ModuleCat.hom_ofHom]
  rw [← LinearMap.le_ker_iff_comp_subtype_eq_zero, Submodule.span_singleton_le_iff_mem,
    LinearMap.mem_ker]

/-- The inclusion of the cyclic submodule `R ∙ x` into `X` is zero exactly when `x` is. -/
@[simp]
theorem span_singleton_subtype_eq_zero_iff (X : FGModuleCat.{v} R) (x : X.obj) :
    (ObjectProperty.homMk (ModuleCat.ofHom (R ∙ x).subtype) : FGModuleCat.of R (R ∙ x) ⟶ X) =
      0 ↔ x = 0 := by
  simpa using X.span_singleton_subtype_comp_eq_zero_iff x (𝟙 X)

/-- **Monomorphisms of finitely generated modules are the injective linear maps**: an element killed
by a monomorphism generates a cyclic submodule whose inclusion it kills, and conversely the
inclusion into `ModuleCat R` is faithful and therefore reflects monomorphisms. -/
theorem mono_iff_injective {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom.hom :=
  ⟨fun _ ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦
      (X.span_singleton_subtype_eq_zero_iff x).1 <|
        (cancel_mono f).1 (((X.span_singleton_subtype_comp_eq_zero_iff x f).2 hx).trans
          zero_comp.symm),
    fun hf ↦ (ModuleCat.isFG.{v} R).ι.mono_of_mono_map ((ModuleCat.mono_iff_injective f.hom).2 hf)⟩

/-- **A monomorphism of finitely generated modules is injective**: the inclusion
`FGModuleCat R ⥤ ModuleCat R` preserves monomorphisms, over any ring `R`. -/
instance preservesMonomorphisms_ι (R : Type u) [Ring R] :
    (ModuleCat.isFG.{v} R).ι.PreservesMonomorphisms where
  preserves f _ :=
    (ModuleCat.mono_iff_injective _).2 ((FGModuleCat.mono_iff_injective f).1 inferInstance)

/-- **Limits of finitely generated modules are computed in all modules**: over any ring `R`, the
inclusion `FGModuleCat R ⥤ ModuleCat R` preserves every limit that exists in `FGModuleCat R`. -/
instance preservesLimitsOfSize_ι (R : Type u) [Ring R] :
    PreservesLimitsOfSize.{w', w} (ModuleCat.isFG.{v} R).ι where
  preservesLimitsOfShape := { preservesLimit {K} := ⟨fun {c} hc ↦ by
      have hzero (a : c.pt.obj) (ha : ∀ j, (c.π.app j).hom.hom a = 0) : a = 0 :=
        (span_singleton_subtype_eq_zero_iff c.pt a).1 <| hc.hom_ext fun j ↦
          ((span_singleton_subtype_comp_eq_zero_iff c.pt a _).2 (ha j)).trans zero_comp.symm
      have hinj (a b : c.pt.obj) (hab : ∀ j, (c.π.app j).hom.hom a = (c.π.app j).hom.hom b) :
          a = b := sub_eq_zero.1 <| hzero _ fun j ↦ by rw [map_sub, hab, sub_self]
      have hex (s : Cone (K ⋙ (ModuleCat.isFG.{v} R).ι)) (x : s.pt) :
          ∃ a : c.pt.obj, ∀ j, (c.π.app j).hom.hom a = (s.π.app j).hom x := by
        -- The cone `s` restricts to the finitely generated submodule `R ∙ x`; lift it there.
        let N := Submodule.span R {x}
        let t : Cone K :=
          { pt := FGModuleCat.of R N
            π := { app := fun j ↦ ObjectProperty.homMk (ModuleCat.ofHom N.subtype ≫ s.π.app j)
                   naturality := fun i j f ↦ ObjectProperty.hom_ext _ (by simp [← s.w f]) } }
        let y : N := ⟨x, Submodule.mem_span_singleton_self x⟩
        exact ⟨(hc.lift t).hom.hom y, fun j ↦ by
          rw [← LinearMap.comp_apply, ← FGModuleCat.hom_hom_comp, hc.fac]
          simp [t, y]⟩
      choose l hl using hex
      exact ⟨{
        lift s := ModuleCat.ofHom
          { toFun := l s
            map_add' x y := hinj _ _ fun j ↦ by simp only [map_add, hl]
            map_smul' r x := hinj _ _ fun j ↦ by simp only [map_smul, hl, RingHom.id_apply] }
        fac s j := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by simpa using hl s x j
        uniq s m hm := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ hinj _ _ fun j ↦ by
          simpa [hl] using congr(($(hm j)).hom x) }⟩⟩ }

/-- **An epimorphism of finitely generated modules is surjective**: the inclusion
`FGModuleCat R ⥤ ModuleCat R` preserves epimorphisms, over any ring `R`. -/
instance preservesEpimorphisms_ι (R : Type u) [Ring R] :
    (ModuleCat.isFG.{v} R).ι.PreservesEpimorphisms :=
  (ModuleCat.isFG.{v} R).preservesEpimorphisms_ι_of_isNormalMonoCategory

/-- **Epimorphisms of finitely generated modules are the surjective linear maps**: the inclusion
into `ModuleCat R` preserves and reflects epimorphisms. -/
theorem epi_iff_surjective {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.hom.hom :=
  ((ModuleCat.isFG.{v} R).ι.epi_map_iff_epi f).symm.trans (ModuleCat.epi_iff_surjective f.hom)

/-- An epimorphism onto a finitely generated module remains epic after precomposition
with a suitable map from a finitely generated module. -/
theorem exists_epi_comp (X : FGModuleCat.{v} R) {Y : ModuleCat.{v} R}
    (f : Y ⟶ X.obj) [Epi f] : ∃ (P : FGModuleCat.{v} R) (i : P.obj ⟶ Y), Epi (i ≫ f) := by
  have : Module.Finite R X.obj := X.property
  have htop := (ModuleCat.epi_iff_range_eq_top f).mp inferInstance
  obtain ⟨N, hN, hmap⟩ := Module.Finite.fg_top.exists_fg_map_eq_of_le_range htop.ge
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  exact ⟨of R N, ModuleCat.ofHom N.subtype, (ModuleCat.epi_iff_range_eq_top _).mpr
    ((LinearMap.range_domRestrict N f.hom).trans hmap)⟩

/-- **Finitely generated modules form a balanced category**: a morphism of finitely generated
modules that is both a monomorphism and an epimorphism is an isomorphism, over any ring. -/
instance balanced (R : Type u) [Ring R] : Balanced (FGModuleCat.{v} R) :=
  (ModuleCat.isFG.{v} R).ι.balanced_of_preserves

end EpiMono

section Biproducts

/-- The biproduct of two finitely generated modules is their product, the analogue of Mathlib's
`ModuleCat.biprodIsoProd`. -/
noncomputable def biprodIsoProd {R : Type u} [Ring R]
    (X Y : FGModuleCat.{v} R) : (X ⊞ Y : FGModuleCat.{v} R) ≅ FGModuleCat.of R (X × Y) :=
  letI F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  F.preimageIso (F.mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd X.obj Y.obj)

private theorem forget₂_map_biprodIsoProd_inv {R : Type u} [Ring R] (X Y : FGModuleCat.{v} R) :
    letI F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
    letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
    F.map (biprodIsoProd X Y).inv =
      (ModuleCat.biprodIsoProd X.obj Y.obj).inv ≫ (F.mapBiprod X Y).inv := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
  rw [biprodIsoProd, Functor.preimageIso_inv, Functor.map_preimage, Iso.trans_inv]

/-- The inverse of `FGModuleCat.biprodIsoProd` followed by the first biproduct projection is the
first product projection. -/
@[simp, elementwise]
theorem biprodIsoProd_inv_comp_fst {R : Type u} [Ring R] (X Y : FGModuleCat.{v} R) :
    (biprodIsoProd X Y).inv ≫ biprod.fst = ofHom (LinearMap.fst R X Y) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
  apply (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map_injective
  rw [Functor.map_comp, forget₂_map_biprodIsoProd_inv, Category.assoc,
    Functor.mapBiprod_inv_map_fst]
  -- The forgetful functor sends `X` to `X.obj` and `FGModuleCat.ofHom f` to `ModuleCat.ofHom f`
  -- definitionally, so Mathlib's projection lemma closes the goal up to that unfolding.
  exact ModuleCat.biprodIsoProd_inv_comp_fst _ _

/-- The inverse of `FGModuleCat.biprodIsoProd` followed by the second biproduct projection is the
second product projection. -/
@[simp, elementwise]
theorem biprodIsoProd_inv_comp_snd {R : Type u} [Ring R] (X Y : FGModuleCat.{v} R) :
    (biprodIsoProd X Y).inv ≫ biprod.snd = ofHom (LinearMap.snd R X Y) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
  apply (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map_injective
  rw [Functor.map_comp, forget₂_map_biprodIsoProd_inv, Category.assoc,
    Functor.mapBiprod_inv_map_snd]
  -- As for `biprodIsoProd_inv_comp_fst`.
  exact ModuleCat.biprodIsoProd_inv_comp_snd _ _

/-- The rank of a biproduct of finite free modules is the sum of their ranks. -/
@[simp]
theorem finrank_biprod (R : Type u) [Ring R] [StrongRankCondition R]
    (X Y : FGModuleCat.{v} R) [Module.Free R X] [Module.Free R Y] :
    Module.finrank R ((X ⊞ Y : FGModuleCat.{v} R) : Type v) =
      Module.finrank R X + Module.finrank R Y :=
  (isoToLinearEquiv (biprodIsoProd X Y)).finrank_eq.trans Module.finrank_prod

end Biproducts

section Algebra

open scoped ModuleCat.Algebra

/-- The linear map underlying a scalar multiple of a morphism of finitely generated modules over an
`S`-algebra is the scalar multiple of the underlying linear map, for any compatible `S`-action on
the codomain.

This is not a simp lemma: `ObjectProperty.smul_hom` and `ModuleCat.hom_smul` already rewrite the
left-hand side, to the scalar action induced by `algebraMap S R`. -/
theorem hom_hom_smul {S : Type w} [CommSemiring S] {R : Type u} [Ring R] [Algebra S R]
    {V W : FGModuleCat.{v} R} [Module S W] [IsScalarTower S R W] (s : S) (f : V ⟶ W) :
    (s • f).hom.hom = s • f.hom.hom := by
  ext x
  rw [← ObjectProperty.ι_map, Functor.map_smul, ObjectProperty.ι_map, LinearMap.smul_apply]
  -- Under `ModuleCat.Algebra`, `s • f.hom` acts on the codomain via
  -- `Module.compHom _ (algebraMap S R)` (rather than the given `[Module S W]` instance), so
  -- `(s • f.hom).hom x` unfolds definitionally to `algebraMap S R s • f.hom.hom x`.
  exact algebraMap_smul R s (f.hom.hom x)

variable (k : Type w) [CommSemiring k] {R : Type u} [Ring R] [Algebra k R]

/-- Category morphisms into `X : FGModuleCat R` identify with `R`-linear maps into `X`, respecting
a given compatible `k`-action on `X` rather than the category's restricted scalar action. -/
def homLinearEquivOfIsScalarTower (N X : FGModuleCat.{v} R) [Module k X] [IsScalarTower k R X] :
    (N ⟶ X) ≃ₗ[k] (N →ₗ[R] X) :=
  (InducedCategory.homAddEquiv.trans ModuleCat.homAddEquiv).toLinearEquiv
    fun c f ↦ hom_hom_smul c f

/-- The comparison preserves the underlying linear map. -/
@[simp]
theorem homLinearEquivOfIsScalarTower_apply (N X : FGModuleCat.{v} R) [Module k X]
    [IsScalarTower k R X] (f : N ⟶ X) :
    homLinearEquivOfIsScalarTower k N X f = f.hom.hom :=
  (rfl)

/-- The inverse comparison bundles a linear map as a category morphism. -/
@[simp]
theorem homLinearEquivOfIsScalarTower_symm_apply (N X : FGModuleCat.{v} R) [Module k X]
    [IsScalarTower k R X] (f : N →ₗ[R] X) :
    (homLinearEquivOfIsScalarTower k N X).symm f = ObjectProperty.homMk (ModuleCat.ofHom f) :=
  (rfl)

end Algebra

section CommRing

open MonoidalCategory

/-- The forgetful functor from finitely generated modules is braided: it is the inclusion of a
full braided monoidal subcategory. -/
noncomputable instance forget₂Braided (R : Type u) [CommRing R] :
    (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).Braided :=
  -- The full-subcategory `HasForget₂` instance defines `forget₂` as the inclusion `P.ι`.
  inferInstanceAs (ModuleCat.isFG.{u} R).ι.Braided

variable {R : Type u} [CommRing R]

/-- The linear map underlying the braiding of finitely generated modules over a commutative ring
is the swap of the factors of the tensor product. -/
@[simp]
theorem braiding_hom_hom_hom (V W : FGModuleCat.{u} R) :
    (β_ V W).hom.hom.hom = (TensorProduct.comm R V W).toLinearMap :=
  (rfl)

/-- The linear map underlying the right whiskering `f ▷ U` of finitely generated modules over a
commutative ring is `LinearMap.rTensor U f`. Not a simp lemma: simp first unfolds `f ▷ U` to the
whiskering in `ModuleCat` via `ObjectProperty.whiskerRight_def`, and Mathlib's
`ModuleCat.hom_whiskerRight` is likewise not a simp lemma. -/
theorem whiskerRight_hom_hom {V W : FGModuleCat.{u} R} (f : V ⟶ W) (U : FGModuleCat.{u} R) :
    (f ▷ U).hom.hom = f.hom.hom.rTensor U :=
  (rfl)

/-- Morphisms out of the monoidal unit `𝟙_ (FGModuleCat R)` identify `R`-linearly with the elements
of the target module by evaluation at `1 : R`. -/
def tensorUnitHomLinearEquiv (W : FGModuleCat.{u} R) :
    (𝟙_ (FGModuleCat.{u} R) ⟶ W) ≃ₗ[R] W :=
  InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
    LinearMap.ringLmapEquivSelf R R W

/-- `tensorUnitHomLinearEquiv` evaluates a morphism out of `𝟙_ (FGModuleCat R)` at `1 : R`. -/
@[simp]
theorem tensorUnitHomLinearEquiv_apply (W : FGModuleCat.{u} R) (f : 𝟙_ (FGModuleCat.{u} R) ⟶ W) :
    tensorUnitHomLinearEquiv W f = f.hom.hom (1 : R) :=
  (rfl)

/-- The inverse of `tensorUnitHomLinearEquiv` sends `w : W` to `LinearMap.toSpanSingleton R W w`. -/
@[simp]
theorem tensorUnitHomLinearEquiv_symm_apply_hom_hom (W : FGModuleCat.{u} R) (w : W) :
    ((tensorUnitHomLinearEquiv W).symm w).hom.hom = LinearMap.toSpanSingleton R W w :=
  (rfl)

/-- `tensorUnitHomLinearEquiv` intertwines postcomposition with `f` and the underlying linear map
of `f`. -/
theorem tensorUnitHomLinearEquiv_comp_rightComp {V W : FGModuleCat.{u} R} (f : V ⟶ W) :
    (tensorUnitHomLinearEquiv W).toLinearMap ∘ₗ Linear.rightComp R (𝟙_ (FGModuleCat.{u} R)) f =
      f.hom.hom ∘ₗ (tensorUnitHomLinearEquiv V).toLinearMap := by
  ext g
  simp [tensorUnitHomLinearEquiv_apply, Linear.rightComp_apply]

/-- Postcomposition on `𝟙_ (FGModuleCat R) ⟶ W` corresponds under `tensorUnitHomLinearEquiv` to the
underlying linear map. -/
theorem conj_tensorUnitHomLinearEquiv_rightComp {W : FGModuleCat.{u} R} (f : W ⟶ W) :
    (tensorUnitHomLinearEquiv W).conj (Linear.rightComp R (𝟙_ (FGModuleCat.{u} R)) f) =
      f.hom.hom := by
  rw [LinearEquiv.conj_apply, tensorUnitHomLinearEquiv_comp_rightComp,
    LinearEquiv.comp_symm_cancel_right]

end CommRing

end FGModuleCat
