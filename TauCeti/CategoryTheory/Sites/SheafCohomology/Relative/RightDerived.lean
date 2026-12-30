/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.ShortExact
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.Sections
import TauCeti.Algebra.Homology.Ext.Corepresentable

/-!
# Relative cohomology as a derived functor

For a morphism `i : U ⟶ V` of a site, let `Γ(V, U; F)` be the group of sections over `V` of an
abelian sheaf `F` whose restriction along `i` vanishes. When `V` is a scheme and `U` the complement
of a closed subset, these are the sections supported in that subset. This file derives the functor
`Γ(V, U; -)`.

Let `Φ` be a functor of free abelian sheaves on the site: morphisms `Φ U ⟶ F` are the sections of
`F` over `U` (`TauCeti.CategoryTheory.FreeSheafSections`). If `Φ i` is a monomorphism, sections of
an injective sheaf extend along `i`, so `0 ⟶ Γ(V, U; F) ⟶ F(V) ⟶ F(U) ⟶ 0` is exact for injective
`F`. The triangle of derived functors `CategoryTheory.ShortComplex.rightDerivedFunctorPlusTriangle`
is then a distinguished triangle

`RΓ(V, U; F) ⟶ RΓ(V, F) ⟶ RΓ(U, F) ⟶ RΓ(V, U; F)⟦1⟧`.

The cohomology of `RΓ(V, U; F)` for a sheaf `F` is the relative cohomology `Extⁿ(coker (Φ i), F)` of
`TauCeti.RelativeExt`.

## Main declarations

* `TauCeti.CategoryTheory.sectionsVanishingAlong J i`: the functor `Γ(V, U; -)`;
* `TauCeti.CategoryTheory.sectionsVanishingAlongShortComplex J i`: the complex
  `Γ(V, U; -) ⟶ Γ(V, -) ⟶ Γ(U, -)`, short exact on injective sheaves by
  `TauCeti.CategoryTheory.FreeSheafSections.shortExact_sectionsVanishingAlongShortComplex`;
* `TauCeti.CategoryTheory.sectionsVanishingAlongShortComplexMap`: its functoriality in commutative
  squares;
* `TauCeti.CategoryTheory.FreeSheafSections.relativeExtAddEquivRightDerived`: relative cohomology
  is the classical right derived functor of `Γ(V, U; -)`;
* `TauCeti.CategoryTheory.FreeSheafSections.homologyRelativeAddEquiv`: relative cohomology is the
  cohomology of `RΓ(V, U; F)`.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w' w₁ w₂ w v u

namespace TauCeti

namespace CategoryTheory

noncomputable section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The functor `Γ(V, U; -)` sending an abelian sheaf `F` to the group of its sections over `V`
whose restriction along `i : U ⟶ V` vanishes. -/
@[expose]
def sectionsVanishingAlong {U V : C} (i : U ⟶ V) :
    Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj F := .of (F.obj.map i.op).hom.ker
  map {F G} f := AddCommGrpCat.ofHom <|
    ((f.hom.app (op V)).hom.comp (AddSubgroup.subtype _)).codRestrict _ fun s ↦ by
      rw [AddMonoidHom.mem_ker]
      exact (ConcreteCategory.congr_hom (f.hom.naturality i.op) s.val).symm.trans
        ((congrArg _ ((AddMonoidHom.mem_ker).1 s.property)).trans (f.hom.app (op U)).hom.map_zero)

instance {U V : C} (i : U ⟶ V) : (sectionsVanishingAlong.{w} J i).Additive where
  map_add := by
    intro F G f g
    ext s
    exact Subtype.ext rfl

/-- The inclusion of the sections over `V` vanishing along `i : U ⟶ V` in all sections over `V`. -/
@[expose, simps]
def sectionsVanishingAlongι {U V : C} (i : U ⟶ V) :
    sectionsVanishingAlong.{w} J i ⟶ (sheafSections J AddCommGrpCat.{w}).obj (op V) where
  app F := AddCommGrpCat.ofHom (AddSubgroup.subtype _)

/-- The complex `Γ(V, U; -) ⟶ Γ(V, -) ⟶ Γ(U, -)` of functors on abelian sheaves, for a morphism
`i : U ⟶ V` of a site. -/
@[expose, simps]
def sectionsVanishingAlongShortComplex {U V : C} (i : U ⟶ V) :
    ShortComplex (Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w}) where
  X₁ := sectionsVanishingAlong J i
  X₂ := (sheafSections J _).obj (op V)
  X₃ := (sheafSections J _).obj (op U)
  f := sectionsVanishingAlongι J i
  g := (sheafSections J _).map i.op
  zero := by
    ext F s
    exact (AddMonoidHom.mem_ker).1 s.property

instance {U V : C} (i : U ⟶ V) :
    (sectionsVanishingAlongShortComplex.{w} J i).X₁.Additive :=
  inferInstanceAs (sectionsVanishingAlong J i).Additive

instance {U V : C} (i : U ⟶ V) :
    (sectionsVanishingAlongShortComplex.{w} J i).X₂.Additive :=
  inferInstanceAs ((sheafSections J _).obj (op V)).Additive

instance {U V : C} (i : U ⟶ V) :
    (sectionsVanishingAlongShortComplex.{w} J i).X₃.Additive :=
  inferInstanceAs ((sheafSections J _).obj (op U)).Additive

/-- A commutative square of a site induces a morphism of the complexes
`Γ(V, U; -) ⟶ Γ(V, -) ⟶ Γ(U, -)`, given by restriction of sections. -/
@[expose, simps]
def sectionsVanishingAlongShortComplexMap {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U)
    (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) :
    sectionsVanishingAlongShortComplex.{w} J i ⟶ sectionsVanishingAlongShortComplex J i' where
  τ₁ :=
    { app F := AddCommGrpCat.ofHom <|
        ((F.obj.map b.op).hom.comp (AddSubgroup.subtype _)).codRestrict _ fun s ↦ by
          have h := ConcreteCategory.congr_hom (F.obj.congr_map (congrArg Quiver.Hom.op w)) s.val
          rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
          exact AddMonoidHom.mem_ker.2 (h.trans
            ((congrArg _ ((AddMonoidHom.mem_ker).1 s.property)).trans
              (F.obj.map a.op).hom.map_zero))
      naturality F G f := by
        ext s
        exact Subtype.ext (ConcreteCategory.congr_hom (f.hom.naturality b.op) s.val).symm }
  τ₂ := (sheafSections J _).map b.op
  τ₃ := (sheafSections J _).map a.op
  comm₁₂ := rfl
  comm₂₃ := by
    dsimp only [sectionsVanishingAlongShortComplex]
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, w]

namespace FreeSheafSections

variable {J} [HasSheafify J AddCommGrpCat.{w}] {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}}
  (e : FreeSheafSections Φ) {U V : C} (i : U ⟶ V)

/-- The relative free sheaf `coker (Φ i)` corepresents the sections over `V` vanishing along
`i : U ⟶ V`. -/
private def corepresentableBySectionsVanishingAlong :
    (sectionsVanishingAlong J i ⋙ forget AddCommGrpCat).CorepresentableBy
      (relativeCokernel Φ i) where
  homEquiv {F} := (e.relativeHomEquiv i F).toEquiv
  homEquiv_comp g f := Subtype.ext (e.relativeHomEquiv_naturality_right i f g)

omit [HasSheafify J AddCommGrpCat.{w}] in
include e in
/-- If `Φ i` is a monomorphism, then sections of an injective sheaf extend along `i : U ⟶ V`, and
`0 ⟶ Γ(V, U; F) ⟶ Γ(V, F) ⟶ Γ(U, F) ⟶ 0` is exact for every injective abelian sheaf `F`. -/
theorem shortExact_sectionsVanishingAlongShortComplex [Mono (Φ.map i)]
    (F : Sheaf J AddCommGrpCat.{w}) (hF : Injective F) :
    ((sectionsVanishingAlongShortComplex J i).map ((evaluation _ _).obj F)).ShortExact where
  exact := (ShortComplex.ab_exact_iff _).2 fun s hs ↦ ⟨⟨s, AddMonoidHom.mem_ker.2 hs⟩, rfl⟩
  mono_f := (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (AddCommGrpCat.epi_iff_surjective _).2 fun (s : F.obj.obj (op U)) ↦
    ⟨e.equiv V F (Injective.factorThru ((e.equiv U F).symm s) (Φ.map i)),
      (e.equiv_map_comp i _).symm.trans (by
        rw [Injective.comp_factorThru, AddEquiv.apply_symm_apply])⟩

variable [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

/-- **Relative cohomology is a derived functor**: the relative cohomology `Extⁿ(coker (Φ i), F)` is
the `n`-th right derived functor of `Γ(V, U; -)` at `F`. -/
def relativeExtAddEquivRightDerived (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    RelativeExt.{w'} Φ i F n ≃+ ((sectionsVanishingAlong J i).rightDerived n).obj F :=
  (sectionsVanishingAlong J i).extAddEquivRightDerived
    (e.corepresentableBySectionsVanishingAlong i) F n

/-- The identification of relative cohomology with a derived functor is natural in the coefficient
sheaf. -/
theorem relativeExtAddEquivRightDerived_comp_mk₀ {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G)
    {n : ℕ} (x : RelativeExt.{w'} Φ i F n) :
    e.relativeExtAddEquivRightDerived i G n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((sectionsVanishingAlong J i).rightDerived n).map f
        (e.relativeExtAddEquivRightDerived i F n x) :=
  (sectionsVanishingAlong J i).extAddEquivRightDerived_comp_mk₀ _ f x

/-- The identification of relative cohomology with a derived functor carries the map induced by a
commutative square to the one derived from the restriction of sections. -/
theorem relativeExtAddEquivRightDerived_map {U' V' : C} (i' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V)
    (w : i' ≫ b = a ≫ i) (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : RelativeExt.{w'} Φ i F n) :
    e.relativeExtAddEquivRightDerived i' F n (RelativeExt.map Φ F i i' a b w n x) =
      (NatTrans.rightDerived (sectionsVanishingAlongShortComplexMap J i' i a b w).τ₁ n).app F
        (e.relativeExtAddEquivRightDerived i F n x) := by
  rw [RelativeExt.map_apply]
  exact (sectionsVanishingAlong J i).extAddEquivRightDerived_mk₀_comp _ _ _ _
    (fun {G} g ↦ Subtype.ext (e.coe_relativeHomEquiv_map_comp i' i a b w G g)) x

variable [HasDerivedCategory.{w₁} (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{w}]

/-- **Relative cohomology is the cohomology of `RΓ(V, U; F)`**, for an abelian sheaf `F` placed in
degree zero. -/
def homologyRelativeAddEquiv (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
        ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≃+
      RelativeExt.{w'} Φ i F n :=
  (((sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyIso n).app
      F).addCommGroupIsoToAddEquiv.trans (e.relativeExtAddEquivRightDerived i F n).symm

/-- `homologyRelativeAddEquiv` is the identification of the cohomology of `RΓ(V, U; F)` with the
classical right derived functor, followed by the inverse of `relativeExtAddEquivRightDerived`. -/
lemma relativeExtAddEquivRightDerived_homologyRelativeAddEquiv (F : Sheaf J AddCommGrpCat.{w})
    (n : ℕ) (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    e.relativeExtAddEquivRightDerived i F n (e.homologyRelativeAddEquiv i F n x) =
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyIso n).hom.app F x :=
  AddEquiv.apply_symm_apply _ _

/-- The identification of the cohomology of `RΓ(V, U; F)` with relative cohomology is natural in the
coefficient sheaf. -/
theorem homologyRelativeAddEquiv_naturality {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    e.homologyRelativeAddEquiv i G n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).map
          ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.singleFunctor _ 0).map f)) x) =
      (e.homologyRelativeAddEquiv i F n x).comp (Ext.mk₀ f) (add_zero n) := by
  apply (e.relativeExtAddEquivRightDerived i G n).injective
  rw [relativeExtAddEquivRightDerived_homologyRelativeAddEquiv,
    relativeExtAddEquivRightDerived_comp_mk₀,
    relativeExtAddEquivRightDerived_homologyRelativeAddEquiv]
  exact ConcreteCategory.congr_hom
    (((sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyIso n).hom.naturality f) x

end FreeSheafSections

end

end CategoryTheory

end TauCeti
