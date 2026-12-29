/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Effective epimorphisms and Yoneda evaluation in subcanonical sites

In a subcanonical Grothendieck site `(C, J)`, every representable presheaf
`CategoryTheory.yoneda.obj W` is a `J`-sheaf. Consequently, any family of
morphisms to `V` which generates a `J`-covering sieve is an effective epimorphic family
(`CategoryTheory.GrothendieckTopology.effectiveEpiFamily_of_generate_ofArrows_mem`), so a single
morphism `f : U ⟶ V` with this property is an effective epimorphism
(`CategoryTheory.GrothendieckTopology.effectiveEpi_of_generate_singleton_mem`). Evaluating
`J.yoneda.map g` on a section `f` postcomposes `f` with `g`
(`CategoryTheory.GrothendieckTopology.yoneda_map_hom_app_apply`).

Every sheaf of types `F` is covered by representable sheaves: the family of all morphisms
`J.uliftYoneda.obj U ⟶ F`, indexed by the sections of `F`, is an effective epimorphic family
(`CategoryTheory.GrothendieckTopology.effectiveEpiFamily_uliftYonedaEquiv_symm`). A compatible
family of maps out of these representables descends to `F` by the Yoneda lemma, since a morphism
in the category of elements of `F` gives a pair of maps identified by the family. This is the
form of the density of representables used to test finiteness conditions, such as
quasicompactness, on the covers of a sheaf.
-/

public section

universe w v u

open CategoryTheory Opposite

namespace CategoryTheory.GrothendieckTopology

/-- In a subcanonical site, a family of morphisms which generates a covering sieve is an effective
epimorphic family: morphisms on its members which agree wherever two members meet descend uniquely
to the target. -/
theorem effectiveEpiFamily_of_generate_ofArrows_mem {C : Type*} [Category* C]
    (J : GrothendieckTopology C) [J.Subcanonical] {ι : Type*} {V : C} {U : ι → C}
    (f : ∀ i, U i ⟶ V) (hf : Sieve.generate (.ofArrows U f) ∈ J V) : EffectiveEpiFamily U f := by
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  exact fun W ↦ (Subcanonical.isSheaf_of_isRepresentable (J := J) _).isSheafFor _ hf

/-- In a subcanonical site, a morphism whose singleton generates a covering sieve is an effective
epimorphism. -/
theorem effectiveEpi_of_generate_singleton_mem {C : Type*} [Category* C]
    (J : GrothendieckTopology C) [J.Subcanonical] {U V : C} (f : U ⟶ V)
    (hf : Sieve.generate (.singleton f) ∈ J V) : EffectiveEpi f := by
  rw [effectiveEpi_iff_effectiveEpiFamily]
  exact J.effectiveEpiFamily_of_generate_ofArrows_mem _ (by rwa [Presieve.ofArrows_pUnit])

/-- Evaluating the sheaf Yoneda morphism `J.yoneda.map g` on a section `f : W.unop ⟶ X`
postcomposes `f` with `g`. -/
@[simp]
lemma yoneda_map_hom_app_apply {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [J.Subcanonical] {X Y : C} (g : X ⟶ Y) (W : Cᵒᵖ) (f : W.unop ⟶ X) :
    ((J.yoneda.map g).hom.app W) f = f ≫ g := by
  simp

section Density

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]

/-- The descent data of the family of all maps from representable sheaves to a sheaf `F`: a
compatible family of maps `J.uliftYoneda.obj U ⟶ W` corresponds, by the Yoneda lemma, to
compatible elements of `W`, which form a morphism `F ⟶ W`. -/
private noncomputable def effectiveEpiFamilyStructUliftYonedaEquivSymm
    (F : Sheaf J (Type (max v w))) :
    EffectiveEpiFamilyStruct (fun a : Σ U : C, F.obj.obj (op U) ↦ J.uliftYoneda.{w}.obj a.fst)
      (fun a ↦ J.uliftYonedaEquiv.symm a.snd) where
  desc {W} e h := ObjectProperty.homMk
    { app U := TypeCat.ofHom fun x ↦ J.uliftYonedaEquiv (e ⟨U.unop, x⟩)
      naturality U V f := by
        ext x
        -- The element `F.map f x` restricts `x` along `f`, so the two maps out of the
        -- representable on `V` are identified by the family.
        have hx := h ⟨V.unop, F.obj.map f x⟩ ⟨U.unop, x⟩ (𝟙 _) (J.uliftYoneda.map f.unop)
          (by rw [Category.id_comp, uliftYonedaEquiv_symm_map])
        rw [Category.id_comp] at hx
        dsimp
        rw [hx, uliftYonedaEquiv_naturality'] }
  fac {W} e h a := by
    apply J.uliftYonedaEquiv.injective
    simp [uliftYonedaEquiv_comp]
  uniq {W} e h m hm := by
    ext U x
    have hx := congrArg J.uliftYonedaEquiv (hm ⟨U.unop, x⟩)
    rw [uliftYonedaEquiv_comp, Equiv.apply_symm_apply] at hx
    simpa using hx

/-- In a subcanonical site, every sheaf of types `F` is covered by representable sheaves: the
family of the morphisms `J.uliftYoneda.obj U ⟶ F` corresponding to the sections of `F` is an
effective epimorphic family. -/
theorem effectiveEpiFamily_uliftYonedaEquiv_symm (F : Sheaf J (Type (max v w))) :
    EffectiveEpiFamily (fun a : Σ U : C, F.obj.obj (op U) ↦ J.uliftYoneda.{w}.obj a.fst)
      (fun a ↦ J.uliftYonedaEquiv.symm a.snd) :=
  ⟨⟨effectiveEpiFamilyStructUliftYonedaEquivSymm J F⟩⟩

end Density

end CategoryTheory.GrothendieckTopology
