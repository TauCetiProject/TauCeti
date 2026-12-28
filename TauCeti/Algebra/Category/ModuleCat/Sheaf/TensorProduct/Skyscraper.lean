/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Germ
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

/-!
# Tensor products with skyscraper sheaves

Let `R` be a sheaf of commutative rings on a topological space `X`, `x` a point of `X`, and `T` a
module over the stalk `R_x`. For every sheaf of `R`-modules `G`, the stalk at `x` of the tensor
product of `G` with the skyscraper sheaf `x_* T` is `T ⊗ G_x`, naturally in `G` and `T`
(`TauCeti.SheafOfModules.tensorSkyscraperStalkEquiv`). So every `R_x`-module `T` can be tensored
with the stalks at `x` by tensoring with a sheaf on `X`, and a statement about `N ⊗ -` for all
sheaves of modules `N` gives one about `T ⊗ -` on stalks. No finiteness is assumed.

In particular flatness is a condition on stalks: tensoring with a sheaf of modules `F` is exact if
and only if every stalk `F_x` is a flat `R_x`-module
(`TauCeti.SheafOfModules.preservesFiniteLimits_tensorLeft_iff_forall_flat_stalkFunctor_obj`).

## Main declarations

* `TauCeti.SheafOfModules.tensorSkyscraperStalkEquiv`: the `R_x`-linear equivalence
  `(x_* T ⊗ G)_x ≃ T ⊗ G_x`;
* `TauCeti.SheafOfModules.tensorSkyscraperStalkEquiv_germ`: its value on germs of pure tensors;
* `TauCeti.SheafOfModules.tensorSkyscraperStalkEquiv_symm_tmul`: its inverse on pure tensors;
* `TauCeti.SheafOfModules.stalkMapCommRing_tensorSkyscraperStalkEquiv_symm_tmul`: its naturality
  in `G`;
* `TauCeti.SheafOfModules.stalkMapCommRing_whiskerRight_tensorSkyscraperStalkEquiv_symm_tmul`: its
  naturality in `T`;
* `TauCeti.SheafOfModules.flat_stalkFunctor_obj`: the stalks of a flat sheaf of modules are flat;
* `TauCeti.SheafOfModules.preservesFiniteLimits_tensorLeft_iff_forall_flat_stalkFunctor_obj`: a
  sheaf of modules is flat exactly when all its stalks are.

## References

* [Stacks Project, Lemma 17.17.2](https://stacks.math.columbia.edu/tag/05NE)
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}} (x : X)
  (T : Type u) [AddCommGroup T] [Module ↑(TopCat.Presheaf.stalk R.obj x) T]
  (G : SheafOfModules.{u} (ringCatSheaf R))

/-- The stalk at `x` of the tensor product of a sheaf of modules `G` with the skyscraper sheaf
`x_* T` is `T ⊗ G_x`. -/
def tensorSkyscraperStalkEquiv :
    ↑(TopCat.Presheaf.stalk (skyscraper R x T ⊗ G).val.presheaf x)
      ≃ₗ[↑(TopCat.Presheaf.stalk R.obj x)]
        T ⊗[↑(TopCat.Presheaf.stalk R.obj x)] ↑(TopCat.Presheaf.stalk G.val.presheaf x) :=
  tensorStalkEquivMonoidal R (skyscraper R x T) G x ≪≫ₗ
    TensorProduct.congr (skyscraperStalkEquiv R x T) (.refl _ _)

/-- For a section `s` of `x_* T` and a section `m` of `G` over `U ∋ x`, the equivalence sends the
germ of the section `s ⊗ m` of `x_* T ⊗ G` to the tensor product of the value of `s` with the germ
of `m`. -/
@[simp]
lemma tensorSkyscraperStalkEquiv_germ (U : Opens X) (hx : x ∈ U)
    (s : (skyscraper R x T).val.obj (op U)) (m : G.val.obj (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, Functor.id_obj, sheafCompose_obj_obj,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (tensorSkyscraperStalkEquiv x T G
      (TopCat.Presheaf.germ (skyscraper R x T ⊗ G).val.presheaf U x hx
        ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R))
          (skyscraper R x T) G).app (op U) (s ⊗ₜ[R.obj.obj (op U)] m))) =
      s ⟨hx⟩ ⊗ₜ[↑(TopCat.Presheaf.stalk R.obj x)]
        TopCat.Presheaf.germ G.val.presheaf U x hx m) :=
  -- By definition, the equivalence is `tensorStalkEquivMonoidal` followed by `skyscraperStalkEquiv`
  -- on the first factor.
  (congrArg (TensorProduct.congr (skyscraperStalkEquiv R x T) (.refl _ _))
    (tensorStalkEquivMonoidal_germ R (skyscraper R x T) G x U hx s m)).trans
    (congrArg (· ⊗ₜ _) (skyscraperStalkEquiv_germ x T U hx s))

/-- The inverse equivalence sends `t ⊗ m` to the tensor product of `m` with the element of the
stalk `(x_* T)_x` of value `t`. -/
lemma tensorSkyscraperStalkEquiv_symm_tmul (t : T)
    (m : ↑(TopCat.Presheaf.stalk G.val.presheaf x)) :
    (tensorSkyscraperStalkEquiv x T G).symm (t ⊗ₜ m) =
      (tensorStalkEquivMonoidal R (skyscraper R x T) G x).symm
        ((skyscraperStalkEquiv R x T).symm t ⊗ₜ m) := by
  rfl

variable {G}

/-- The equivalence `(x_* T ⊗ G)_x ≃ T ⊗ G_x` is natural in `G`: on pure tensors, the stalk map of
`x_* T ◁ g` applies the stalk map of `g` to the second factor. -/
theorem stalkMapCommRing_tensorSkyscraperStalkEquiv_symm_tmul
    {G' : SheafOfModules.{u} (ringCatSheaf R)} (g : G ⟶ G') (t : T)
    (m : ↑(TopCat.Presheaf.stalk G.val.presheaf x)) :
    PresheafOfModules.stalkMapCommRing (S := R.obj) x (skyscraper R x T ◁ g).val
        ((tensorSkyscraperStalkEquiv x T G).symm (t ⊗ₜ m)) =
      (tensorSkyscraperStalkEquiv x T G').symm
        (t ⊗ₜ PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val m) := by
  rw [tensorSkyscraperStalkEquiv_symm_tmul, tensorSkyscraperStalkEquiv_symm_tmul,
    ← id_tensorHom, stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul,
    SheafOfModules.id_val, PresheafOfModules.stalkMapCommRing_id, LinearMap.id_apply]

variable (G) {T} in
/-- The equivalence `(x_* T ⊗ G)_x ≃ T ⊗ G_x` is natural in `T`: on pure tensors, the stalk map of
`x_* f ▷ G` applies `f` to the first factor. Here `x_* f : x_* T ⟶ x_* T'` corresponds to
`(x_* T)_x ≃ T → T'` under `skyscraperHomEquiv`. -/
theorem stalkMapCommRing_whiskerRight_tensorSkyscraperStalkEquiv_symm_tmul
    {T' : Type u} [AddCommGroup T'] [Module ↑(TopCat.Presheaf.stalk R.obj x) T']
    (f : T →ₗ[↑(TopCat.Presheaf.stalk R.obj x)] T') (t : T)
    (m : ↑(TopCat.Presheaf.stalk G.val.presheaf x)) :
    PresheafOfModules.stalkMapCommRing (S := R.obj) x
        (skyscraperHomEquiv x T' (skyscraper R x T)
          (f ∘ₗ (skyscraperStalkEquiv R x T).toLinearMap) ▷ G).val
        ((tensorSkyscraperStalkEquiv x T G).symm (t ⊗ₜ m)) =
      (tensorSkyscraperStalkEquiv x T' G).symm (f t ⊗ₜ m) := by
  rw [tensorSkyscraperStalkEquiv_symm_tmul, tensorSkyscraperStalkEquiv_symm_tmul,
    ← tensorHom_id, stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul,
    SheafOfModules.id_val, PresheafOfModules.stalkMapCommRing_id, LinearMap.id_apply]
  congr 2
  rw [LinearEquiv.eq_symm_apply, skyscraperStalkEquiv_stalkMapCommRing_skyscraperHomEquiv]
  exact congrArg f ((skyscraperStalkEquiv R x T).apply_symm_apply t)

variable {T} in
/-- An injective linear map `f : T → T'` induces a monomorphism `x_* T ⟶ x_* T'`. -/
private lemma mono_skyscraperHomEquiv_comp_skyscraperStalkEquiv
    {T' : Type u} [AddCommGroup T'] [Module ↑(TopCat.Presheaf.stalk R.obj x) T']
    {f : T →ₗ[↑(TopCat.Presheaf.stalk R.obj x)] T'} (hf : Function.Injective f) :
    Mono (skyscraperHomEquiv x T' (skyscraper R x T)
      (f ∘ₗ (skyscraperStalkEquiv R x T).toLinearMap)) := by
  refine (_root_.SheafOfModules.forget (ringCatSheaf R)).mono_of_mono_map
    (PresheafOfModules.mono_of_injective fun {U} m m' h ↦ funext fun p ↦ hf ?_)
  have key (m : (skyscraper R x T).val.obj U) := (skyscraperHomEquiv_apply_val_app_apply x T' _
    (f ∘ₗ (skyscraperStalkEquiv R x T).toLinearMap) U m p).trans
      (congrArg f (skyscraperStalkEquiv_germ x T U.unop p.down m))
  exact (key m).symm.trans ((congrFun h p).trans (key m'))

variable (R)

/-- The stalks of a flat sheaf of modules are flat. -/
instance flat_stalkFunctor_obj (F : SheafOfModules.{u} (ringCatSheaf R))
    [PreservesFiniteLimits (tensorLeft F)] :
    Module.Flat (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)
      ((SheafOfModules.stalkFunctor R x).obj F) := by
  refine Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr fun T T' _ _ _ _ f hf ↦ ?_
  let g := skyscraperHomEquiv x T' (skyscraper R x T)
    (f ∘ₗ (skyscraperStalkEquiv R x T).toLinearMap)
  have : Mono g := mono_skyscraperHomEquiv_comp_skyscraperStalkEquiv x hf
  have : Mono (g ▷ F) := by
    have := Functor.PreservesMonomorphisms.of_iso (BraidedCategory.tensorLeftIsoTensorRight F)
    exact inferInstanceAs (Mono ((tensorRight F).map g))
  have h := (SheafOfModules.mono_iff_forall_injective_stalkMapCommRing _).mp this x
  -- `f ⊗ F_x` is the stalk map of `x_* f ▷ F`
  have hfg : (f.rTensor ((SheafOfModules.stalkFunctor R x).obj F)) =
      (tensorSkyscraperStalkEquiv x T' F).toLinearMap ∘ₗ
        PresheafOfModules.stalkMapCommRing (S := R.obj) x (g ▷ F).val ∘ₗ
          (tensorSkyscraperStalkEquiv x T F).symm.toLinearMap :=
    TensorProduct.ext' fun t m ↦ ((LinearEquiv.eq_symm_apply _).mp
      (stalkMapCommRing_whiskerRight_tensorSkyscraperStalkEquiv_symm_tmul x F f t m)).symm
  rw [hfg]
  exact (tensorSkyscraperStalkEquiv x T' F).injective.comp
    (h.comp (tensorSkyscraperStalkEquiv x T F).symm.injective)

variable {R} in
/-- **Flatness is a condition on stalks.** Tensoring with a sheaf of modules `F` is exact if and
only if the stalk `F_x` is a flat `R_x`-module for every point `x`. -/
theorem preservesFiniteLimits_tensorLeft_iff_forall_flat_stalkFunctor_obj
    (F : SheafOfModules.{u} (ringCatSheaf R)) :
    PreservesFiniteLimits (tensorLeft F) ↔
      ∀ x, Module.Flat (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)
        ((SheafOfModules.stalkFunctor R x).obj F) := by
  simp only [Module.Flat.iff_preservesFiniteLimits_tensorLeft]
  refine ⟨fun _ x ↦ inferInstance, fun h ↦ ?_⟩
  -- `F ⊗ -` is right exact, so it is enough that it preserves monomorphisms, which is tested on
  -- stalks, where `F ⊗ -` becomes `F_x ⊗ -`
  have : (tensorLeft F).PreservesMonomorphisms := ⟨fun g _ ↦ by
    refine (SheafOfModules.mono_iff_forall_injective_stalkMapCommRing _).mpr fun x ↦ ?_
    have := Functor.PreservesMonomorphisms.of_iso
      (Functor.Monoidal.commTensorLeft (SheafOfModules.stalkFunctor R x) F)
    exact (ModuleCat.mono_iff_injective _).mp
      (Functor.map_mono (tensorLeft F ⋙ SheafOfModules.stalkFunctor R x) g)⟩
  have := (tensorLeft F).preservesHomology_of_preservesMonos_and_cokernels
  exact (tensorLeft F).preservesFiniteLimits_of_preservesHomology

end SheafOfModules

end

end TauCeti
