/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Skyscraper
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# Skyscraper sheaves of modules

Let `R` be a sheaf of commutative rings on a topological space `X`, `x` a point of `X` and `T` a
module over the stalk `R_x`. The skyscraper presheaf of modules
`TauCeti.PresheafOfModules.skyscraper` at `x` with value `T` is a sheaf; this file packages it as a
sheaf of modules `TauCeti.SheafOfModules.skyscraper R x T`, right adjoint to the stalk at `x`:
morphisms `M ⟶ x_* T` of sheaves of modules correspond to `R_x`-linear maps `M_x → T`.

The adjunction `CategoryTheory.Sheaf.stalkSkyscraperAdjunction` makes the stalk functor
left adjoint to `CategoryTheory.Sheaf.skyscraperFunctor`.

## Main declarations

* `TauCeti.SheafOfModules.skyscraper`: the skyscraper sheaf of modules at `x` with value `T`;
* `TauCeti.SheafOfModules.skyscraperHomEquiv`: `(M_x →ₗ[R_x] T) ≃ (M ⟶ x_* T)`, natural in `M`
  (`TauCeti.SheafOfModules.skyscraperHomEquiv_naturality_left`);
* `TauCeti.SheafOfModules.skyscraperStalkEquiv`: the stalk of `x_* T` at `x` is `T`,
  computed on germs by `TauCeti.SheafOfModules.skyscraperStalkEquiv_germ`, with inverse computed by
  `TauCeti.SheafOfModules.skyscraperStalkEquiv_symm_apply`;
* `TauCeti.SheafOfModules.skyscraperStalkEquiv_stalkMapCommRing_skyscraperHomEquiv`: the morphism
  `M ⟶ x_* T` attached to `g : M_x → T` is `g` on stalks at `x`;
* `TauCeti.SheafOfModules.mono_skyscraperHomEquiv_comp_skyscraperStalkEquiv`: an injective linear
  map `T → T'` induces a monomorphism `x_* T ⟶ x_* T'`.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)
  (T : Type u) [AddCommGroup T] [Module ↑(TopCat.Presheaf.stalk R.obj x) T]

/-- The skyscraper presheaf of modules is a sheaf: compatible local values at `x` all agree with
the value of any member of the cover containing `x`. -/
theorem isSheaf_skyscraper :
    TopCat.Presheaf.IsSheaf (PresheafOfModules.skyscraper R.obj x T).presheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
  have key (i j : ι) (hi : x ∈ U i) (hj : x ∈ U j) : sf i ⟨hi⟩ = sf j ⟨hj⟩ :=
    congrFun (hsf i j) ⟨⟨hi, hj⟩⟩
  refine ⟨fun p ↦ sf (Opens.mem_iSup.mp p.down).choose ⟨(Opens.mem_iSup.mp p.down).choose_spec⟩,
    fun i ↦ funext fun p ↦ key _ _ _ _, fun s hs ↦ funext fun p ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp p.down
  exact (congrFun (hs i) ⟨hi⟩ :).trans (key _ _ _ _)

/-- The skyscraper sheaf of modules at `x` with value the `R_x`-module `T`: its sections over `U`
are `T` when `x ∈ U` and `0` otherwise. Its body is exposed so that sections compute as those of
`TauCeti.PresheafOfModules.skyscraper`. -/
@[expose] def skyscraper : _root_.SheafOfModules.{u} (ringCatSheaf R) where
  val := PresheafOfModules.skyscraper R.obj x T
  isSheaf := isSheaf_skyscraper R x T

/-- The underlying presheaf of modules of the skyscraper sheaf is the skyscraper presheaf. -/
@[simp]
lemma skyscraper_val : (skyscraper R x T).val = PresheafOfModules.skyscraper R.obj x T :=
  rfl

variable {R} (M : _root_.SheafOfModules.{u} (ringCatSheaf R))

/-- The skyscraper at `x` is right adjoint to the stalk at `x`: `R_x`-linear maps `M_x → T`
correspond to morphisms `M ⟶ x_* T` of sheaves of modules. -/
def skyscraperHomEquiv :
    (↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk R.obj x)] T) ≃
      (M ⟶ skyscraper R x T) :=
  (PresheafOfModules.skyscraperHomEquiv (S := R.obj) x T M.val).trans
    ((_root_.SheafOfModules.fullyFaithfulForget (ringCatSheaf R)).homEquiv
      (X := M) (Y := skyscraper R x T)).symm

/-- The morphism into the skyscraper attached to `g` sends a section `m` over `U ∋ x` to
`g (m_x)`. -/
@[simp]
lemma skyscraperHomEquiv_apply_val_app_apply
    (g : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk R.obj x)] T)
    (U : (Opens X)ᵒᵖ) (m : M.val.obj U) (p : PLift (x ∈ U.unop)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      skyscraper_val]
    ((skyscraperHomEquiv x T M g).val.app U m p =
      g (TopCat.Presheaf.germ M.val.presheaf U.unop x p.down m)) :=
  (PresheafOfModules.skyscraperHomEquiv_apply_app_apply (S := R.obj) x T M.val g U m p :)

/-- The linear map attached to a morphism `α` into the skyscraper sends the germ of `m` to the
value of `α m` at `x`. -/
@[simp]
lemma skyscraperHomEquiv_symm_apply_germ (α : M ⟶ skyscraper R x T) (U : Opens X)
    (hx : x ∈ U) (m : M.val.obj (op U)) :
    dsimp% only [sheafCompose_obj_obj, _root_.PresheafOfModules.presheaf_obj_coe,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((skyscraperHomEquiv x T M).symm α (TopCat.Presheaf.germ M.val.presheaf U x hx m) =
      α.val.app (op U) m ⟨hx⟩) := (
  PresheafOfModules.skyscraperHomEquiv_symm_apply_germ (S := R.obj) x T M.val α.val U hx m :)

/-- Naturality of `skyscraperHomEquiv` in the source: precomposing with `β : M' ⟶ M` corresponds
to precomposing with the stalk map of `β`. -/
lemma skyscraperHomEquiv_naturality_left {M' : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (β : M' ⟶ M)
    (g : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk R.obj x)] T) :
    skyscraperHomEquiv x T M' (g ∘ₗ PresheafOfModules.stalkMapCommRing (S := R.obj) x β.val) =
      β ≫ skyscraperHomEquiv x T M g :=
  _root_.SheafOfModules.Hom.ext
    (PresheafOfModules.skyscraperHomEquiv_naturality_left (S := R.obj) x T M.val β.val g)

variable (R) in
/-- The stalk at `x` of the skyscraper sheaf `x_* T` is `T`. -/
def skyscraperStalkEquiv :
    ↑(TopCat.Presheaf.stalk (skyscraper R x T).val.presheaf x)
      ≃ₗ[↑(TopCat.Presheaf.stalk R.obj x)] T :=
  PresheafOfModules.skyscraperStalkEquiv (S := R.obj) x T

/-- The identification of the stalk at `x` of the skyscraper sheaf `x_* T` with `T` sends the germ
of a section to its value at `x`. -/
@[simp]
lemma skyscraperStalkEquiv_germ (U : Opens X) (hx : x ∈ U)
    (m : (skyscraper R x T).val.obj (op U)) :
    dsimp% only [sheafCompose_obj_obj, _root_.PresheafOfModules.presheaf_obj_coe,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj, skyscraper_val]
    (skyscraperStalkEquiv R x T
      (TopCat.Presheaf.germ (skyscraper R x T).val.presheaf U x hx m) = m ⟨hx⟩) :=
  (PresheafOfModules.skyscraperStalkEquiv_germ (S := R.obj) x T U hx m :)

/-- For every open `U ∋ x`, the inverse identification of `T` with the stalk at `x` of the
skyscraper sheaf `x_* T` sends `t` to the germ of the section over `U` with value `t`. -/
lemma skyscraperStalkEquiv_symm_apply (U : Opens X) (hx : x ∈ U) (t : T) :
    (skyscraperStalkEquiv R x T).symm t =
      TopCat.Presheaf.germ (skyscraper R x T).val.presheaf U x hx (fun _ ↦ t) :=
  PresheafOfModules.skyscraperStalkEquiv_symm_apply (S := R.obj) x T U hx t

/-- On stalks at `x`, the morphism `M ⟶ x_* T` attached to `g : M_x → T` is `g`. -/
lemma skyscraperStalkEquiv_stalkMapCommRing_skyscraperHomEquiv
    (g : ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk R.obj x)] T)
    (t : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) :
    skyscraperStalkEquiv R x T
      (PresheafOfModules.stalkMapCommRing (S := R.obj) x (skyscraperHomEquiv x T M g).val t) =
        g t := by
  obtain ⟨U, hx, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf t
  exact (congrArg (skyscraperStalkEquiv R x T)
    (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x _ U hx m)).trans
      ((skyscraperStalkEquiv_germ x T U hx _).trans
        (skyscraperHomEquiv_apply_val_app_apply x T M g (op U) m ⟨hx⟩))

variable {T} in
/-- An injective linear map `f : T → T'` induces a monomorphism `x_* T ⟶ x_* T'`. -/
lemma mono_skyscraperHomEquiv_comp_skyscraperStalkEquiv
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

end SheafOfModules

end

end TauCeti

open TauCeti.SheafOfModules

noncomputable section

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)

namespace CategoryTheory.Sheaf

/-- The skyscraper functor at `x` sends an `R_x`-module to the corresponding skyscraper sheaf. -/
-- Expose the object and map to compute their sections over opens.
@[expose] def skyscraperFunctor :
    ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x) ⥤
    _root_.SheafOfModules.{u} (ringCatSheaf R) :=
  Adjunction.rightAdjointOfEquiv
    (F := SheafOfModules.stalkFunctor R x) (G_obj := fun T ↦ skyscraper R x T)
    (fun M T ↦ ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M))
    (fun _ M T β g ↦ skyscraperHomEquiv_naturality_left x T M β g.hom)

/-- The object of the skyscraper functor at a module is the skyscraper with that value. -/
@[simp] lemma skyscraperFunctor_obj
    (T : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)) :
    (skyscraperFunctor R x).obj T = skyscraper R x T := (rfl)

/-- On an open containing `x`, the induced map applies the module morphism to the value at `x`. -/
@[simp] lemma skyscraperFunctor_map_val_app_apply
    {T V : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)}
    (f : T ⟶ V)
    (U : (Opens X)ᵒᵖ) (s : (skyscraper R x T).val.obj U) (p : PLift (x ∈ U.unop)) :
    dsimp% only [skyscraperFunctor_obj, sheafCompose_obj_obj, Functor.comp_obj,
      CommRingCat.forgetToRingCat_obj, skyscraper_val]
    (((skyscraperFunctor R x).map f).val.app U s p = f (s p)) :=
  (skyscraperHomEquiv_apply_val_app_apply x V (skyscraper R x T)
    (f.hom.comp ((skyscraperHomEquiv x T (skyscraper R x T)).symm (𝟙 _))) U s p).trans
    (congrArg f (skyscraperHomEquiv_symm_apply_germ x T (skyscraper R x T)
      (𝟙 _) U.unop p.down s))

/-- Taking the stalk at `x` is left adjoint to the skyscraper functor at `x`. -/
def stalkSkyscraperAdjunction :
    _root_.SheafOfModules.stalkFunctor R x ⊣ skyscraperFunctor R x :=
  Adjunction.adjunctionOfEquivRight
    (F := SheafOfModules.stalkFunctor R x) (G_obj := fun T ↦ skyscraper R x T)
    (fun M T ↦ ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M))
    (fun _ M T β g ↦ skyscraperHomEquiv_naturality_left x T M β g.hom)

/-- The adjunction sends a stalk morphism to the skyscraper morphism of its linear map. -/
@[simp] lemma stalkSkyscraperAdjunction_homEquiv_apply
    (M : _root_.SheafOfModules.{u} (ringCatSheaf R))
    (T : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x))
    (g : (_root_.SheafOfModules.stalkFunctor R x).obj M ⟶ T) :
    (stalkSkyscraperAdjunction R x).homEquiv M T g = skyscraperHomEquiv x T M g.hom := by
  have h : (stalkSkyscraperAdjunction R x).homEquiv M T =
      ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M) :=
    congrFun₂ (Adjunction.mkOfHomEquiv_homEquiv _) M T
  exact Equiv.congr_fun h g

/-- The inverse adjunction map takes a skyscraper morphism to its linear map on stalks. -/
@[simp] lemma stalkSkyscraperAdjunction_homEquiv_symm_apply_hom
    (M : _root_.SheafOfModules.{u} (ringCatSheaf R))
    (T : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x))
    (α : M ⟶ skyscraper R x T) :
    (((stalkSkyscraperAdjunction R x).homEquiv M T).symm α).hom =
      (skyscraperHomEquiv x T M).symm α := by
  have h : (stalkSkyscraperAdjunction R x).homEquiv M T =
      ModuleCat.homEquiv.trans (skyscraperHomEquiv x T M) :=
    congrFun₂ (Adjunction.mkOfHomEquiv_homEquiv _) M T
  exact congrArg ModuleCat.Hom.hom (Equiv.congr_fun (congrArg Equiv.symm h) α)

/-- The stalk functor is a left adjoint and hence preserves all small colimits. -/
instance isLeftAdjoint_stalkFunctor : (_root_.SheafOfModules.stalkFunctor R x).IsLeftAdjoint :=
  (stalkSkyscraperAdjunction R x).isLeftAdjoint

/-- The skyscraper functor is a right adjoint and hence preserves all small limits. -/
instance isRightAdjoint_skyscraperFunctor : (skyscraperFunctor R x).IsRightAdjoint :=
  (stalkSkyscraperAdjunction R x).isRightAdjoint

end CategoryTheory.Sheaf

namespace SheafOfModules

variable {R x}

/-- Postcomposition with a module morphism corresponds to postcomposition with its skyscraper. -/
lemma skyscraperHomEquiv_naturality_right
    {T V : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)}
    (M : _root_.SheafOfModules.{u} (ringCatSheaf R))
    (g : (_root_.SheafOfModules.stalkFunctor R x).obj M ⟶ T) (f : T ⟶ V) :
    skyscraperHomEquiv x V M (g ≫ f).hom =
      skyscraperHomEquiv x T M g.hom ≫ (R.skyscraperFunctor x).map f := by
  have h := (R.stalkSkyscraperAdjunction x).homEquiv_naturality_right g f
  simp only [CategoryTheory.Sheaf.stalkSkyscraperAdjunction_homEquiv_apply] at h
  exact h

end SheafOfModules

end
