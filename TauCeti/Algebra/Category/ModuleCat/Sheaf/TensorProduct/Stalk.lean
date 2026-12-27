/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.TensorProduct.Stalk.Equiv
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Tensor products and stalks of sheaves of modules

This file constructs, over an arbitrary topological space and for arbitrary sheaves of modules
`M`, `N`, the canonical linear map from the stalk of their tensor product to the tensor product
of their stalks over the ring stalk, and computes its values on germs of sheafified pure tensors.
The comparison is a linear equivalence, with no finiteness or quasi-coherence hypotheses.

It is the sectionwise comparison `PresheafOfModules.tensorStalkComparison`, precomposed with
the inverse of the identification `PresheafOfModules.sheafificationStalkEquiv` of a stalk with
the stalk of the sheafification, and with the stalk map (`PresheafOfModules.stalkMapCommRing`)
of the defining isomorphism `tensorProductIso`.

## Main declarations

* `SheafOfModules.tensorStalkComparison`: the comparison as a linear map over the ring stalk;
* `SheafOfModules.tensorStalkEquiv`: the same comparison as a linear equivalence;
* `SheafOfModules.tensorStalkEquivMonoidal`: the equivalence for the monoidal tensor `M ⊗ N`;
* `SheafOfModules.tensorStalkEquivMonoidal_germ`: its value on germs of pure tensors;
* `SheafOfModules.tensorStalkEquivMonoidal_symm_tmul_germ`: its inverse on tensors of germs;
* `SheafOfModules.stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul`:
  naturality of `tensorStalkEquivMonoidal` in both factors, on pure tensors;
* `SheafOfModules.tensorStalkEquiv_naturality`: naturality of `tensorStalkEquiv`, for the tensor
  product `tensorProduct R M N`, in both factors;
* `SheafOfModules.tensorStalkEquiv_symm_tmul_germ`: its inverse on tensors of germs;
* `SheafOfModules.tensorStalkComparison_apply`: its description as the composite above;
* `SheafOfModules.tensorStalkComparison_germ_unit_tmul`: its value on the germ of a sheafified
  pure tensor.
-/

public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

namespace TauCeti

universe u

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  (M N : SheafOfModules.{u} (ringCatSheaf R)) (x : X)

/-- The canonical linear map from the stalk of the tensor product of two sheaves of modules to
the tensor product of their stalks. -/
def tensorStalkComparison :
    ↑(TopCat.Presheaf.stalk (tensorProduct R M N).val.presheaf x) →ₗ[
      ↑(TopCat.Presheaf.stalk R.obj x)]
      ↑(TopCat.Presheaf.stalk M.val.presheaf x) ⊗[↑(TopCat.Presheaf.stalk R.obj x)]
        ↑(TopCat.Presheaf.stalk N.val.presheaf x) :=
  (PresheafOfModules.tensorStalkComparison M.val N.val x).comp
    (((PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val).sheafificationStalkEquiv
      R x).symm.toLinearMap.comp
        (PresheafOfModules.stalkMapCommRing (S := R.obj) x (tensorProductIso R M N).hom.val))

/-- The tensor stalk comparison is the sectionwise comparison, applied after transporting along
`tensorProductIso` and identifying the stalk of the sheafification with the original stalk. -/
theorem tensorStalkComparison_apply
    (s : ↑(TopCat.Presheaf.stalk (tensorProduct R M N).val.presheaf x)) :
    tensorStalkComparison R M N x s =
      PresheafOfModules.tensorStalkComparison M.val N.val x
        (((PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val).sheafificationStalkEquiv
          R x).symm
            (PresheafOfModules.stalkMapCommRing (S := R.obj) x
              (tensorProductIso R M N).hom.val s)) := by
  -- After unfolding, both sides are the same composite applied to `s`.
  unfold tensorStalkComparison
  rfl

/-- The tensor stalk comparison sends the germ of the pure tensor `m ⊗ₜ n`, pushed through the
sheafification unit and transported along `tensorProductIso`, to the tensor product of the
germs of `m` and `n`. -/
@[simp]
theorem tensorStalkComparison_germ_unit_tmul (U : Opens X) (hx : x ∈ U)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, CategoryTheory.Functor.id_obj,
      sheafCompose_obj_obj, CategoryTheory.Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (tensorStalkComparison R M N x
        (TopCat.Presheaf.germ (tensorProduct R M N).val.presheaf U x hx
          ((tensorProductIso R M N).inv.val.app (op U)
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
              (M.val ⊗ N.val)).app (op U) (m ⊗ₜ[(R.obj).obj (op U)] n)))) =
      TopCat.Presheaf.germ M.val.presheaf U x hx m ⊗ₜ[↑(TopCat.Presheaf.stalk R.obj x)]
        TopCat.Presheaf.germ N.val.presheaf U x hx n) := by
  rw [tensorStalkComparison_apply]
  -- `M.val`, `N.val` live over `(ringCatSheaf R).obj`, while the presheaf-level germ lemmas are
  -- stated over `R.obj ⋙ forget₂ CommRingCat RingCat`; the two agree only by unfolding
  -- `ringCatSheaf`, so these rewrites need `erw`.
  erw [PresheafOfModules.stalkMapCommRing_germ,
    ((_root_.SheafOfModules.evaluation _ (op U)).mapIso (tensorProductIso R M N)).inv_hom_id_apply,
    PresheafOfModules.sheafificationStalkEquiv_symm_germ_unit,
    PresheafOfModules.tensorStalkComparison_germ_tmul]
  -- The two sides differ only in writing the ring stalk via `(sheafToPresheaf _ _).obj R`,
  -- which is `R.obj` by definition.
  rfl

/-- The canonical tensor stalk comparison is bijective for arbitrary sheaves of modules. -/
theorem tensorStalkComparison_bijective :
    Function.Bijective (tensorStalkComparison R M N x) := by
  unfold tensorStalkComparison
  apply (PresheafOfModules.tensorStalkComparison_bijective M.val N.val x).comp
  apply ((PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val).sheafificationStalkEquiv
    R x).symm.bijective.comp
  -- The stalk functor preserves the defining tensor isomorphism.
  have : IsIso (tensorProductIso R M N).hom.val :=
    inferInstanceAs (IsIso ((_root_.SheafOfModules.forget _).map
      (tensorProductIso R M N).hom))
  exact (PresheafOfModules.bijective_stalkMapCommRing_iff_isIso
    (S := R.obj) x (tensorProductIso R M N).hom.val).mpr (by infer_instance)

/-- The stalk of the sheaf tensor product is canonically the tensor product of the stalks
over the ring stalk. Its forward map is the existing tensor stalk comparison. -/
def tensorStalkEquiv :
    ↑(TopCat.Presheaf.stalk (tensorProduct R M N).val.presheaf x) ≃ₗ[
      ↑(TopCat.Presheaf.stalk R.obj x)]
      ↑(TopCat.Presheaf.stalk M.val.presheaf x) ⊗[↑(TopCat.Presheaf.stalk R.obj x)]
        ↑(TopCat.Presheaf.stalk N.val.presheaf x) :=
  LinearEquiv.ofBijective (tensorStalkComparison R M N x)
    (tensorStalkComparison_bijective R M N x)

/-- The tensor stalk equivalence is the canonical comparison. -/
@[simp]
theorem tensorStalkEquiv_apply
    (t : ↑(TopCat.Presheaf.stalk (tensorProduct R M N).val.presheaf x)) :
    tensorStalkEquiv R M N x t = tensorStalkComparison R M N x t := (rfl)

/-- The inverse sends a tensor of germs to the germ of the sheafified tensor of their
representatives on a common neighborhood. -/
@[simp]
theorem tensorStalkEquiv_symm_tmul_germ (U : Opens X) (hx : x ∈ U)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, CategoryTheory.Functor.id_obj,
      CategoryTheory.Functor.comp_obj]
    ((tensorStalkEquiv R M N x).symm
        (TopCat.Presheaf.germ M.val.presheaf U x hx m ⊗ₜ[↑(TopCat.Presheaf.stalk R.obj x)]
          TopCat.Presheaf.germ N.val.presheaf U x hx n) =
      TopCat.Presheaf.germ (tensorProduct R M N).val.presheaf U x hx
        ((tensorProductIso R M N).inv.val.app (op U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (M.val ⊗ N.val)).app (op U) (m ⊗ₜ[R.obj.obj (op U)] n)))) := by
  apply (tensorStalkEquiv R M N x).symm_apply_eq.mpr
  exact (tensorStalkComparison_germ_unit_tmul R M N x U hx m n).symm

/-- The tensor stalk equivalence commutes with morphisms in both factors. The map on the sheaf
tensor product is the sheafification of the sectionwise tensor map, read through
`tensorProductIso`. -/
-- The type ascriptions identify the presheaf stalk maps with the sheaf stalk module instances.
theorem tensorStalkEquiv_naturality
    {M' N' : SheafOfModules.{u} (ringCatSheaf R)} (f : M ⟶ M') (g : N ⟶ N') :
    (tensorStalkEquiv R M' N' x).toLinearMap.comp
        (show ↑(TopCat.Presheaf.stalk (tensorProduct R M N).val.presheaf x) →ₗ[
          ↑(TopCat.Presheaf.stalk R.obj x)]
          ↑(TopCat.Presheaf.stalk (tensorProduct R M' N').val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := R.obj) x
          ((tensorProductIso R M N).hom ≫
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
              (f.val ⊗ₘ g.val) ≫ (tensorProductIso R M' N').inv).val) =
      (TensorProduct.map
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk R.obj x)]
          ↑(TopCat.Presheaf.stalk M'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := R.obj) x f.val)
        (show ↑(TopCat.Presheaf.stalk N.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk R.obj x)]
          ↑(TopCat.Presheaf.stalk N'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val)).comp
          (tensorStalkEquiv R M N x).toLinearMap := by
  let P := PresheafOfModulesOfCommRing.Monoidal.tensorObj M.val N.val
  let Q := PresheafOfModulesOfCommRing.Monoidal.tensorObj M'.val N'.val
  let eM := (_root_.SheafOfModules.forget (ringCatSheaf R)).mapIso (tensorProductIso R M N)
  let eN := (_root_.SheafOfModules.forget (ringCatSheaf R)).mapIso (tensorProductIso R M' N')
  let pM := P.sheafificationStalkEquiv R x
  let pN := Q.sheafificationStalkEquiv R x
  let d := PresheafOfModules.stalkMapCommRing (S := R.obj) x
    ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map (f.val ⊗ₘ g.val)).val
  -- Identify the sheaf stalk module instances with the underlying presheaf instances.
  erw [_root_.SheafOfModules.comp_val, _root_.SheafOfModules.comp_val,
    PresheafOfModules.stalkMapCommRing_comp, PresheafOfModules.stalkMapCommRing_comp]
  apply LinearMap.ext
  intro t
  let s := pM.symm (PresheafOfModules.stalkMapCommRing (S := R.obj) x eM.hom t)
  have hu := LinearMap.congr_fun (P.sheafificationStalkEquiv_naturality R x (f.val ⊗ₘ g.val)) s
  have hp := LinearMap.congr_fun (PresheafOfModules.tensorStalkEquiv_naturality
    M.val N.val x f.val g.val) s
  -- These composites carry definitionally equal sheaf and presheaf stalk actions.
  unfold tensorStalkEquiv tensorStalkComparison
  change PresheafOfModules.tensorStalkComparison M'.val N'.val x
      (pN.symm (PresheafOfModules.stalkMapCommRing (S := R.obj) x eN.hom
        (PresheafOfModules.stalkMapCommRing (S := R.obj) x eN.inv
          (d (PresheafOfModules.stalkMapCommRing (S := R.obj) x eM.hom t))))) =
    TensorProduct.map (PresheafOfModules.stalkMapCommRing (S := R.obj) x f.val)
      (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val)
      (PresheafOfModules.tensorStalkComparison M.val N.val x s)
  -- The inverse formula presents the stalk through the forgetful functor.
  erw [← PresheafOfModules.stalkLinearEquivCommRing_apply x eN,
    ← PresheafOfModules.stalkLinearEquivCommRing_symm_apply x eN,
    LinearEquiv.apply_symm_apply]
  -- Naturality's unit target includes restriction along the identity ring map.
  change pN (PresheafOfModules.stalkMapCommRing (S := R.obj) x (f.val ⊗ₘ g.val) s) = d (pM s) at hu
  have hM : pM s = PresheafOfModules.stalkMapCommRing (S := R.obj) x eM.hom t :=
    pM.apply_symm_apply _
  rw [← hM, ← hu, LinearEquiv.symm_apply_apply]
  have hfg : PresheafOfModulesOfCommRing.Monoidal.tensorHom f.val g.val = f.val ⊗ₘ g.val := by
    rfl
  rw [hfg] at hp
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PresheafOfModules.tensorStalkEquiv_apply] using hp

/-- The stalk of the monoidal tensor product of sheaves of modules is canonically the tensor
product of their stalks over the ring stalk. -/
def tensorStalkEquivMonoidal :
    ↑(TopCat.Presheaf.stalk (M ⊗ N).val.presheaf x) ≃ₗ[
      ↑(TopCat.Presheaf.stalk R.obj x)]
      ↑(TopCat.Presheaf.stalk M.val.presheaf x) ⊗[↑(TopCat.Presheaf.stalk R.obj x)]
        ↑(TopCat.Presheaf.stalk N.val.presheaf x) :=
  let e := M.tensorUnderlyingIso N ≪≫ (tensorProductIso R M N).symm
  let eStalk := PresheafOfModules.stalkLinearEquivCommRing (S := R.obj) x
    ((_root_.SheafOfModules.forget (ringCatSheaf R)).mapIso e)
  eStalk ≪≫ₗ tensorStalkEquiv R M N x

/-- The monoidal tensor stalk equivalence sends the germ of a pure tensor, mapped into the
underlying presheaf by the tensor comparison, to the tensor of the two germs. -/
@[simp]
theorem tensorStalkEquivMonoidal_germ (U : Opens X) (hx : x ∈ U)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, Functor.id_obj, sheafCompose_obj_obj,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (tensorStalkEquivMonoidal R M N x
      (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hx
        ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N).app
          (op U) (m ⊗ₜ[R.obj.obj (op U)] n))) =
      TopCat.Presheaf.germ M.val.presheaf U x hx m ⊗ₜ[↑(TopCat.Presheaf.stalk R.obj x)]
        TopCat.Presheaf.germ N.val.presheaf U x hx n) := by
  have h : Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N ≫
      (_root_.SheafOfModules.forget (ringCatSheaf R)).map
        (M.tensorUnderlyingIso N ≪≫ (tensorProductIso R M N).symm).hom =
      (sheafificationForgetAdjunction R).unit.app (M.val ⊗ N.val) ≫
        (_root_.SheafOfModules.forget (ringCatSheaf R)).map (tensorProductIso R M N).inv := by
    rw [Iso.trans_hom, Functor.map_comp, ← Category.assoc]
    exact congrArg (· ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map
      (tensorProductIso R M N).inv) (forget_μ_comp_tensorUnderlyingIso_hom R M N)
  -- Expose the composite of stalk equivalences so the stalk map of the first can be computed.
  change tensorStalkEquiv R M N x
    (PresheafOfModules.stalkLinearEquivCommRing (S := R.obj) x
      ((_root_.SheafOfModules.forget (ringCatSheaf R)).mapIso
        (M.tensorUnderlyingIso N ≪≫ (tensorProductIso R M N).symm))
      (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hx
        ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N).app
          (op U) (m ⊗ₜ[R.obj.obj (op U)] n)))) = _
  -- These equations unfold the forgetful functor and `PresheafOfModules.presheaf`
  -- to identify the section types in the stalk map.
  erw [PresheafOfModules.stalkLinearEquivCommRing_apply, PresheafOfModules.stalkMapCommRing_germ]
  refine (congrArg (fun k : M.val ⊗ N.val ⟶ (tensorProduct R M N).val ↦
    tensorStalkEquiv R M N x (TopCat.Presheaf.germ (tensorProduct R M N).val.presheaf
      U x hx (k.app (op U) (m ⊗ₜ[R.obj.obj (op U)] n)))) h).trans ?_
  rw [tensorStalkEquiv_apply]
  rw [sheafificationForgetAdjunction_unit_app R (M.val ⊗ N.val)]
  dsimp only [_root_.SheafOfModules.forget_obj, Functor.id_obj]
  exact tensorStalkComparison_germ_unit_tmul R M N x U hx m n

/-- The inverse monoidal tensor stalk equivalence sends a tensor of germs to the germ of the
image of the pure tensor under the tensor comparison of the inclusion into presheaves. -/
@[simp]
theorem tensorStalkEquivMonoidal_symm_tmul_germ (U : Opens X) (hx : x ∈ U)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, Functor.id_obj, Functor.comp_obj]
    ((tensorStalkEquivMonoidal R M N x).symm
        (TopCat.Presheaf.germ M.val.presheaf U x hx m ⊗ₜ[↑(TopCat.Presheaf.stalk R.obj x)]
          TopCat.Presheaf.germ N.val.presheaf U x hx n) =
      TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hx
        ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N).app
          (op U) (m ⊗ₜ[R.obj.obj (op U)] n))) := by
  apply (tensorStalkEquivMonoidal R M N x).symm_apply_eq.mpr
  exact (tensorStalkEquivMonoidal_germ R M N x U hx m n).symm

/-- The monoidal tensor stalk equivalence is natural in both factors: on tensors of stalks, the
stalk map of `f ⊗ₘ g` applies the stalk map of `f` to the first factor and that of `g` to the
second. -/
theorem stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul
    {M' N' : SheafOfModules.{u} (ringCatSheaf R)} (f : M ⟶ M') (g : N ⟶ N')
    (m : ↑(TopCat.Presheaf.stalk M.val.presheaf x))
    (n : ↑(TopCat.Presheaf.stalk N.val.presheaf x)) :
    PresheafOfModules.stalkMapCommRing (S := R.obj) x (f ⊗ₘ g).val
        ((tensorStalkEquivMonoidal R M N x).symm (m ⊗ₜ n)) =
      (tensorStalkEquivMonoidal R M' N' x).symm
        (PresheafOfModules.stalkMapCommRing (S := R.obj) x f.val m ⊗ₜ
          PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val n) := by
  obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
  obtain ⟨U, hUV, hx, n, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq N.val.presheaf n hV
  rw [← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hUV) x hx m]
  generalize M.val.presheaf.map (homOfLE hUV).op m = m
  -- Over each open, the map `f.val ⊗ₘ g.val` is a tensor product of linear maps.
  have hfg : (f.val ⊗ₘ g.val).app (op U) (m ⊗ₜ[R.obj.obj (op U)] n) =
      f.val.app (op U) m ⊗ₜ[R.obj.obj (op U)] g.val.app (op U) n :=
    congr($(PresheafOfModulesOfCommRing.tensorHom_app (R := R.obj) f.val g.val (op U))
      (m ⊗ₜ[R.obj.obj (op U)] n)).trans
        (ModuleCat.MonoidalCategory.tensorHom_tmul (R := R.obj.obj (op U)) _ _ m n)
  -- The tensor comparison `μ` of the inclusion into presheaves is natural.
  have hμ := congr(($(Functor.LaxMonoidal.μ_natural
    (_root_.SheafOfModules.forget (ringCatSheaf R)) f g)).app (op U) (m ⊗ₜ[R.obj.obj (op U)] n))
  have hf := PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x f.val U hx m
  have hg := PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x g.val U hx n
  refine (congrArg _ (tensorStalkEquivMonoidal_symm_tmul_germ R M N x U hx m n)).trans ?_
  refine (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x _ U hx _).trans ?_
  refine .trans ?_ (congrArg₂ (fun a b ↦ (tensorStalkEquivMonoidal R M' N' x).symm (a ⊗ₜ b))
    hf hg).symm
  refine .trans ?_ (tensorStalkEquivMonoidal_symm_tmul_germ R M' N' x U hx _ _).symm
  exact congrArg (TopCat.Presheaf.germ (M' ⊗ N').val.presheaf U x hx)
    (hμ.symm.trans (congrArg ((Functor.LaxMonoidal.μ
      (_root_.SheafOfModules.forget (ringCatSheaf R)) M' N').app (op U)) hfg))

end SheafOfModules

end

end TauCeti

namespace CategoryTheory.Sheaf

open TauCeti.SheafOfModules

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)

/-- The stalk of the tensor product is the tensor product over the ring stalk, naturally
in both sheaves. -/
noncomputable def stalkFunctorTensorIso :
    (_root_.SheafOfModules.stalkFunctor R x).prod
      (_root_.SheafOfModules.stalkFunctor R x) ⋙ tensor _ ≅
      tensor _ ⋙ _root_.SheafOfModules.stalkFunctor R x :=
  NatIso.ofComponents (fun M ↦
    (tensorStalkEquivMonoidal R M.1 M.2 x).symm.toModuleIso) fun {M N} f ↦ by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro m n
      exact (stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul
        R M.1 M.2 x f.1 f.2 m n).symm

variable (M N : SheafOfModules.{u} (ringCatSheaf R))

@[simp]
theorem stalkFunctorTensorIso_hom_app :
    (R.stalkFunctorTensorIso x).hom.app (M, N) =
      (tensorStalkEquivMonoidal R M N x).symm.toModuleIso.hom := (rfl)

@[simp]
theorem stalkFunctorTensorIso_inv_app :
    (R.stalkFunctorTensorIso x).inv.app (M, N) =
      (tensorStalkEquivMonoidal R M N x).symm.toModuleIso.inv := (rfl)

end CategoryTheory.Sheaf
