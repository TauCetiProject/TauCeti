/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.Tensor
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Representation
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Quasicoherent
public import TauCeti.Algebra.Coalgebra.Comodule.ForgetMonoidal

/-!
# The representation on `V~` of a tensor product of comodules

Let `H` be a commutative Hopf algebra over a commutative ring `R`. The functor
`TauCeti.ComoduleCat.qcohRepresentation R H` sends a right `H`-comodule `V` to the quasi-coherent
module `V~` on `Spec R` with the action of the points of `Spec H`. We show that it is strong
monoidal: the points act on `(V ⊗[R] W)~` by the tensor product of their actions on `V~` and `W~`,
and trivially on `R~`. The main step is
`TauCeti.Comodule.tildeEnd_tensor_comp_map_δ`, the compatibility of the actions with the tensor
comparison. The file `Comodule.Tilde.Tensor` gives its source.

## Main results

* `TauCeti.ComoduleCat.monoidalQcohRepresentation`: the monoidal structure on
  `TauCeti.ComoduleCat.qcohRepresentation R H`.
* `TauCeti.ComoduleCat.qcohRepresentation_ε_hom`, `TauCeti.ComoduleCat.qcohRepresentation_μ_hom`
  and their inverses `qcohRepresentation_η_hom`, `qcohRepresentation_δ_hom`: after forgetting the
  action, the comparison maps are those of the functor `V ↦ V~`. The lemma
  `TauCeti.AlgebraicGeometry.Descent.comp_qcohPseudofunctor_obj_ε` and its analogues for `μ`, `η`
  and `δ` express these through the forgetful functor and `M ↦ M~`.
* `TauCeti.ComoduleCat.isMonoidal_qcohRepresentationCompForgetIso_hom`: the isomorphism of
  `qcohRepresentation R H` followed by the forgetful functor with `V ↦ V~` is monoidal.
* `TauCeti.ComoduleCat.monoidalQcohRepresentationOver`: the representation on the pullback of
  `V~` to an arbitrary base scheme is strong monoidal in `V`.
* `TauCeti.ComoduleCat.isMonoidal_qcohRepresentationOverCompForgetIso_hom`: the comparison with
  pullback of `V~` after forgetting the action is monoidal. Its comparison maps are given by
  `qcohRepresentationOver_ε_hom`, `qcohRepresentationOver_μ_hom`, `qcohRepresentationOver_η_hom` and
  `qcohRepresentationOver_δ_hom`.
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory TensorProduct Opposite AlgebraicGeometry
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace TauCeti

variable (R : Type u) [CommRing R] (H : Type u) [CommRing H] [HopfAlgebra R H]

namespace Comodule

variable {R}
variable (V W : Type u) [AddCommGroup V] [Module R V] [Comodule R H V]
  [AddCommGroup W] [Module R W] [Comodule R H W]

/-- A point over `q` acts on `q^*(V~ ⊗ W~) ≅ q^*V~ ⊗ q^*W~` by the tensor product of its actions on
`q^*V~` and `q^*W~`. -/
private theorem tensor_qcohRepresentation_action_hom_hom {T : Scheme.{u}} (q : T ⟶ Spec (.of R))
    (g : Over.mk q ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    ((qcohRepresentation R H V ⊗ qcohRepresentation R H W).action q g).hom.hom =
      δ (Scheme.Modules.pullback q) (tilde (.of R V)) (tilde (.of R W)) ≫
        (tildeEnd (T := .mk q) V g ⊗ₘ tildeEnd (T := .mk q) W g) ≫
          μ (Scheme.Modules.pullback q) (tilde (.of R V)) (tilde (.of R W)) := by
  -- `hV` and `hW` unfold the underlying modules `(qcohRepresentation R H _).obj.obj`, to state the
  -- actions as endomorphisms of `q^*V~` and `q^*W~`.
  have hV : (((qcohRepresentation R H V).action q g).hom.hom :
      (Scheme.Modules.pullback q).obj (tilde (.of R V)) ⟶
        (Scheme.Modules.pullback q).obj (tilde (.of R V))) = tildeEnd (T := .mk q) V g :=
    qcohRepresentation_action_hom_hom H V q g
  have hW : (((qcohRepresentation R H W).action q g).hom.hom :
      (Scheme.Modules.pullback q).obj (tilde (.of R W)) ⟶
        (Scheme.Modules.pullback q).obj (tilde (.of R W))) = tildeEnd (T := .mk q) W g :=
    qcohRepresentation_action_hom_hom H W q g
  rw [← hV, ← hW]
  exact qcohPseudofunctor_tensorObj_action_hom_hom (qcohRepresentation R H V)
    (qcohRepresentation R H W) q g

/-- The comparison `(V ⊗ W)~ ≅ V~ ⊗ W~` commutes with the actions of the points of `Spec H`. -/
private theorem qcohRepresentation_action_hom_comp_map_δ {T : Scheme.{u}} (q : T ⟶ Spec (.of R))
    (g : Over.mk q ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI : Comodule R H (V ⊗[R] W) := tensor R H V W
    ((qcohRepresentation R H (V ⊗[R] W)).action q g).hom ≫
        (qcohPseudofunctor.map q.op.toLoc).toFunctor.map
          (δ (tildeEquiv (R := .of R)).functor (.of R V) (.of R W)) =
      (qcohPseudofunctor.map q.op.toLoc).toFunctor.map
          (δ (tildeEquiv (R := .of R)).functor (.of R V) (.of R W)) ≫
        ((qcohRepresentation R H V ⊗ qcohRepresentation R H W).action q g).hom := by
  -- On underlying modules this is `tildeEnd_tensor_comp_map_δ`.
  let : Comodule R H (V ⊗[R] W) := tensor R H V W
  have hδ : ((qcohPseudofunctor.map q.op.toLoc).toFunctor.map
      (δ (tildeEquiv (R := .of R)).functor (.of R V) (.of R W))).hom =
        (Scheme.Modules.pullback q).map (δ (tilde.functor (.of R)) (.of R V) (.of R W)) :=
    (qcohPseudofunctor_map_toFunctor_map_hom q.op.toLoc _).trans
      (congrArg (Scheme.Modules.pullback q).map
        (tildeEquiv_functor_δ_hom (R := .of R) (.of R V) (.of R W)))
  refine InducedCategory.hom_ext ((ObjectProperty.FullSubcategory.comp_hom _ _ _).trans
    (.trans ?_ (ObjectProperty.FullSubcategory.comp_hom _ _ _).symm))
  exact congr($(qcohRepresentation_action_hom_hom H (V ⊗[R] W) q g) ≫ $hδ).trans
    ((tildeEnd_tensor_comp_map_δ V W g).trans congr($hδ ≫
      $(tensor_qcohRepresentation_action_hom_hom H V W q g)).symm)

/-- The tensor product of the representations on `V~` and `W~` is the representation on
`(V ⊗[R] W)~`. -/
private def tensorIsoQcohRepresentation :
    letI : Comodule R H (V ⊗[R] W) := tensor R H V W
    qcohRepresentation R H V ⊗ qcohRepresentation R H W ≅ qcohRepresentation R H (V ⊗[R] W) :=
  letI : Comodule R H (V ⊗[R] W) := tensor R H V W
  (Pseudofunctor.Representation.isoMk
    (μIso (tildeEquiv (R := .of R)).functor (.of R V) (.of R W)).symm fun _ q g ↦
      qcohRepresentation_action_hom_comp_map_δ H V W q g).symm

/-- The underlying morphism is the comparison `V~ ⊗ W~ ≅ (V ⊗[R] W)~` of the functor `M ↦ M~`. -/
private theorem tensorIsoQcohRepresentation_hom_hom :
    (tensorIsoQcohRepresentation H V W).hom.hom =
      μ (tildeEquiv (R := .of R)).functor (.of R V) (.of R W) :=
  Pseudofunctor.Representation.isoMk_inv_hom _ _

end Comodule

namespace ComoduleCat

/-- The functor `V ↦ V~`, with values in the category where representations of the points of
`Spec H` have their underlying objects. It is monoidal by `monoidalCompQcohPseudofunctorObj`. -/
private abbrev underlying : ComoduleCat.{u, u, u} R H ⥤
    qcohPseudofunctor.{u}.obj (.mk (op (Spec (.of R)))) :=
  forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor

/-- The unit comparison of `V ↦ V~`, as an isomorphism of representations. -/
private def unitIso : 𝟙_ _ ≅ (qcohRepresentation R H).obj (𝟙_ (ComoduleCat.{u, u, u} R H)) :=
  Pseudofunctor.Representation.isoMk (εIso (underlying R H)) fun _ q g ↦ by
    let U := 𝟙_ (ComoduleCat.{u, u, u} R H)
    have h : (((qcohRepresentation R H).obj U).action q g).hom = 𝟙 _ :=
      InducedCategory.hom_ext
        ((Comodule.qcohRepresentation_action_hom_hom H U q g).trans
          (Comodule.tildeEnd_trivial U g))
    rw [Pseudofunctor.Representation.tensorUnit_action, Iso.refl_hom, h]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

private theorem unitIso_hom_hom : (unitIso R H).hom.hom = ε (underlying R H) :=
  Pseudofunctor.Representation.isoMk_hom_hom _ _

private theorem unitIso_inv_hom : (unitIso R H).inv.hom = η (underlying R H) :=
  Pseudofunctor.Representation.isoMk_inv_hom _ _

private theorem unitIso_compat :
    ε (Pseudofunctor.Representation.forget _ _) ≫
        (Pseudofunctor.Representation.forget _ _).map (unitIso R H).hom ≫
          (qcohRepresentationCompForgetIso R H).hom.app (𝟙_ _) = ε (underlying R H) := by
  rw [Pseudofunctor.Representation.forget_ε, Pseudofunctor.Representation.forget_map,
    unitIso_hom_hom, qcohRepresentationCompForgetIso_hom_app]
  -- Not a `rw`: the identities are at `tildeEquiv.functor.obj _`, which `(underlying R H).obj _`
  -- unfolds to, and the fibre of `qcohPseudofunctor` unfolds to the quasi-coherent modules.
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {R}
variable (V W : ComoduleCat.{u, u, u} R H)

/-- The tensor comparison of `V ↦ V~` as an isomorphism of representations. -/
private def tensorIso :
    (qcohRepresentation R H).obj V ⊗ (qcohRepresentation R H).obj W ≅
      (qcohRepresentation R H).obj (V ⊗ W) :=
  Comodule.tensorIsoQcohRepresentation H V W

private theorem tensorIso_hom_hom : (tensorIso H V W).hom.hom = μ (underlying R H) V W := by
  let F := forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R)
  let G := (tildeEquiv (R := .of R)).functor
  have h : μ F V W = 𝟙 _ := ModuleCat.hom_ext (forget₂_moduleCat_μ_hom V W)
  unfold tensorIso
  -- The fibre and the category of quasi-coherent modules agree by definition.
  erw [comp_qcohPseudofunctor_obj_μ F G V W]
  erw [h, G.map_id, Category.comp_id]
  exact Comodule.tensorIsoQcohRepresentation_hom_hom H V W

private theorem tensorIso_inv_hom : (tensorIso H V W).inv.hom = δ (underlying R H) V W :=
  -- The two components of `(forget _ _).mapIso e` are `e.hom.hom` and `e.inv.hom` by definition.
  congrArg Iso.inv (Iso.ext (tensorIso_hom_hom H V W) :
    (Pseudofunctor.Representation.forget _ _).mapIso (tensorIso H V W) = μIso (underlying R H) V W)

private theorem tensorIso_compat :
    μ (Pseudofunctor.Representation.forget _ _) _ _ ≫
        (Pseudofunctor.Representation.forget _ _).map (tensorIso H V W).hom ≫
          (qcohRepresentationCompForgetIso R H).hom.app (V ⊗ W) =
      ((qcohRepresentationCompForgetIso R H).hom.app V ⊗ₘ
        (qcohRepresentationCompForgetIso R H).hom.app W) ≫ μ (underlying R H) V W := by
  rw [Pseudofunctor.Representation.forget_μ, Pseudofunctor.Representation.forget_map,
    tensorIso_hom_hom, qcohRepresentationCompForgetIso_hom_app,
    qcohRepresentationCompForgetIso_hom_app, qcohRepresentationCompForgetIso_hom_app]
  -- The identities are not removed by `rw`, for the reason given in `unitIso_compat`.
  exact (Category.id_comp _).trans ((Category.comp_id _).trans
    ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)

variable (R)

private def coreMonoidalQcohRepresentation : (qcohRepresentation R H).CoreMonoidal :=
  .ofFaithful (G := underlying R H) (qcohRepresentationCompForgetIso R H) (unitIso R H)
    (tensorIso H) (unitIso_compat R H) (tensorIso_compat H)

/-- The functor sending a comodule `V` to the representation of the points of `Spec H` on `V~` is
strong monoidal. A point acts on `(V ⊗[R] W)~` by the tensor product of its actions on `V~` and
`W~`, and trivially on `R~`. -/
@[no_expose]
instance monoidalQcohRepresentation : (qcohRepresentation R H).Monoidal :=
  (coreMonoidalQcohRepresentation R H).toMonoidal

/-- The isomorphism `qcohRepresentationCompForgetIso R H`, which identifies the module underlying
the representation of `V` with `V~`, is monoidal. -/
instance isMonoidal_qcohRepresentationCompForgetIso_hom :
    NatTrans.IsMonoidal (qcohRepresentationCompForgetIso R H).hom :=
  Functor.CoreMonoidal.isMonoidal_ofFaithful (G := underlying R H)
    (qcohRepresentationCompForgetIso R H) (unitIso R H) (tensorIso H) (unitIso_compat R H)
    (tensorIso_compat H)

-- The comparison maps of `CoreMonoidal.toMonoidal` are the two directions of `εIso` and `μIso` by
-- definition. The next four proofs use this for `monoidalQcohRepresentation`.
-- In the statements `no_index` hides the category of representations from the index of `simp`. It
-- contains the carrier of `CommRingCat.of R`, which `simp` reduces to `R` before it looks for a
-- lemma.
/-- The unit comparison of `qcohRepresentation R H` is, after forgetting the action, that of the
functor sending a comodule to the quasi-coherent module of its underlying module. -/
@[simp]
theorem qcohRepresentation_ε_hom :
    (ε (D := no_index _) (qcohRepresentation R H)).hom =
      ε (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor :
        ComoduleCat.{u, u, u} R H ⥤ qcohPseudofunctor.{u}.obj (.mk (op (Spec (.of R))))) :=
  (congrArg (fun e : 𝟙_ _ ≅ (qcohRepresentation R H).obj (𝟙_ _) ↦ e.hom.hom)
    (Functor.CoreMonoidal.ofFaithful_εIso ..)).trans (unitIso_hom_hom R H)

variable {R H} in
/-- The tensor comparison of `qcohRepresentation R H` is, after forgetting the action, that of the
functor sending a comodule to the quasi-coherent module of its underlying module. -/
@[simp]
theorem qcohRepresentation_μ_hom (V W : ComoduleCat.{u, u, u} R H) :
    (μ (D := no_index _) (qcohRepresentation R H) V W).hom =
      μ (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor :
        ComoduleCat.{u, u, u} R H ⥤ qcohPseudofunctor.{u}.obj (.mk (op (Spec (.of R))))) V W :=
  (congrArg (fun e : (qcohRepresentation R H).obj V ⊗ (qcohRepresentation R H).obj W ≅
      (qcohRepresentation R H).obj (V ⊗ W) ↦ e.hom.hom)
    (Functor.CoreMonoidal.ofFaithful_μIso ..)).trans (tensorIso_hom_hom H V W)

/-- The inverse unit comparison of `qcohRepresentation R H` is, after forgetting the action, that of
the functor sending a comodule to the quasi-coherent module of its underlying module. -/
@[simp]
theorem qcohRepresentation_η_hom :
    (η (D := no_index _) (qcohRepresentation R H)).hom =
      η (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor :
        ComoduleCat.{u, u, u} R H ⥤ qcohPseudofunctor.{u}.obj (.mk (op (Spec (.of R))))) :=
  (congrArg (fun e : 𝟙_ _ ≅ (qcohRepresentation R H).obj (𝟙_ _) ↦ e.inv.hom)
    (Functor.CoreMonoidal.ofFaithful_εIso ..)).trans (unitIso_inv_hom R H)

variable {R H} in
/-- The inverse tensor comparison of `qcohRepresentation R H` is, after forgetting the action, that
of the functor sending a comodule to the quasi-coherent module of its underlying module. -/
@[simp]
theorem qcohRepresentation_δ_hom (V W : ComoduleCat.{u, u, u} R H) :
    (δ (D := no_index _) (qcohRepresentation R H) V W).hom =
      δ (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor :
        ComoduleCat.{u, u, u} R H ⥤ qcohPseudofunctor.{u}.obj (.mk (op (Spec (.of R))))) V W :=
  (congrArg (fun e : (qcohRepresentation R H).obj V ⊗ (qcohRepresentation R H).obj W ≅
      (qcohRepresentation R H).obj (V ⊗ W) ↦ e.inv.hom)
    (Functor.CoreMonoidal.ofFaithful_μIso ..)).trans (tensorIso_inv_hom H V W)

section BaseChange

open Pseudofunctor.Representation

variable {R} {S : Scheme.{u}} (s : S ⟶ Spec (.of R))

/-- The representation on the pullback of `V~` to `S` is strong monoidal in the comodule `V`. -/
@[no_expose]
instance monoidalQcohRepresentationOver : (qcohRepresentationOver H s).Monoidal :=
  inferInstanceAs (qcohRepresentation R H ⋙ Pseudofunctor.Representation.pullback s
    ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _)).Monoidal

-- In the next two proofs, present the functor as the composite defining
-- `qcohRepresentationOver` so that the comparison lemmas match its monoidal instance.
-- The final map law identifies the fibre over `Spec R` with its quasi-coherent sheaves.
/-- After forgetting the action, the unit comparison is that of `V ↦ s^* V~`. -/
@[simp]
theorem qcohRepresentationOver_ε_hom :
    (ε (D := no_index _) (qcohRepresentationOver H s)).hom =
      ε (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor ⋙
        (qcohPseudofunctor.map s.op.toLoc).toFunctor) := by
  change (ε (qcohRepresentation R H ⋙ Pseudofunctor.Representation.pullback s
    ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _))).hom = _
  rw [comp_ε, comp_hom, pullback_ε_hom, pullback_map_hom, qcohRepresentation_ε_hom]
  rw [comp_qcohPseudofunctor_obj_ε, comp_ε, comp_qcohPseudofunctor_map_ε]
  erw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- After forgetting the action, the tensor comparison is that of `V ↦ s^* V~`. -/
@[simp]
theorem qcohRepresentationOver_μ_hom (V W : ComoduleCat.{u, u, u} R H) :
    (μ (D := no_index _) (qcohRepresentationOver H s) V W).hom =
      μ (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor ⋙
        (qcohPseudofunctor.map s.op.toLoc).toFunctor) V W := by
  change (μ (qcohRepresentation R H ⋙ Pseudofunctor.Representation.pullback s
    ((Over.mapPullbackAdj s).compYonedaGrpIso.hom.app _)) V W).hom = _
  rw [comp_μ, comp_hom, pullback_μ_hom, pullback_map_hom, qcohRepresentation_μ_hom]
  rw [comp_qcohPseudofunctor_obj_μ, comp_μ, comp_qcohPseudofunctor_map_μ]
  erw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- After forgetting the action, the inverse unit comparison is that of `V ↦ s^* V~`. -/
@[simp]
theorem qcohRepresentationOver_η_hom :
    (η (D := no_index _) (qcohRepresentationOver H s)).hom =
      η (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor ⋙
        (qcohPseudofunctor.map s.op.toLoc).toFunctor) :=
  -- Forgetting a representation maps both directions to their underlying morphisms.
  congrArg Iso.inv (Iso.ext (qcohRepresentationOver_ε_hom H s) :
    (Pseudofunctor.Representation.forget _ _).mapIso (εIso (qcohRepresentationOver H s)) =
      εIso (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙
        (tildeEquiv (R := .of R)).functor ⋙ (qcohPseudofunctor.map s.op.toLoc).toFunctor))

/-- After forgetting the action, the inverse tensor comparison is that of `V ↦ s^* V~`. -/
@[simp]
theorem qcohRepresentationOver_δ_hom (V W : ComoduleCat.{u, u, u} R H) :
    (δ (D := no_index _) (qcohRepresentationOver H s) V W).hom =
      δ (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor ⋙
        (qcohPseudofunctor.map s.op.toLoc).toFunctor) V W :=
  -- Forgetting a representation maps both directions to their underlying morphisms.
  congrArg Iso.inv (Iso.ext (qcohRepresentationOver_μ_hom H s V W) :
    (Pseudofunctor.Representation.forget _ _).mapIso (μIso (qcohRepresentationOver H s) V W) =
      μIso (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙
        (tildeEquiv (R := .of R)).functor ⋙ (qcohPseudofunctor.map s.op.toLoc).toFunctor) V W)

/-- Forgetting the action on the representation over `S` identifies it monoidally with
the pullback of the quasi-coherent module of the underlying module. -/
instance isMonoidal_qcohRepresentationOverCompForgetIso_hom :
    NatTrans.IsMonoidal (qcohRepresentationOverCompForgetIso H s).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun X Y ↦ by
    rw [comp_μ, forget_μ, forget_map, qcohRepresentationOver_μ_hom]
    simp only [qcohRepresentationOverCompForgetIso_hom_app]
    erw [id_tensorHom_id, Category.id_comp, Category.comp_id]

end BaseChange

end ComoduleCat

end TauCeti
