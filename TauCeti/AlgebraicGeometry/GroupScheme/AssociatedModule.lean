/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Cohomologous
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The quasi-coherent module associated with a torsor and a representation

Let `G` be a group scheme over a scheme `S`, `J` a topology on schemes coarser than the fpqc
topology and `P` a torsor under `G` for `J`. A representation of `G` is a quasi-coherent module `V`
on `S` with an action of the points of `G` on its pullbacks
(`CategoryTheory.Pseudofunctor.Representation`). This file constructs the quasi-coherent module on
`S` associated with `P` and `V`, functorially in `V`: `OneCocycle.associated` twists the pullback of
`V` to `P` by the cocycle `IsTorsor.tautologicalCocycle` of the tautological point of `P` and
descends it to `S`. A section of `P` makes this cocycle cohomologous to the trivial one
(`IsTorsor.oneCohomologyRelation_one_tautologicalCocycle`). By
`OneCohomologyRelation.associatedIso` and `OneCocycle.associatedOneIso` the associated module is
then `V` itself.

There is no hypothesis on `G`: it need not be affine or flat. There is no finiteness hypothesis on
`V`. The associated module is finite locally free if and only if `V` is, and then it has the same
rank.

## Conventions

Torsors have a left action. Given a section of the associated module over an `S`-scheme `T`,
each point `p : T ⟶ P` over `S` identifies it with a section `e p` of the pullback of `V` to `T`.
These identifications satisfy `e (g • p) = g • e p`
(`pullHom_associatedModulePullbackIso_hom_app_comp_action_hom`). For the right action
`p * g = g⁻¹ • p` this reads `e (p * g) = g⁻¹ • e p`. The identifications are available locally
even when `P` has no point over `T`, since `P ⟶ S` is a covering.

## Main definitions

* `TauCeti.GroupScheme.associatedModule`: the functor sending a representation to the associated
  quasi-coherent module.
* `TauCeti.GroupScheme.associatedModulePullbackIso`: its pullback to `P` is the pullback of `V`,
  naturally in `V`.
* `TauCeti.GroupScheme.isoAssociatedModule`: a quasi-coherent module whose pullback to `P` is
  identified equivariantly with that of `V` is the associated module, by a unique isomorphism
  inducing the identification (`TauCeti.GroupScheme.eq_isoAssociatedModule`).
* `TauCeti.GroupScheme.isoAssociatedModuleOfSection`: if `P` has a section, the associated module
  is `V`. On points of `P` it is the action of `G`
  (`TauCeti.GroupScheme.map_isoAssociatedModuleOfSection_hom_app_comp`).

## Main results

* `TauCeti.GroupScheme.isFiniteLocallyFree_associatedModule_iff` and
  `TauCeti.GroupScheme.rank_associatedModule`: finite local freeness and rank.

## References

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  Chapter III, Lemma 3.1, for vector bundles over a field.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.5.8, as cited in
  Ciappara and Williamson, arXiv:2004.14791, Definition 5.8, for the associated sheaf on `X/H`.
-/

public section

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite AlgebraicGeometry
open PresheafOfGroups Pseudofunctor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonObj

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Grp (Over S)} {J : GrothendieckTopology Scheme.{u}} {P : Over S}
  [ModObj G.X P] (h : (J.over S).IsTorsor G P) (hJ : J ≤ Scheme.fpqcTopology)

include h hJ in
/-- Quasi-coherent modules satisfy effective descent along a torsor for a topology coarser than the
fpqc topology. -/
theorem isEquivalence_toDescentData_of_isTorsor :
    (qcohPseudofunctor.{u}.toDescentData fun _ : Unit ↦ P.hom).IsEquivalence :=
  qcohPseudofunctor.{u}.isEquivalence_toDescentData _ (hJ _ h.ofArrows_hom_mem)

/-- **The associated quasi-coherent module.** The functor sending a representation `V` of a group
scheme `G` over `S` in quasi-coherent modules to the module on `S` associated with `V` and the
torsor `P`: the descent along `P ⟶ S` of the pullback of `V`, twisted by the cocycle of the
tautological point of `P`. -/
def associatedModule :
    qcohPseudofunctor.{u}.Representation (yonedaGrp.obj G) ⥤
      AlgebraicGeometry.QuasicoherentSheaf S :=
  haveI : J.Subcanonical := .of_le hJ
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  h.tautologicalCocycle.associated

/-- The pullback to `P` of the associated module is the pullback of the module of the
representation, naturally in the representation. -/
def associatedModulePullbackIso :
    associatedModule h hJ ⋙ (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor ≅
      Representation.forget _ _ ⋙ (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor :=
  haveI : J.Subcanonical := .of_le hJ
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  h.tautologicalCocycle.associatedCompMapIso ()

variable (V : qcohPseudofunctor.{u}.Representation (yonedaGrp.obj G))

/-- **Equivariance of the identification on `P`.** If a point `g` of `G` takes the point `p₁` of `P`
to `p₂`, then the identifications of the associated module with `V` at `p₁` and `p₂` differ by the
action of `g`. -/
theorem pullHom_associatedModulePullbackIso_hom_app_comp_action_hom {T : Scheme.{u}} (q : T ⟶ S)
    {p₁ p₂ : Over.mk q ⟶ P} {g : Over.mk q ⟶ G.X} (hg : g • p₁ = p₂) :
    pullHom (M₂ := V.obj) ((associatedModulePullbackIso h hJ).hom.app V) p₁.left q q
          (Over.w p₁) (Over.w p₁) ≫ (V.action q g).hom =
      pullHom (M₂ := V.obj) ((associatedModulePullbackIso h hJ).hom.app V) p₂.left q q
          (Over.w p₂) (Over.w p₂) := by
  have : J.Subcanonical := .of_le hJ
  have := isEquivalence_toDescentData_of_isTorsor h hJ
  rw [h.eq_tautologicalCocycle_ev_iff.2 hg]
  exact h.tautologicalCocycle.pullHom_associatedCompMapIso_hom_app_comp_action_hom V q p₁.left
    p₂.left (Over.w p₁) (Over.w p₂)

section Recognition

variable {E : AlgebraicGeometry.QuasicoherentSheaf S}
  (e : (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.obj E ≅
    (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.obj V.obj)
  (he : ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ S) (p₁ p₂ : Over.mk q ⟶ P) (g : Over.mk q ⟶ G.X),
    g • p₁ = p₂ → pullHom e.hom p₁.left q q (Over.w p₁) (Over.w p₁) ≫ (V.action q g).hom =
      pullHom e.hom p₂.left q q (Over.w p₂) (Over.w p₂))

/-- **Recognition of the associated module.** A quasi-coherent module `E` on `S`, with an
identification `e` of its pullback to `P` with that of `V` satisfying the equivariance of
`pullHom_associatedModulePullbackIso_hom_app_comp_action_hom`, is isomorphic to the associated
module. -/
def isoAssociatedModule : E ≅ (associatedModule h hJ).obj V :=
  haveI : J.Subcanonical := .of_le hJ
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  h.tautologicalCocycle.isoAssociated V (fun _ ↦ e) fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
    he q (Over.homMk f₁ hf₁) (Over.homMk f₂ hf₂) _ (h.eq_tautologicalCocycle_ev_iff.1 rfl)

/-- On `P`, the isomorphism `isoAssociatedModule` is the given identification. This characterizes it
(`eq_isoAssociatedModule`). -/
@[reassoc (attr := simp)]
theorem map_isoAssociatedModule_hom_comp :
    (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map (isoAssociatedModule h hJ V e he).hom ≫
      (associatedModulePullbackIso h hJ).hom.app V = e.hom :=
  haveI : J.Subcanonical := .of_le hJ
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  h.tautologicalCocycle.map_isoAssociated_hom_comp V (fun _ ↦ e) _ ()

/-- `isoAssociatedModule` is the only isomorphism inducing the given identification on `P`. -/
theorem eq_isoAssociatedModule {e' : E ≅ (associatedModule h hJ).obj V}
    (h' : (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map e'.hom ≫
      (associatedModulePullbackIso h hJ).hom.app V = e.hom) :
    e' = isoAssociatedModule h hJ V e he :=
  haveI : J.Subcanonical := .of_le hJ
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  h.tautologicalCocycle.eq_isoAssociated V (fun _ ↦ e) _ fun _ ↦ h'

/-- Pulling back the inverse recognition map recovers the inverse identification. -/
@[reassoc (attr := simp)]
theorem associatedModulePullbackIso_inv_app_comp_map_isoAssociatedModule_inv :
    (associatedModulePullbackIso h hJ).inv.app V ≫
      (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map (isoAssociatedModule h hJ V e he).inv =
      e.inv := by
  have hi : (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.mapIso
      (isoAssociatedModule h hJ V e he) ≪≫ (associatedModulePullbackIso h hJ).app V = e :=
    Iso.ext (map_isoAssociatedModule_hom_comp h hJ V e he)
  exact congrArg Iso.inv hi

end Recognition

section Section

variable (x : 𝟙_ (Over S) ⟶ P)

/-- **The associated module of a trivial torsor.** A section `x` of the torsor identifies the module
of a representation with the associated module, naturally in the representation. -/
def isoAssociatedModuleOfSection :
    Representation.forget _ _ ≅ associatedModule h hJ :=
  haveI : J.Subcanonical := .of_le hJ
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (OneCocycle.associatedOneIso qcohPseudofunctor.{u} (yonedaGrp.obj G) fun _ : Unit ↦ P.hom).symm ≪≫
    (h.oneCohomologyRelation_one_tautologicalCocycle x).associatedIso

/-- The isomorphism given by a section, at the tautological point of `P`: it is the action of the
difference between the section and this point. -/
private theorem map_isoAssociatedModuleOfSection_hom_app_comp_id :
    (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map
          ((isoAssociatedModuleOfSection h hJ x).hom.app V) ≫
        (associatedModulePullbackIso h hJ).hom.app V =
      (V.action P.hom (h.sectionDifference x : P ⟶ G.X)).hom := by
  have : J.Subcanonical := .of_le hJ
  have := isEquivalence_toDescentData_of_isTorsor h hJ
  have h₁ := OneCocycle.map_associatedOneIso_inv_app (f := fun _ : Unit ↦ P.hom) V ()
  have h₂ := (h.oneCohomologyRelation_one_tautologicalCocycle x).map_associatedIso_hom_app_comp
    V ()
  rw [isoAssociatedModuleOfSection, associatedModulePullbackIso]
  -- The component at `V` of `α.symm ≪≫ β` is `α.inv.app V ≫ β.hom.app V` by definition. Rewriting
  -- fails since `(forget _ _).obj V` and `V.obj`, equal by definition, both occur in the types.
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans <| (Category.assoc _ _ _).trans <|
    (congrArg₂ (· ≫ ·) h₁ h₂).trans (Iso.inv_hom_id_app_assoc _ _ _)

/-- The isomorphism given by a section `x`, at a point `p` of `P`: if the point `g` of `G` takes `x`
to `p`, it is the action of `g`. In particular it is the identity at the point `x`. -/
theorem map_isoAssociatedModuleOfSection_hom_app_comp {T : Scheme.{u}} (q : T ⟶ S)
    {p : Over.mk q ⟶ P} {g : Over.mk q ⟶ G.X} (hg : g • (toUnit _ ≫ x) = p) :
    (qcohPseudofunctor.map q.op.toLoc).toFunctor.map
          ((isoAssociatedModuleOfSection h hJ x).hom.app V) ≫
        pullHom (M₂ := V.obj) ((associatedModulePullbackIso h hJ).hom.app V) p.left q q
          (Over.w p) (Over.w p) = (V.action q g).hom := by
  rw [(h.eq_comp_sectionDifference_iff x).2 hg, ← pullHom_map _ P.hom p.left q (Over.w p)]
  -- In the last step, restriction in `yonedaGrp.obj G` along `p` is composition with `p`, by
  -- definition.
  exact (pullHom_comp _ _ p.left q q q (Over.w p) (Over.w p) (Over.w p)).symm.trans <|
    (congrArg (fun a ↦ pullHom a p.left q q (Over.w p) (Over.w p))
      (map_isoAssociatedModuleOfSection_hom_app_comp_id h hJ V x)).trans
        (V.pullHom_action_hom p.left P.hom q (Over.w p) _)

end Section

/-- `associatedModulePullbackIso` on underlying modules. -/
private def pullbackAssociatedModuleObjIso :
    (Scheme.Modules.pullback P.hom).obj ((associatedModule h hJ).obj V).obj ≅
      (Scheme.Modules.pullback P.hom).obj V.obj.obj :=
  eqToIso (qcohPseudofunctor_map_toFunctor_obj_obj P.hom.op.toLoc
    ((associatedModule h hJ).obj V)).symm ≪≫
    (CategoryTheory.ObjectProperty.ι _).mapIso ((associatedModulePullbackIso h hJ).app V) ≪≫
      eqToIso (qcohPseudofunctor_map_toFunctor_obj_obj P.hom.op.toLoc V.obj)

/-- The associated module is finite locally free if and only if the module of the representation
is. -/
-- `simp↓` because `simp` splits `isFiniteLocallyFree` into local freeness and finite presentation,
-- after which the left-hand side no longer matches.
@[simp↓]
theorem isFiniteLocallyFree_associatedModule_iff :
    Scheme.Modules.isFiniteLocallyFree S ((associatedModule h hJ).obj V).obj ↔
      Scheme.Modules.isFiniteLocallyFree S V.obj.obj := by
  have hP (E : AlgebraicGeometry.QuasicoherentSheaf S) :
      Scheme.Modules.isFiniteLocallyFree S E.obj ↔
        Scheme.Modules.isFiniteLocallyFree P.left ((Scheme.Modules.pullback P.hom).obj E.obj) :=
    have : E.obj.IsQuasicoherent := E.property
    (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
      (fun _ : Unit ↦ P.hom) (hJ _ h.ofArrows_hom_mem) E.obj).trans (forall_const _)
  exact (hP _).trans <| ((Scheme.Modules.isFiniteLocallyFree P.left).prop_iff_of_iso
    (pullbackAssociatedModuleObjIso h hJ V)).trans (hP V.obj).symm

/-- **The rank of the associated module**, if it is finite locally free, is the rank of the module
of the representation. -/
@[simp]
theorem rank_associatedModule
    (hE : Scheme.Modules.isFiniteLocallyFree S ((associatedModule h hJ).obj V).obj) :
    FiniteLocallyFreeSheaf.rank ⟨_, hE⟩ =
      FiniteLocallyFreeSheaf.rank
        ⟨_, (isFiniteLocallyFree_associatedModule_iff h hJ V).1 hE⟩ := by
  have hV := (isFiniteLocallyFree_associatedModule_iff h hJ V).1 hE
  ext x
  obtain ⟨-, y, rfl⟩ := Scheme.jointlySurjective_of_mem_fpqcTopology (hJ _ h.ofArrows_hom_mem) x
  have hE' := Scheme.Modules.isFiniteLocallyFree_pullback P.hom hE
  have hV' := Scheme.Modules.isFiniteLocallyFree_pullback P.hom hV
  rw [← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply P.hom ⟨_, hE⟩ hE',
    ← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply P.hom ⟨_, hV⟩ hV',
    FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, hE'⟩) (F := ⟨_, hV'⟩)
      (pullbackAssociatedModuleObjIso h hJ V)]

end TauCeti.GroupScheme
