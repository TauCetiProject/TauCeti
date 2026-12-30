/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Monoidal
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Cohomologous
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Monoidal
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
import TauCeti.CategoryTheory.Sites.Descent.Representation.Associated.Monoidal

/-!
# The quasi-coherent module associated with a torsor and a representation

Let `G` be a group scheme over a scheme `S`, `J` a topology on schemes coarser than the fpqc
topology and `P` a torsor under `G` for `J`. A representation of `G` is a quasi-coherent module `V`
on `S` with an action of the points of `G` on its pullbacks
(`CategoryTheory.Pseudofunctor.Representation`). This file constructs the quasi-coherent module on
`S` associated with `P` and `V`, functorially in `V`: `OneCocycle.associated` twists the pullback of
`V` to `P` by the cocycle `CategoryTheory.Grp.tautologicalCocycle` of the tautological point of `P`
and descends it to `S`. A section of `P` makes this cocycle cohomologous to the trivial one
(`CategoryTheory.Grp.oneCohomologyRelation_one_tautologicalCocycle`). By
`OneCohomologyRelation.associatedIso` and `OneCocycle.associatedOneIso` the associated module is
then `V` itself.

There is no hypothesis on `G`: it need not be affine or flat. There is no finiteness hypothesis on
`V`. The associated module of a tensor product is the tensor product of the associated modules. The
associated module is finite locally free if and only if `V` is, and then it has the same rank.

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

* `TauCeti.GroupScheme.monoidalAssociatedModule` and
  `TauCeti.GroupScheme.isMonoidal_associatedModulePullbackIso_hom`: the associated module functor is
  strong monoidal, compatibly with its identification on `P`.
* `TauCeti.GroupScheme.associatedModule_hom_ext`: morphisms into the associated module are equal if
  they agree on `P`.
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
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).associated

/-- The pullback to `P` of the associated module is the pullback of the module of the
representation, naturally in the representation. -/
def associatedModulePullbackIso :
    associatedModule h hJ ⋙ (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor ≅
      Representation.forget _ _ ⋙ (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor :=
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).associatedCompMapIso ()

-- The next five declarations are those for the functor `(G.tautologicalCocycle P).associated`.
-- By definition it is `associatedModule h hJ`, and its `associatedCompMapIso ()` is
-- `associatedModulePullbackIso h hJ`. The tensor product of `QuasicoherentSheaf S` is that of
-- `qcohPseudofunctor.obj (.mk (op S))`, also by definition.

/-- Morphisms into the associated module are equal if they agree on `P`. -/
theorem associatedModule_hom_ext {V : qcohPseudofunctor.{u}.Representation (yonedaGrp.obj G)}
    {E : AlgebraicGeometry.QuasicoherentSheaf S} {φ ψ : E ⟶ (associatedModule h hJ).obj V}
    (hφψ : (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map φ ≫
        (associatedModulePullbackIso h hJ).hom.app V =
      (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map ψ ≫
        (associatedModulePullbackIso h hJ).hom.app V) : φ = ψ :=
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).associated_hom_ext fun _ ↦ hφψ

/-- **The module associated with a tensor product.** The associated module functor is strong
monoidal: the module associated with `V ⊗ W` is the tensor product of the modules associated with
`V` and `W`, and the module associated with the unit is the structure sheaf. -/
-- Use `ε_comp_map_ε_comp_associatedModulePullbackIso_hom_app` and its analogue for `μ`, which
-- determine the comparison morphisms.
@[no_expose]
instance monoidalAssociatedModule : (associatedModule h hJ).Monoidal :=
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).monoidalAssociated

/-- The identification of the pullback of the associated module to `P` with the pullback of `V` is
compatible with tensor products. -/
instance isMonoidal_associatedModulePullbackIso_hom :
    NatTrans.IsMonoidal (associatedModulePullbackIso h hJ).hom :=
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).isMonoidal_associatedCompMapIso_hom ()

/-- On `P` the unit comparison of the associated module functor is that of the pullback functor.
This determines it, by `associatedModule_hom_ext`. -/
@[reassoc (attr := simp)]
theorem ε_comp_map_ε_comp_associatedModulePullbackIso_hom_app :
    Functor.LaxMonoidal.ε (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor ≫
      (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map
          (Functor.LaxMonoidal.ε (associatedModule h hJ)) ≫
        (associatedModulePullbackIso h hJ).hom.app (𝟙_ _) =
      Functor.LaxMonoidal.ε (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor :=
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).ε_comp_map_ε_comp_associatedCompMapIso_hom_app ()

/-- On `P` the tensor comparison of the associated module functor is that of the pullback functor.
This determines it, by `associatedModule_hom_ext`. -/
@[reassoc (attr := simp)]
theorem μ_comp_map_μ_comp_associatedModulePullbackIso_hom_app
    (V W : qcohPseudofunctor.{u}.Representation (yonedaGrp.obj G)) :
    Functor.LaxMonoidal.μ (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor
        ((associatedModule h hJ).obj V) ((associatedModule h hJ).obj W) ≫
      (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map
          (Functor.LaxMonoidal.μ (associatedModule h hJ) V W) ≫
        (associatedModulePullbackIso h hJ).hom.app (V ⊗ W) =
      ((associatedModulePullbackIso h hJ).hom.app V ⊗ₘ
          (associatedModulePullbackIso h hJ).hom.app W) ≫
        Functor.LaxMonoidal.μ (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor V.obj W.obj :=
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).μ_comp_map_μ_comp_associatedCompMapIso_hom_app V W ()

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
  have := h.isIso_leftSMul
  have := isEquivalence_toDescentData_of_isTorsor h hJ
  rw [G.eq_tautologicalCocycle_ev_iff.2 hg]
  -- The points `p₁` and `p₂` are `Over.homMk p₁.left _` and `Over.homMk p₂.left _`, by
  -- `Over.homMk_eta`.
  exact (G.tautologicalCocycle P).pullHom_associatedCompMapIso_hom_app_comp_action_hom V q
    p₁.left p₂.left (Over.w p₁) (Over.w p₂)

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
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).isoAssociated V (fun _ ↦ e) fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
    he q (Over.homMk f₁ hf₁) (Over.homMk f₂ hf₂) _
      (G.eq_tautologicalCocycle_ev_iff.1 rfl)

/-- On `P`, the isomorphism `isoAssociatedModule` is the given identification. This characterizes it
(`eq_isoAssociatedModule`). -/
@[reassoc (attr := simp)]
theorem map_isoAssociatedModule_hom_comp :
    (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map (isoAssociatedModule h hJ V e he).hom ≫
      (associatedModulePullbackIso h hJ).hom.app V = e.hom :=
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).map_isoAssociated_hom_comp V (fun _ ↦ e) _ ()

/-- `isoAssociatedModule` is the only isomorphism inducing the given identification on `P`. -/
theorem eq_isoAssociatedModule {e' : E ≅ (associatedModule h hJ).obj V}
    (h' : (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map e'.hom ≫
      (associatedModulePullbackIso h hJ).hom.app V = e.hom) :
    e' = isoAssociatedModule h hJ V e he :=
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (G.tautologicalCocycle P).eq_isoAssociated V (fun _ ↦ e) _ fun _ ↦ h'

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
  haveI := h.isIso_leftSMul
  haveI := isEquivalence_toDescentData_of_isTorsor h hJ
  (OneCocycle.associatedOneIso qcohPseudofunctor.{u} (yonedaGrp.obj G) fun _ : Unit ↦ P.hom).symm ≪≫
    (G.oneCohomologyRelation_one_tautologicalCocycle x).associatedIso

/-- The isomorphism given by a section, at the tautological point of `P`: it is the action of the
difference between the section and this point. -/
private theorem map_isoAssociatedModuleOfSection_hom_app_comp_id :
    (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map
          ((isoAssociatedModuleOfSection h hJ x).hom.app V) ≫
        (associatedModulePullbackIso h hJ).hom.app V =
      haveI := h.isIso_leftSMul
      (V.action P.hom (lift (toUnit P ≫ x) (𝟙 P) ≫ ModObj.diff G.X P)).hom := by
  have := h.isIso_leftSMul
  have := isEquivalence_toDescentData_of_isTorsor h hJ
  have h₁ := OneCocycle.map_associatedOneIso_inv_app (f := fun _ : Unit ↦ P.hom) V ()
  have h₂ :=
    (G.oneCohomologyRelation_one_tautologicalCocycle x).map_associatedIso_hom_app_comp V ()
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
  have := h.isIso_leftSMul
  have hg' : g = p ≫ lift (toUnit P ≫ x) (𝟙 P) ≫ ModObj.diff G.X P := by
    rw [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id, ModObj.eq_lift_diff_iff]
    exact hg
  rw [hg', ← pullHom_map _ P.hom p.left q (Over.w p)]
  -- In the last step, restriction in `yonedaGrp.obj G` along `p` is composition with `p`, by
  -- definition.
  exact (pullHom_comp _ _ p.left q q q (Over.w p) (Over.w p) (Over.w p)).symm.trans <|
    (congrArg (fun a ↦ pullHom a p.left q q (Over.w p) (Over.w p))
      (map_isoAssociatedModuleOfSection_hom_app_comp_id h hJ V x)).trans
        (V.pullHom_action_hom p.left P.hom q (Over.w p) _)

end Section

/-- The associated module is finite locally free if and only if the module of the representation
is. -/
-- `simp↓` because `simp` splits `isFiniteLocallyFree` into local freeness and finite presentation,
-- after which the left-hand side no longer matches.
@[simp↓]
theorem isFiniteLocallyFree_associatedModule_iff :
    Scheme.Modules.isFiniteLocallyFree S ((associatedModule h hJ).obj V).obj ↔
      Scheme.Modules.isFiniteLocallyFree S V.obj.obj := by
  have := h.isIso_leftSMul
  have := isEquivalence_toDescentData_of_isTorsor h hJ
  have : V.obj.obj.IsQuasicoherent := V.obj.property
  -- By `OneCocycle.twist_obj_obj` and `qcohPseudofunctor_map_toFunctor_obj_obj` the component of
  -- the twisted descent datum is the pullback of `V`.
  exact (isFiniteLocallyFree_iff_forall_obj_of_toDescentData_iso (hJ _ h.ofArrows_hom_mem)
    ((G.tautologicalCocycle P).associatedCompToDescentDataIso.app V)).trans
      (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology _
        (hJ _ h.ofArrows_hom_mem) V.obj.obj).symm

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
  obtain ⟨y, rfl⟩ := (surjective_of_isTorsor hJ h).surj x
  have := h.isIso_leftSMul
  have := isEquivalence_toDescentData_of_isTorsor h hJ
  have hD := Scheme.Modules.isFiniteLocallyFree_pullback P.hom hV
  -- By `OneCocycle.twist_obj_obj` and `qcohPseudofunctor_map_toFunctor_obj_obj` the component of
  -- the twisted descent datum is the pullback of `V`. So both ranks at `P.hom y` are the rank of
  -- this pullback at `y`.
  have h₁ := rank_mk_obj_apply_of_toDescentData_iso
    (E := ⟨((associatedModule h hJ).obj V).obj, hE⟩)
    ((G.tautologicalCocycle P).associatedCompToDescentDataIso.app V) () hD y
  have h₂ := FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply P.hom ⟨V.obj.obj, hV⟩ hD y
  exact h₁.symm.trans h₂

end TauCeti.GroupScheme
