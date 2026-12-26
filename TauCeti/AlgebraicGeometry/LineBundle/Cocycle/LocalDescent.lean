/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle.BaseChange
import TauCeti.CategoryTheory.Sites.Over.Pullback

/-!
# Descent of line bundles trivialized on a base changed cover

Suppose `X ⟶ S` preserves global functions after every base change through `T`. A line bundle on
`T ×[S] X` that is trivialized over the pullback of an fpqc cover of `T` comes from `T`.
The transition functions of the line bundle give a unit cocycle on the pulled back family.
The cocycle descends to the original family and glues to the desired line bundle on `T`.

The argument adapts the Jacobian formalization's `AlgebraicGeometry.DescentCocycle.ofBaseChange`
and `AlgebraicGeometry.DescentCocycle.pull_ofBaseChange`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pseudofunctor MonoidalCategory
open LocallyDiscreteOpToCat

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open TauCeti.AlgebraicGeometry.UnitCocycle

variable {S X : Scheme.{u}} (f : X ⟶ S) {T : Over S} {ι : Type*}
  {U : ι → Over S} (g : ∀ i, U i ⟶ T)

private def pullbackTwistIso
    (c : UnitCocycle (S := ((Over.pullback f).obj T).left)
      (X := fun i ↦ ((Over.pullback f).obj (U i)).left)
      (fun i ↦ ((Over.pullback f).map (g i)).left))
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    {N : QuasicoherentSheaf T.left}
    (eN : (qcohPseudofunctor.toDescentData (fun i ↦ (g i).left)).obj N ≅
      (ofBaseChange f g c hf).twist ((qcohPseudofunctor.toDescentData
        (fun i ↦ (g i).left)).obj (𝟙_ (QuasicoherentSheaf T.left)))) :
    let d := fun i ↦ ((Over.pullback f).map (g i)).left
    (qcohPseudofunctor.toDescentData d).obj
        ((qcohPseudofunctor.map (pullback.fst T.hom f).op.toLoc).toFunctor.obj N) ≅
      c.twist ((qcohPseudofunctor.toDescentData d).obj
        (𝟙_ (QuasicoherentSheaf ((Over.pullback f).obj T).left))) := by
  have hc : (ofBaseChange f g c hf).pull
      (fun i ↦ (Over.isPullback_pullback_map_left f (g i)).w.symm) = c :=
    (pullBaseChange_eq_pull f g (ofBaseChange f g c hf)).symm.trans
      (pullBaseChange_ofBaseChange f g c hf)
  exact UnitCocycle.pullbackTwistOfTrivial (p := pullback.fst T.hom f) (α := id)
    (p' := fun i ↦ pullback.fst (U i).hom f)
    (fun i ↦ (Over.isPullback_pullback_map_left f (g i)).w.symm)
    (ofBaseChange f g c hf) c hc eN

/-- If `f` preserves global functions after every base change through `T`, a quasi-coherent
sheaf trivial on the pullback of an fpqc cover of `T` descends to a line bundle on `T`. -/
theorem exists_pullback_iso_of_locally_trivial
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (pullback.fst (p ≫ T.hom) f).appTop)
    (hg : Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
      Scheme.fpqcTopology T.left)
    (K : QuasicoherentSheaf ((Over.pullback f).obj T).left)
    (hK : ∀ i, Nonempty ((QuasicoherentSheaf.pullback ((Over.pullback f).map (g i)).left).obj K ≅
      𝟙_ (QuasicoherentSheaf ((Over.pullback f).obj (U i)).left))) :
    ∃ N : QuasicoherentSheaf T.left, SheafOfModules.isInvertible T.left N.obj ∧
      Nonempty ((QuasicoherentSheaf.pullback (pullback.fst T.hom f)).obj N ≅ K) := by
  let d := fun i ↦ ((Over.pullback f).map (g i)).left
  let D := qcohPseudofunctor.toDescentData d
  have hg' : Sieve.ofArrows _ d ∈ Scheme.fpqcTopology ((Over.pullback f).obj T).left :=
    Over.ofArrows_pullback_map_mem Scheme.fpqcTopology f g hg
  have := qcohPseudofunctor.isEquivalence_toDescentData d hg'
  let E := D.obj K
  let E' := D.obj (𝟙_ (QuasicoherentSheaf ((Over.pullback f).obj T).left))
  have eq (i : ι) : (qcohPseudofunctor.map (d i).op.toLoc).toFunctor =
      QuasicoherentSheaf.pullback (d i) := qcohPseudofunctor_map_toFunctor _
  -- `εIso` is stated for the units of the categories `qcohPseudofunctor.obj`. By definition these
  -- are the units of `QuasicoherentSheaf`, where `hK i` ends.
  let τ (i : ι) : E.obj i ≅ E'.obj i :=
    eqToIso (congrArg (·.obj K) (eq i)) ≪≫ (hK i).some ≪≫
      Functor.Monoidal.εIso (qcohPseudofunctor.map (d i).op.toLoc).toFunctor
  have inv (i : ι) : SheafOfModules.isInvertible _ (E'.obj i).obj := by
    -- The component of the trivial descent datum is the quasi-coherent pullback of the unit.
    change SheafOfModules.isInvertible _
      (((qcohPseudofunctor.map (d i).op.toLoc).toFunctor.obj
        (𝟙_ (QuasicoherentSheaf ((Over.pullback f).obj T).left)))).obj
    rw [qcohPseudofunctor_map_toFunctor_obj_obj]
    exact SheafOfModules.isInvertible_pullback (d i) (𝟙_ ((Over.pullback f).obj T).left.Modules)
  let c := ofIso E E' τ inv
  obtain ⟨N, hN, ⟨eN⟩⟩ := (ofBaseChange f g c hf).exists_isInvertible_iso_twist hg
  let e := pullbackTwistIso f g c hf eN ≪≫ (isoTwistOfIso E E' τ inv).symm
  have e' := (qcohPseudofunctor.toDescentData d).preimageIso e
  refine ⟨N, hN, ⟨?_⟩⟩
  have eq' : (qcohPseudofunctor.map (pullback.fst T.hom f).op.toLoc).toFunctor =
      QuasicoherentSheaf.pullback (pullback.fst T.hom f) :=
    qcohPseudofunctor_map_toFunctor _
  exact (eqToIso (congrArg (·.obj N) eq')).symm ≪≫ e'

end AlgebraicGeometry.Scheme.Hom
