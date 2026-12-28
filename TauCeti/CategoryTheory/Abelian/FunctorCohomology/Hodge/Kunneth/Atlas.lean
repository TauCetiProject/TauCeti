/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.CrossProduct
public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Basic
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.EtaleChart.Charting
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Kunneth.Charting
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Kunneth.ClosedClass

/-!
# The Künneth formula for functors with an atlas

Let `k` be a field of characteristic zero and let `F` and `G` be functors of points on commutative
`k`-algebras with atlases (`TauCeti.FunctorOfPoints.HasAtlas`), for instance `F = G`. Then cross
products span the Hodge cohomology of `F × G`: every class in `H^n_Hdg(F × G)` is a finite sum of
cross products `x × y` with `x ∈ H^a_Hdg(F)`, `y ∈ H^b_Hdg(G)` and `a + b = n`.

The Hodge classes are taken with coefficients raised to `AddCommGrpCat.{u + 1}`, the universe of the
category of Hodge pairs (`CategoryTheory.Functor.RaisedHodgeCohomology`). There a subfunctor that is
Zariski-locally everything has the same Hodge cohomology, so `F` and `G` can be replaced by charting
subfunctors `V` and `W`, and `F × G` by `V × W`. For `V` and `W`, which are built from
corepresentable functors of Hodge pairs, the formula is
`TauCeti.CommAlgCat.HodgePair.mem_closure_raisedHodgeCohomologyCross`.

## Main results

* `TauCeti.FunctorOfPoints.IsChartingSubfunctor.mem_closure_raisedHodgeCohomologyCross`: the Künneth
  formula on `ℤ[F] ⊗ ℤ[G]` for `F` and `G` with charting subfunctors.
* `TauCeti.FunctorOfPoints.HasAtlas.mem_closure_raisedHodgeCohomologyCross`: the Künneth formula on
  `F × G` for `F` and `G` with atlases.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/Kunneth.lean` (declaration `New.Variety.kunneth`); Apache 2.0, Copyright
  2026 Anthropic, PBC. The statement is adapted from this declaration, where `F = G`.
* The Stacks project, Tag 0BEC, for the Künneth formula in coherent cohomology.
-/

public section

open CategoryTheory Limits Abelian CartesianMonoidalCategory MonoidalCategory
open TauCeti.CommAlgCat TauCeti.CommAlgCat.HodgePair

universe t u

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [Field k] [CharZero k]
  [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]
  {F G : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}

/-- **The Künneth formula for functors with charting subfunctors.** Let `k` be a field of
characteristic zero, and let `F` and `G` have charting subfunctors. Then every raised Hodge class of
degree `n` on `ℤ[F] ⊗ ℤ[G]` is a finite sum of cross products of raised Hodge classes on `F` and on
`G` of degrees `a` and `b` with `a + b = n`. -/
theorem IsChartingSubfunctor.mem_closure_raisedHodgeCohomologyCross {V : Subfunctor F}
    {W : Subfunctor G} (hV : IsChartingSubfunctor V) (hW : IsChartingSubfunctor W) {n : ℕ}
    (w : (((objectwiseTensor _).obj ((opOp _ ⋙ F) ⋙ AddCommGrpCat.free)).obj
      ((opOp _ ⋙ G) ⋙ AddCommGrpCat.free)).RaisedHodgeCohomology.{t} n) :
    w ∈ AddSubmonoid.closure {v | ∃ (a b : ℕ) (h : a + b = n)
      (x : ((opOp _ ⋙ F) ⋙ AddCommGrpCat.free).RaisedHodgeCohomology.{t} a)
      (y : ((opOp _ ⋙ G) ⋙ AddCommGrpCat.free).RaisedHodgeCohomology.{t} b),
        v = Functor.raisedHodgeCohomologyCross x y h} := by
  let i := (V.whiskerLeft (opOp _)).ι
  let j := (W.whiskerLeft (opOp _)).ι
  have hi : (Subfunctor.range i).IsZariskiLocallyTop
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}) :=
    ((V.whiskerLeft (opOp _)).range_ι).symm ▸ hV.isZariskiLocallyTop
  have hj : (Subfunctor.range j).IsZariskiLocallyTop
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}) :=
    ((W.whiskerLeft (opOp _)).range_ι).symm ▸ hW.isZariskiLocallyTop
  -- Restriction to `ℤ[V] ⊗ ℤ[W]` is bijective, since `V × W` is Zariski-locally everything.
  let τ := ((objectwiseTensor _).map (Functor.whiskerRight i AddCommGrpCat.free)).app
      ((W.whiskerLeft (opOp _)).toFunctor ⋙ AddCommGrpCat.free) ≫
    ((objectwiseTensor _).obj ((opOp _ ⋙ F) ⋙ AddCommGrpCat.free)).map
      (Functor.whiskerRight j AddCommGrpCat.free)
  have hτ : Function.Bijective (NatTrans.raisedHodgeCohomologyPullback.{t} τ n) := by
    have h := NatTrans.raisedHodgeCohomologyPullback_free_bijective.{t} (prod.map i j)
      (Subfunctor.range_prodMap i j ▸ (hi.preimage _).inf (hj.preimage _)) n
    have e := congrArg (fun α ↦ ⇑(NatTrans.raisedHodgeCohomologyPullback.{t} α n))
      (Functor.freeProdToTensor_naturality i j)
    simp only [NatTrans.raisedHodgeCohomologyPullback_comp _ _ n, LinearMap.coe_comp] at e
    refine (Function.Bijective.of_comp_iff'
      (NatTrans.raisedHodgeCohomologyPullback_bijective_of_isIso.{t}
        (Functor.freeProdToTensor _ _) n) _).1 ?_
    rw [NatTrans.raisedHodgeCohomologyPullback_comp, LinearMap.coe_comp, ← e]
    exact h.comp (NatTrans.raisedHodgeCohomologyPullback_bijective_of_isIso _ n)
  -- The formula holds on `ℤ[V] ⊗ ℤ[W]`, and there every class of `V` or `W` is a restriction.
  refine (AddSubmonoid.mem_map_iff_mem hτ.1
    (f := (NatTrans.raisedHodgeCohomologyPullback τ n).toAddMonoidHom)).1
      (AddSubmonoid.closure_le.2 ?_ (HodgePair.mem_closure_raisedHodgeCohomologyCross
        (prop_sqZeroExt_free_of_isChartingSubfunctor hV)
        (prop_sqZeroExt_free_of_isChartingSubfunctor hW)
        (NatTrans.raisedHodgeCohomologyPullback τ n w)))
  rintro _ ⟨a, b, h, x, y, rfl⟩
  obtain ⟨x, rfl⟩ := (NatTrans.raisedHodgeCohomologyPullback_free_bijective.{t} i hi a).2 x
  obtain ⟨y, rfl⟩ := (NatTrans.raisedHodgeCohomologyPullback_free_bijective.{t} j hj b).2 y
  exact ⟨_, AddSubmonoid.subset_closure ⟨a, b, h, x, y, rfl⟩,
    Functor.raisedHodgeCohomologyPullback_raisedHodgeCohomologyCross _ _ x y h⟩

/-- **The Künneth formula for functors with an atlas.** Let `k` be a field of characteristic zero,
and let `F` and `G` have atlases of dimensions `d` and `e`. Then every raised Hodge class of degree
`n` on `F × G` is a finite sum of cross products `x × y`, pulled back along
`ℤ[F × G] ⟶ ℤ[F] ⊗ ℤ[G]`, of raised Hodge classes `x` on `F` and `y` on `G` of degrees `a` and `b`
with `a + b = n`. -/
theorem HasAtlas.mem_closure_raisedHodgeCohomologyCross {d e : ℕ} (hF : HasAtlas F d)
    (hG : HasAtlas G e) {n : ℕ}
    (w : (((opOp _ ⋙ F) ⊗ (opOp _ ⋙ G)) ⋙ AddCommGrpCat.free).RaisedHodgeCohomology.{t} n) :
    w ∈ AddSubmonoid.closure {v | ∃ (a b : ℕ) (h : a + b = n)
      (x : ((opOp _ ⋙ F) ⋙ AddCommGrpCat.free).RaisedHodgeCohomology.{t} a)
      (y : ((opOp _ ⋙ G) ⋙ AddCommGrpCat.free).RaisedHodgeCohomology.{t} b),
        v = NatTrans.raisedHodgeCohomologyPullback
          (Functor.whiskerRight (prod.lift (fst (opOp _ ⋙ F) (opOp _ ⋙ G)) (snd _ _))
            AddCommGrpCat.free ≫ Functor.freeProdToTensor _ _) n
          (Functor.raisedHodgeCohomologyCross x y h)} := by
  obtain ⟨V, hV⟩ := hF.exists_isChartingSubfunctor
  obtain ⟨W, hW⟩ := hG.exists_isChartingSubfunctor
  have hc : ((tensorProductIsBinaryProduct (opOp _ ⋙ F) (opOp _ ⋙ G)).conePointUniqueUpToIso
      (prodIsProd _ _)).hom = prod.lift (fst (opOp _ ⋙ F) (opOp _ ⋙ G)) (snd _ _) :=
    Limits.prod.hom_ext
      ((IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.left)).trans
        (prod.lift_fst _ _).symm)
      ((IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk WalkingPair.right)).trans
        (prod.lift_snd _ _).symm)
  have : IsIso (prod.lift (fst (opOp _ ⋙ F) (opOp _ ⋙ G)) (snd _ _)) := hc ▸ inferInstance
  let p := Functor.whiskerRight (prod.lift (fst (opOp _ ⋙ F) (opOp _ ⋙ G)) (snd _ _))
    AddCommGrpCat.free ≫ Functor.freeProdToTensor _ _
  obtain ⟨w, rfl⟩ := (NatTrans.raisedHodgeCohomologyPullback_bijective_of_isIso.{t} p n).2 w
  induction hV.mem_closure_raisedHodgeCohomologyCross hW w using
    AddSubmonoid.closure_induction with
  | mem v hv =>
    obtain ⟨a, b, h, x, y, rfl⟩ := hv
    exact AddSubmonoid.subset_closure ⟨a, b, h, x, y, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'

end TauCeti.FunctorOfPoints
