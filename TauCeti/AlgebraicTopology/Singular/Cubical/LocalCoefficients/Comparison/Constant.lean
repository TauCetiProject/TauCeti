/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Constant
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative

/-!
# The comparison with local coefficients on a constant system

Let `k` be a ring. Cubical chains with coefficients in the constant local system with fibre `k`
are the ordinary cubical chains over `k`
(`TauCeti.LocalCoefficientSystem.normalizedTwistedCubicalChainComplexConstantIso`), and simplicial
chains with coefficients in it are the ordinary simplicial chains
(`TauCeti.LocalCoefficientSystem.twistedChainComplexConstantIso`). Read through these
identifications, the comparison `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularMap` of
cubical with simplicial chains with local coefficients becomes a natural chain map from the
ordinary cubical chains to the ordinary simplicial chains
(`TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstant`). This file compares it with the
comparison `TauCeti.cubicalToSingular` without coefficients.

The two chain maps need not be equal. Both are built from a chain of the model cube `Iⁿ` by
pushing it forward along every cube, but the comparison with local coefficients pushes forward the
integral model chain `TauCeti.cubicalToSingularGen (ULift ℤ) n`, while the comparison over `k` uses
`TauCeti.cubicalToSingularGen k n`, and the method of acyclic models chooses the two independently.
They agree in degree zero, where both send a point to the same point
(`TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstant_app_f_zero`). So by acyclic
models they are naturally chain homotopic
(`TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstantHomotopy`), and they induce the
same map on homology: on a constant system, the map induced on homology by the comparison with
local coefficients is the inverse of the comparison isomorphism
`TauCeti.singularCubicalHomologyIso` from singular to cubical homology without coefficients
(`TauCeti.LocalCoefficientSystem.homologyMap_twistedCubicalToSingularMap_constant`).

The homotopy is natural, so it descends to relative chains. Relative cubical chains with
coefficients in the constant system are the ordinary relative cubical chains
(`TopPair.twistedCubicalChainComplexConstantIso`), and the relative comparison with local
coefficients `TopPair.twistedCubicalToSingularRel` is chain homotopic, through these
identifications, to the relative comparison `TopPair.cubicalToSingularRel` without coefficients
(`TopPair.twistedCubicalToSingularRelConstantHomotopy`). On homology, the relative comparison
isomorphism `TopPair.twistedCubicalSingularHomologyIso` on a constant system agrees with the
inverse of the relative comparison isomorphism `TopPair.singularCubicalHomologyIso` from relative
singular to relative cubical homology without coefficients
(`TopPair.twistedCubicalSingularHomologyIso_constant`).

These results are the constant-system input for comparing a local system `L` with a constant
one: together with the naturality of the relative comparison isomorphism in the local system
(`TopPair.twistedCubicalSingularHomologyIso_hom_naturality`), they let a morphism to `L` from the
constant system read classes with coefficients in `L` through classes without coefficients. This
file does not carry out that comparison for any particular `L`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstant k`: the comparison with local
  coefficients on the constant system with fibre `k`, as a natural chain map from the ordinary
  cubical chains to the ordinary simplicial chains.
* `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstantHomotopy k X`: the natural chain
  homotopy from it to `TauCeti.cubicalToSingular`.
* `TopPair.twistedCubicalChainComplexConstantIso k P`: relative cubical chains with coefficients
  in the constant system with fibre `k` are the ordinary relative cubical chains.
* `TopPair.twistedCubicalToSingularRelConstantHomotopy k P`: the chain homotopy between the two
  relative comparisons.

## Main results

* `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstant_app_f_zero`: in degree zero
  the two comparisons agree.
* `TauCeti.LocalCoefficientSystem.homologyMap_twistedCubicalToSingularMap_constant`: on a
  constant system, the comparison with local coefficients induces on homology the inverse of the
  comparison isomorphism `TauCeti.singularCubicalHomologyIso` without coefficients.
* `TopPair.twistedCubicalSingularHomologyIso_constant`: the same for relative homology, with the
  inverse of `TopPair.singularCubicalHomologyIso`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II (cubical chains with local coefficients).
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and XIV (the
  comparison of cubical and simplicial chains, and the method of acyclic models).
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti

namespace LocalCoefficientSystem

variable (k : Type u) [Ring k]

/-- The component at `X` of `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstant`: the
comparison with local coefficients on the constant system with fibre `k`, read through the
identifications of chains with constant coefficients with ordinary chains. -/
private def twistedCubicalToSingularConstantApp (X : TopCat.{u}) :
    (normalizedCubicalChainComplex.{u} k).obj X ⟶ (singularChains k).obj X :=
  (normalizedTwistedCubicalChainComplexConstantIso k X).inv ≫
    twistedCubicalToSingularMap ((constantFunctor X).obj (ModuleCat.of k k)) ≫
    (twistedChainComplexConstantIso X (ModuleCat.of k k)).hom

/-- Naturality of `twistedCubicalToSingularConstantApp`, from the naturality in the space of the
comparison with local coefficients and of the two identifications. -/
private theorem twistedCubicalToSingularConstantApp_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (normalizedCubicalChainComplex.{u} k).map f ≫ twistedCubicalToSingularConstantApp k Y =
      twistedCubicalToSingularConstantApp k X ≫ (singularChains k).map f := by
  -- The pullback of the constant system along `f` is identified with the constant system by
  -- `pullbackConstantIso`; both comparisons are natural in that change of coefficients.
  set e := pullbackConstantIso f.hom (ModuleCat.of k k)
  have hA := normalizedTwistedCubicalChainComplexConstantIso_hom_naturality (R := k) f
  have hB := twistedCubicalToSingularMap_naturality f ((constantFunctor Y).obj (ModuleCat.of k k))
  have hC := twistedCubicalToSingularMap_coefficientMap_naturality e.inv
  have hD := twistedChainComplexConstantIso_hom_space_naturality f (ModuleCat.of k k)
  have hcub : normalizedTwistedCubicalChainComplexCoefficientMap e.inv ≫
      normalizedTwistedCubicalChainComplexCoefficientMap e.hom = 𝟙 _ := by
    simpa only [normalizedTwistedCubicalChainComplexCoefficientIso_hom,
      normalizedTwistedCubicalChainComplexCoefficientIso_inv] using
      (normalizedTwistedCubicalChainComplexCoefficientIso e).inv_hom_id
  have hsing : twistedChainComplexCoefficientMap e.inv ≫ twistedChainComplexCoefficientMap e.hom =
      𝟙 _ := by
    -- The fibre universe of the simplicial chains is `max v w`; the constant system over `k`
    -- fixes it to `u` only up to `max u ?w = u`, which unification cannot solve, so `w` is given.
    simpa only [twistedChainComplexCoefficientIso_hom, twistedChainComplexCoefficientIso_inv] using
      (twistedChainComplexCoefficientIso.{u, u, u} e).inv_hom_id
  have hA' : (normalizedCubicalChainComplex.{u} k).map f =
      (normalizedTwistedCubicalChainComplexConstantIso k X).inv ≫
        normalizedTwistedCubicalChainComplexCoefficientMap e.inv ≫
        normalizedTwistedCubicalChainComplexMap f.hom ((constantFunctor Y).obj (ModuleCat.of k k)) ≫
        (normalizedTwistedCubicalChainComplexConstantIso k Y).hom := by
    rw [hA, reassoc_of% hcub, Iso.inv_hom_id_assoc]
  rw [hA', twistedCubicalToSingularConstantApp, twistedCubicalToSingularConstantApp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hB, hD, reassoc_of% hC, reassoc_of% hsing]

/-- The **comparison with local coefficients on a constant system**: the comparison
`TauCeti.LocalCoefficientSystem.twistedCubicalToSingularMap` of cubical with simplicial chains with
coefficients in the constant system with fibre `k`, read through the identifications of both sides
with ordinary chains, is a natural chain map from the ordinary cubical chains over `k` to the
ordinary simplicial chains over `k`. -/
def twistedCubicalToSingularConstant : normalizedCubicalChainComplex.{u} k ⟶ singularChains k where
  app := twistedCubicalToSingularConstantApp k
  naturality _ _ f := twistedCubicalToSingularConstantApp_naturality k f

/-- The component at `X` of `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstant` is
the comparison with local coefficients on the constant system on `X`, read through the
identifications of chains with constant coefficients with ordinary chains. -/
theorem twistedCubicalToSingularConstant_app (X : TopCat.{u}) :
    (twistedCubicalToSingularConstant k).app X =
      (normalizedTwistedCubicalChainComplexConstantIso k X).inv ≫
        twistedCubicalToSingularMap ((constantFunctor X).obj (ModuleCat.of k k)) ≫
        (twistedChainComplexConstantIso X (ModuleCat.of k k)).hom :=
  (rfl)

/-- The comparison with local coefficients on a constant system sends a point cube to the point,
as the comparison without coefficients does (`TauCeti.cubicalToSingular_app_f_zero_ofCube`). -/
theorem twistedCubicalToSingularConstant_app_f_zero_ofCube_const {X : TopCat.{u}} (x : X) :
    ((twistedCubicalToSingularConstant k).app X).f 0
        (NormalizedCubicalChain.ofCube X k (ContinuousMap.const _ x)) =
      simplexChain (TopCat.toSSetObj₀Equiv.symm x) 1 := by
  set L := (constantFunctor X).obj (ModuleCat.of k k)
  -- The fibres of the constant system are `k` only by definition, so the coefficient `1` is
  -- passed through the identifications as a term rather than by rewriting.
  have h0 : (normalizedTwistedCubicalChainComplexConstantIso k X).hom.f 0
      (NormalizedTwistedCubicalChain.ofCube L (ContinuousMap.const _ x) (1 : k)) =
      NormalizedCubicalChain.ofCube X k (ContinuousMap.const _ x) := by
    rw [normalizedTwistedCubicalChainComplexConstantIso_hom_f]
    exact (normalizedTwistedCubicalChainConstantEquiv_ofCube (R := k) _ (1 : k)).trans
      (NormalizedCubicalChain.ofCube_def k _).symm
  have h1 : (normalizedTwistedCubicalChainComplexConstantIso k X).inv.f 0
      (NormalizedCubicalChain.ofCube X k (ContinuousMap.const _ x)) =
      NormalizedTwistedCubicalChain.ofCube L (ContinuousMap.const _ x) (1 : k) := by
    rw [← h0]
    exact Iso.hom_inv_id_apply
      (HomologicalComplex.Hom.isoApp (normalizedTwistedCubicalChainComplexConstantIso k X) 0) _
  have h2 : (twistedCubicalToSingularMap L).f 0
      (NormalizedTwistedCubicalChain.ofCube L (ContinuousMap.const _ x) (1 : k)) =
      ιTwistedChainComplex L 0 (ULift.up (TopCat.ofHom (ContinuousMap.const _ x))) (1 : k) := by
    rw [twistedCubicalToSingularMap_f]
    exact normalizedTwistedCubicalToSingular_ofCube_const L x (1 : k)
  rw [twistedCubicalToSingularConstant_app]
  -- `rw [HomologicalComplex.comp_f, CategoryTheory.comp_apply]` finds no composite to rewrite:
  -- the argument has type `NormalizedCubicalChain X k 0`, which is the degree `0` module of the
  -- complex only by unfolding, so the goal is not type correct at the transparency `rw` uses.
  -- `change` states the composite applied componentwise instead.
  change (twistedChainComplexConstantIso X (ModuleCat.of k k)).hom.f 0
    ((twistedCubicalToSingularMap L).f 0
      ((normalizedTwistedCubicalChainComplexConstantIso k X).inv.f 0
        (NormalizedCubicalChain.ofCube X k (ContinuousMap.const _ x)))) = _
  rw [h1, h2]
  exact ConcreteCategory.congr_hom
    (ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f X (ModuleCat.of k k) 0 _) (1 : k)

/-- **In degree zero the comparisons with and without local coefficients agree** on a constant
system: both send every point to itself. -/
theorem twistedCubicalToSingularConstant_app_f_zero (X : TopCat.{u}) :
    ((twistedCubicalToSingularConstant k).app X).f 0 = ((cubicalToSingular k).app X).f 0 :=
  ModuleCat.hom_ext (NormalizedCubicalChain.linearMap_ext fun c ↦ by
    have hc : c = ContinuousMap.const _ (c fun i ↦ i.elim0) :=
      (SingularCube.eq_point c).trans (ContinuousMap.ext fun t ↦ SingularCube.point_apply _ t)
    refine (congrArg (fun c' ↦ ((twistedCubicalToSingularConstant k).app X).f 0
      (NormalizedCubicalChain.ofCube X k c')) hc).trans ?_
    exact (twistedCubicalToSingularConstant_app_f_zero_ofCube_const k _).trans
      (cubicalToSingular_app_f_zero_ofZeroCube (k := k) c).symm)

/-- **The comparisons with and without local coefficients are naturally homotopic** on a constant
system. The two natural chain maps from cubical to simplicial chains agree in degree zero, so the
method of acyclic models gives a natural chain homotopy between them. -/
def twistedCubicalToSingularConstantHomotopy (X : TopCat.{u}) :
    Homotopy ((twistedCubicalToSingularConstant k).app X) ((cubicalToSingular k).app X) :=
  (cubicalModelPresentation k).homotopy (isAcyclicOn_singularChains_cubicalModelPresentation k)
    _ _ (fun X x ↦ by rw [twistedCubicalToSingularConstant_app_f_zero]) X

/-- The homotopy `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstantHomotopy` is
natural. -/
theorem twistedCubicalToSingularConstantHomotopy_hom_naturality {X Y : TopCat.{u}} (f : X ⟶ Y)
    (i j : ℕ) :
    ((normalizedCubicalChainComplex k).map f).f i ≫
        (twistedCubicalToSingularConstantHomotopy k Y).hom i j =
      (twistedCubicalToSingularConstantHomotopy k X).hom i j ≫ ((singularChains k).map f).f j :=
  AcyclicModels.ModelPresentation.homotopy_hom_naturality _ _ _ _ _ f i j

/-- **On a constant system, the comparison with local coefficients agrees with the comparison
without coefficients on homology**: read through the identifications of cubical and simplicial
chains with constant coefficients with ordinary chains, the map induced by
`TauCeti.LocalCoefficientSystem.twistedCubicalToSingularMap` on homology is the inverse
`(singularCubicalHomologyIso k X n).inv` of the comparison isomorphism
`TauCeti.singularCubicalHomologyIso` from singular to cubical homology, that is, the map induced on
homology by `TauCeti.cubicalToSingular`. -/
@[reassoc]
theorem homologyMap_twistedCubicalToSingularMap_constant (X : TopCat.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (normalizedTwistedCubicalChainComplexConstantIso k X).inv n ≫
        HomologicalComplex.homologyMap
          (twistedCubicalToSingularMap ((constantFunctor X).obj (ModuleCat.of k k))) n ≫
        HomologicalComplex.homologyMap (twistedChainComplexConstantIso X (ModuleCat.of k k)).hom n =
      (singularCubicalHomologyIso k X n).inv := by
  rw [singularCubicalHomologyIso_inv, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  exact (twistedCubicalToSingularConstantHomotopy k X).homologyMap_eq n

end LocalCoefficientSystem

end TauCeti

open TauCeti TauCeti.LocalCoefficientSystem

namespace TopPair

variable (k : Type u) [Ring k] (P : TopPair.{u})

/-- The identification of the restriction of a constant system with the constant system on the
subspace, on cubical chains. -/
private def subspaceConstantCubicalChainComplexIso :
    (P.subspaceSystem ((constantFunctor P.fst).obj (ModuleCat.of k k))
      ).normalizedTwistedCubicalChainComplex ≅
      (normalizedCubicalChainComplex.{u} k).obj P.snd :=
  normalizedTwistedCubicalChainComplexCoefficientIso
      (pullbackConstantIso P.map.hom (ModuleCat.of k k)) ≪≫
    normalizedTwistedCubicalChainComplexConstantIso k P.snd

/-- **Relative cubical chains with constant coefficients are ordinary relative cubical chains**:
the relative cubical chain complex of a pair with coefficients in the constant system with fibre
`k` is the relative normalized cubical chain complex over `k`. Both are the cokernel of the
inclusion of the chains of the subspace, identified by
`TauCeti.LocalCoefficientSystem.normalizedTwistedCubicalChainComplexConstantIso`. -/
def twistedCubicalChainComplexConstantIso :
    P.twistedCubicalChainComplex ((constantFunctor P.fst).obj (ModuleCat.of k k)) ≅
      P.cubicalChainComplex k :=
  IsColimit.coconePointsIsoOfNatIso (P.isColimitCokernelCoforkTwistedCubicalChainComplex _)
    (colimit.isColimit _)
    (parallelPair.ext (subspaceConstantCubicalChainComplexIso k P)
      (normalizedTwistedCubicalChainComplexConstantIso k P.fst)
      (by
        rw [subspaceConstantCubicalChainComplexIso, Iso.trans_hom,
          normalizedTwistedCubicalChainComplexCoefficientIso_hom, Category.assoc]
        exact normalizedTwistedCubicalChainComplexConstantIso_hom_naturality (R := k) P.map)
      -- Both composites are with the zero map of the `parallelPair`, hence zero.
      (zero_comp.trans comp_zero.symm))

/-- The identification of relative cubical chains with constant coefficients is compatible with
the quotient maps from the chains of the ambient space. -/
@[reassoc (attr := simp)]
theorem twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexConstantIso_hom :
    P.twistedCubicalChainComplexπ ((constantFunctor P.fst).obj (ModuleCat.of k k)) ≫
        (P.twistedCubicalChainComplexConstantIso k).hom =
      (normalizedTwistedCubicalChainComplexConstantIso k P.fst).hom ≫ cokernel.π _ :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (P.isColimitCokernelCoforkTwistedCubicalChainComplex _) (colimit.isColimit _) _
    WalkingParallelPair.one

/-- The inverse identification of relative cubical chains with constant coefficients is compatible
with the quotient maps from the chains of the ambient space. -/
@[reassoc]
theorem cokernel_π_comp_twistedCubicalChainComplexConstantIso_inv :
    cokernel.π ((normalizedCubicalChainComplex k).map P.map) ≫
        (P.twistedCubicalChainComplexConstantIso k).inv =
      (normalizedTwistedCubicalChainComplexConstantIso k P.fst).inv ≫
        P.twistedCubicalChainComplexπ ((constantFunctor P.fst).obj (ModuleCat.of k k)) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexConstantIso_hom,
    Iso.inv_hom_id_assoc]

/-- **The relative comparisons with and without local coefficients are homotopic** on a constant
system: read through the identifications of relative chains with constant coefficients with
ordinary relative chains, the relative comparison `TopPair.twistedCubicalToSingularRel` with local
coefficients is chain homotopic to the relative comparison `TopPair.cubicalToSingularRel`. The
natural homotopy `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularConstantHomotopy`
descends to the quotient by the chains of the subspace. -/
def twistedCubicalToSingularRelConstantHomotopy :
    _root_.Homotopy ((P.twistedCubicalChainComplexConstantIso k).inv ≫
        P.twistedCubicalToSingularRel ((constantFunctor P.fst).obj (ModuleCat.of k k)) ≫
        (P.twistedChainComplexConstantIso (ModuleCat.of k k)).hom)
      (cubicalToSingularRel k P) :=
  _root_.Homotopy.descCokernel (twistedCubicalToSingularConstantHomotopy k P.fst)
    ((normalizedCubicalChainComplex k).map P.map) (cokernel.π _) (singularRelπ k P)
    (P.cubicalChainComplex_condition_f k)
    (fun n ↦ isColimitOfHasCokernelOfPreservesColimit
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.down ℕ) n) _)
    (fun i j ↦ by
      have h : (singularChains k).map P.map ≫ singularRelπ k P = 0 := by
        rw [singularRelπ_eq]
        exact P.chainComplexMap_comp_singularChainComplexπ _
      rw [← Category.assoc, twistedCubicalToSingularConstantHomotopy_hom_naturality,
        Category.assoc, ← HomologicalComplex.comp_f, h, HomologicalComplex.zero_f, comp_zero])
    (by
      rw [reassoc_of% cokernel_π_comp_twistedCubicalChainComplexConstantIso_inv,
        twistedCubicalChainComplexπ_comp_twistedCubicalToSingularRel_assoc,
        twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom,
        twistedCubicalToSingularConstant_app, Category.assoc, Category.assoc, singularRelπ_eq])
    (π_cubicalToSingularRel k P)

/-- **On a constant system, the relative comparison isomorphism with local coefficients agrees
with the inverse of the relative comparison isomorphism without coefficients**: read through the
identifications of relative cubical and relative singular homology with constant coefficients with
the ordinary ones,
`TopPair.twistedCubicalSingularHomologyIso` agrees with the inverse
`(singularCubicalHomologyIso k P n).inv` of the comparison isomorphism
`TopPair.singularCubicalHomologyIso` from relative singular to relative cubical homology. -/
@[reassoc]
theorem twistedCubicalSingularHomologyIso_constant (n : ℕ) :
    HomologicalComplex.homologyMap (P.twistedCubicalChainComplexConstantIso k).inv n ≫
        (P.twistedCubicalSingularHomologyIso ((constantFunctor P.fst).obj (ModuleCat.of k k))
          n).hom ≫
        (P.twistedHomologyConstantIso (ModuleCat.of k k) n).hom =
      (singularCubicalHomologyIso k P n).inv := by
  rw [singularCubicalHomologyIso_inv, twistedCubicalSingularHomologyIso_hom,
    twistedHomologyConstantIso_hom, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  exact (P.twistedCubicalToSingularRelConstantHomotopy k).homologyMap_eq n

end TopPair
