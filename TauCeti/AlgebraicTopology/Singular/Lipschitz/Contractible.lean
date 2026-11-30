/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.Topology.Homotopy.Affine

/-!
# Lipschitz singular comparison for contractible spaces

A locally Lipschitz contraction supplies a chain-homotopy inverse to the inclusion
of Lipschitz singular chains. The constant map sends every singular simplex to a
Lipschitz simplex. The proof adapts the smooth singular contraction argument in
`Geometry/Manifold/SmoothSingular/Contractible.lean`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Limits
open scoped NNReal

universe u

namespace TauCeti.TopCat

open _root_.TopCat

variable {Y : Type u} [PseudoEMetricSpace Y]

/-- A constant map sends all singular simplices to Lipschitz simplices. -/
def lipschitzSingularSubcomplexConst (X : TopCat.{u}) (y : Y) :
    toSSet.obj X ⟶ (lipschitzSingularSubcomplex Y).toSSet :=
  SSet.Subcomplex.lift (toSSet.map (ofHom (ContinuousMap.const X y))) (by
    rintro n _ ⟨σ, rfl⟩
    rw [mem_lipschitzSingularSubcomplex_iff, toSSetObjEquiv_toSSet_map_app]
    refine TauCeti.Convexity.StdSimplex.lipschitzWeights_iff.2
      ⟨0, TauCeti.Convexity.StdSimplex.lipschitzWithWeights_iff.2 (fun _ _ ↦ ?_)⟩
    simp)

@[reassoc (attr := simp)]
theorem lipschitzSingularSubcomplexConst_comp_ι (X : TopCat.{u}) (y : Y) :
    lipschitzSingularSubcomplexConst X y ≫ (lipschitzSingularSubcomplex Y).ι =
      toSSet.map (ofHom (ContinuousMap.const X y)) :=
  SSet.Subcomplex.lift_ι _ _

/-- On Lipschitz simplices the lift of the constant map agrees with Lipschitz pushforward. -/
@[reassoc (attr := simp)]
theorem ι_comp_lipschitzSingularSubcomplexConst {X : Type u} [PseudoEMetricSpace X] (y : Y) :
    (lipschitzSingularSubcomplex X).ι ≫ lipschitzSingularSubcomplexConst (of X) y =
      (LipschitzWith.const (α := X) y).lipschitzSingularSubcomplexMap := by
  rw [← cancel_mono (lipschitzSingularSubcomplex Y).ι, Category.assoc,
    lipschitzSingularSubcomplexConst_comp_ι, LipschitzWith.lipschitzSingularSubcomplexMap_ι]
  rfl

/-- A locally Lipschitz contraction makes the inclusion of integral Lipschitz chains
a chain homotopy equivalence, with inverse induced by the constant map. -/
def lipschitzSingularChainHomotopyEquivOfContraction {X : Type u} [PseudoEMetricSpace X]
    (x : X) (H : Homotopy (𝟙 (of X)) (ofHom (ContinuousMap.const X x))) (hH : LocallyLipschitz H) :
    _root_.HomotopyEquiv (lipschitzSingularChainComplex X)
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (of X)) where
  hom := lipschitzSingularChainInclusion X
  inv := SSet.chainComplexMap (lipschitzSingularSubcomplexConst (of X) x)
    (ModuleCat.of ℤ (ULift.{u} ℤ))
  homotopyHomInvId := by
    rw [lipschitzSingularChainInclusion_def]
    let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))
    -- Both maps in the composite come from the same simplicial chain functor.
    change _root_.Homotopy (F.map (lipschitzSingularSubcomplex X).ι ≫
      F.map (lipschitzSingularSubcomplexConst (of X) x)) _
    rw [← F.map_comp, ι_comp_lipschitzSingularSubcomplexConst]
    change _root_.Homotopy (SSet.chainComplexMap
      (LipschitzWith.const (α := X) x).lipschitzSingularSubcomplexMap _) _
    rw [← (LipschitzWith.const (α := X) x).lipschitzSingularChainMap_def,
      ← lipschitzSingularChainMap_id]
    exact (H.lipschitzSingularChainHomotopyOfLocallyLipschitz
      (hf₀ := LipschitzWith.id) (hf₁ := LipschitzWith.const x) hH).symm
  homotopyInvHomId := by
    rw [lipschitzSingularChainInclusion_def]
    let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))
    -- Both maps in the composite come from the same simplicial chain functor.
    change _root_.Homotopy (F.map (lipschitzSingularSubcomplexConst (of X) x) ≫
      F.map (lipschitzSingularSubcomplex X).ι) (𝟙 (F.obj (toSSet.obj (of X))))
    rw [← F.map_comp, lipschitzSingularSubcomplexConst_comp_ι]
    refine (H.toSSet.chainComplexMap (ModuleCat.of ℤ (ULift.{u} ℤ))).symm.trans
      (_root_.Homotopy.ofEq ?_)
    change F.map (toSSet.map (𝟙 (of X))) = _
    rw [toSSet.map_id, F.map_id]

/-- The inclusion of Lipschitz into ordinary singular chains is a quasi-isomorphism
on a space with a locally Lipschitz contraction. -/
theorem quasiIso_lipschitzSingularChainInclusion_of_contraction
    {X : Type u} [PseudoEMetricSpace X] (x : X)
    (H : Homotopy (𝟙 (of X)) (ofHom (ContinuousMap.const X x))) (hH : LocallyLipschitz H) :
    QuasiIso (lipschitzSingularChainInclusion X) :=
  (lipschitzSingularChainHomotopyEquivOfContraction x H hH).quasiIso_hom

/-- A nonempty convex subset of a real normed space has the same Lipschitz and ordinary
singular homology. -/
theorem quasiIso_lipschitzSingularChainInclusion_of_convex {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (x : s) :
    QuasiIso (lipschitzSingularChainInclusion s) :=
  quasiIso_lipschitzSingularChainInclusion_of_contraction x
    (ContinuousMap.Homotopy.affineOfConvex hs (.id s) (.const s x))
    (ContinuousMap.Homotopy.locallyLipschitz_affineOfConvex hs
      LipschitzWith.id.locallyLipschitz (LipschitzWith.const x).locallyLipschitz)

/-- The Lipschitz and ordinary singular chain complexes of an empty space both vanish. -/
theorem quasiIso_lipschitzSingularChainInclusion_of_isEmpty {X : Type u}
    [PseudoEMetricSpace X] [IsEmpty X] : QuasiIso (lipschitzSingularChainInclusion X) := by
  rw [lipschitzSingularChainInclusion_def]
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  let f := SSet.chainComplexMap (lipschitzSingularSubcomplex X).ι R
  have : IsIso f := (SSet.isZero_chainComplex (lipschitzSingularSubcomplex X).toSSet R).isIso
    (SSet.isZero_chainComplex (toSSet.obj (of X)) R) f
  change QuasiIso f
  infer_instance

end TauCeti.TopCat
