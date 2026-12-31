/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Homotopy
public import TauCeti.Topology.Homotopy.Affine
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# Lipschitz singular comparison for contractible spaces

A locally Lipschitz contraction supplies a chain-homotopy inverse to the inclusion
of Lipschitz singular chains. The constant map sends every singular simplex to a
Lipschitz simplex. The proof adapts the smooth singular contraction argument in
`Geometry/Manifold/SmoothSingular/Contractible.lean`.

A convex subset of a normed space is contracted by the straight-line homotopy. More generally, a
locally Lipschitz retract of a convex set inherits a locally Lipschitz contraction, so that the
comparison holds on the domain of any locally bi-Lipschitz chart onto a convex set. The
coefficients are arbitrary.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Limits
open scoped NNReal

universe u v w

namespace TopCat

open TauCeti.TopCat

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

end TopCat

namespace TauCeti.TopCat

open _root_.TopCat

variable {Y : Type u} [PseudoEMetricSpace Y]

/-- On Lipschitz simplices the lift of the constant map agrees with Lipschitz pushforward. -/
@[reassoc (attr := simp)]
theorem ι_comp_lipschitzSingularSubcomplexConst {X : Type u} [PseudoEMetricSpace X] (y : Y) :
    (lipschitzSingularSubcomplex X).ι ≫ lipschitzSingularSubcomplexConst (of X) y =
      (LipschitzWith.const (X := X) y).lipschitzSingularSubcomplexMap := by
  rw [← cancel_mono (lipschitzSingularSubcomplex Y).ι, Category.assoc,
    lipschitzSingularSubcomplexConst_comp_ι, LipschitzWith.lipschitzSingularSubcomplexMap_ι]
  rfl

section Contraction

variable {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
  {X : Type u} [PseudoEMetricSpace X]

/-- A locally Lipschitz contraction makes the inclusion of Lipschitz chains into singular chains,
with coefficients in `R`, a chain homotopy equivalence, with inverse induced by the constant map. -/
def lipschitzSingularChainHomotopyEquivOfContraction
    (x : X) (H : Homotopy (𝟙 (of X)) (ofHom (ContinuousMap.const X x))) (hH : LocallyLipschitz H) :
    _root_.HomotopyEquiv ((lipschitzSingularSubcomplex X : SSet).chainComplex R)
      ((toSSet.obj (of X)).chainComplex R) where
  hom := SSet.chainComplexMap (lipschitzSingularSubcomplex X).ι R
  inv := SSet.chainComplexMap (lipschitzSingularSubcomplexConst (of X) x) R
  homotopyHomInvId := by
    let hc := LipschitzWith.const (X := X) x
    have hcomp : SSet.chainComplexMap hc.lipschitzSingularSubcomplexMap R =
        SSet.chainComplexMap (lipschitzSingularSubcomplex X).ι R ≫
          SSet.chainComplexMap (lipschitzSingularSubcomplexConst (of X) x) R := by
      rw [← Functor.map_comp, ι_comp_lipschitzSingularSubcomplexConst]
    have hid : SSet.chainComplexMap
        (LipschitzWith.id (X := X)).lipschitzSingularSubcomplexMap R = 𝟙 _ := by
      simp [SSet.chainComplexMap]
    exact (_root_.Homotopy.ofEq hcomp.symm).trans
      (((H.lipschitzSingularSubcomplexHomotopyOfLocallyLipschitz
        (hf₀ := LipschitzWith.id) (hf₁ := hc) hH).chainComplexMap R).symm.trans
        (_root_.Homotopy.ofEq hid))
  homotopyInvHomId := by
    have hcomp : SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.const X x))) R =
        SSet.chainComplexMap (lipschitzSingularSubcomplexConst (of X) x) R ≫
          SSet.chainComplexMap (lipschitzSingularSubcomplex X).ι R := by
      rw [← Functor.map_comp, lipschitzSingularSubcomplexConst_comp_ι]
    have hid : SSet.chainComplexMap (toSSet.map (𝟙 (of X))) R = 𝟙 _ := by
      simp [SSet.chainComplexMap]
    exact (_root_.Homotopy.ofEq hcomp.symm).trans
      ((H.toSSet.chainComplexMap R).symm.trans (_root_.Homotopy.ofEq hid))

/-- The forward map of the contraction equivalence is the inclusion of Lipschitz chains. -/
@[simp]
theorem lipschitzSingularChainHomotopyEquivOfContraction_hom
    (x : X) (H : Homotopy (𝟙 (of X)) (ofHom (ContinuousMap.const X x))) (hH : LocallyLipschitz H) :
    (lipschitzSingularChainHomotopyEquivOfContraction R x H hH).hom =
      SSet.chainComplexMap (lipschitzSingularSubcomplex X).ι R := (rfl)

/-- The inverse of the contraction equivalence sends each simplex to the constant simplex. -/
@[simp]
theorem lipschitzSingularChainHomotopyEquivOfContraction_inv
    (x : X) (H : Homotopy (𝟙 (of X)) (ofHom (ContinuousMap.const X x))) (hH : LocallyLipschitz H) :
    (lipschitzSingularChainHomotopyEquivOfContraction R x H hH).inv =
      SSet.chainComplexMap (lipschitzSingularSubcomplexConst (of X) x) R := (rfl)

variable [CategoryWithHomology C]

/-- The inclusion of Lipschitz into ordinary singular chains is a quasi-isomorphism
on a space with a locally Lipschitz contraction. -/
theorem quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_of_contraction (x : X)
    (H : Homotopy (𝟙 (of X)) (ofHom (ContinuousMap.const X x))) (hH : LocallyLipschitz H) :
    QuasiIso (SSet.chainComplexMap (lipschitzSingularSubcomplex X).ι R) :=
  (lipschitzSingularChainHomotopyEquivOfContraction R x H hH).quasiIso_hom

/-- The inclusion of Lipschitz into ordinary singular chains is a quasi-isomorphism on a space `X`
which is a locally Lipschitz retract of a convex set, that is, has locally Lipschitz maps `f` to
the convex set and `g` back with `g ∘ f = id`. This covers a space with a locally bi-Lipschitz
chart onto a convex set. -/
theorem quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_of_convex_of_leftInverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s)
    {f : X → s} {g : s → X} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hgf : Function.LeftInverse g f) :
    QuasiIso (SSet.chainComplexMap (lipschitzSingularSubcomplex X).ι R) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · have : IsEmpty (of X) := hX
    exact quasiIso_chainComplexMap_ι_of_isEmpty R _
  · -- The straight-line contraction of the convex set to `f x`, carried to `X` by `f` and `g`.
    let F : C(X, s) := ⟨f, hf.continuous⟩
    let G : C(s, X) := ⟨g, hg.continuous⟩
    let L := ContinuousMap.Homotopy.affineOfConvex hs F (.const X (f x))
    have hL : LocallyLipschitz L := ContinuousMap.Homotopy.locallyLipschitz_affineOfConvex hs hf
      (LipschitzWith.const (f x)).locallyLipschitz
    let K : Homotopy (𝟙 (of X)) (ofHom (ContinuousMap.const X x)) :=
      ((ContinuousMap.Homotopy.refl G).comp L).cast
        (ContinuousMap.ext fun y ↦ hgf y) (ContinuousMap.ext fun _ ↦ hgf x)
    have hK : ⇑K = g ∘ L := by
      ext
      simp [K, G]
    exact quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_of_contraction R x K
      (hK ▸ hg.comp hL)

/-- A convex subset of a real normed space has the same Lipschitz and ordinary singular
homology. -/
theorem quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_of_convex {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) :
    QuasiIso (SSet.chainComplexMap (lipschitzSingularSubcomplex s).ι R) :=
  quasiIso_chainComplexMap_lipschitzSingularSubcomplex_ι_of_convex_of_leftInverse R hs
    LocallyLipschitz.id LocallyLipschitz.id fun _ ↦ rfl

end Contraction

end TauCeti.TopCat
