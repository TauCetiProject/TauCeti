/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic

/-!
# Naturality of smooth singular chain maps and subsingleton comparison

Passing `TauCeti.smoothSingularSubcomplexMap_ι` through `SSet.chainComplexFunctor` shows that
pushing smooth singular chains forward along a smooth map and then including into continuous
singular chains agrees with including first and then pushing forward
(`TauCeti.chainComplexMap_smoothSingularSubcomplexMap_ι`).

On a subsingleton manifold, the inclusion of smooth singular simplices is an isomorphism, so the
induced map of chain complexes is an isomorphism, hence a chain homotopy equivalence
(`TauCeti.smoothSingularChainHomotopyEquivOfSubsingleton`) for any preadditive coefficient
category with coproducts and a quasi-isomorphism
(`TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_subsingleton`) when
`[CategoryWithHomology C]` holds.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type u} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C]

/-- Pushing smooth singular chains forward along a smooth map `f : M → N₁` and then including
them into continuous singular chains is the same as including first and then pushing forward
along `f`. -/
@[reassoc]
theorem chainComplexMap_smoothSingularSubcomplexMap_ι {f : M → N₁} (hf : ContMDiff I J₁ ∞ f)
    (R : C) :
    SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplex J₁ N₁).ι R =
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) R := by
  rw [← Functor.map_comp, ← Functor.map_comp, smoothSingularSubcomplexMap_ι hf]

/-- On a subsingleton charted space, the inclusion of smooth singular chains into singular chains
is a quasi-isomorphism. -/
instance quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_subsingleton [Subsingleton M]
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    [CategoryWithHomology C] (R : C) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) :=
  inferInstance

/-- On a subsingleton manifold `M`, the inclusion of smooth singular chains into continuous
singular chains is an isomorphism of chain complexes, hence a chain homotopy equivalence. -/
def smoothSingularChainHomotopyEquivOfSubsingleton [Subsingleton M] (R : C) :
    HomotopyEquiv ((smoothSingularSubcomplex I M : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) :=
  HomotopyEquiv.ofIso (((SSet.chainComplexFunctor C).obj R).mapIso
    (asIso (smoothSingularSubcomplex I M).ι))

/-- The forward map of `smoothSingularChainHomotopyEquivOfSubsingleton` is the inclusion of smooth
singular chains into continuous singular chains on `M`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfSubsingleton_hom [Subsingleton M] (R : C) :
    (smoothSingularChainHomotopyEquivOfSubsingleton (I := I) (M := M) R).hom =
      SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R := by
  simp [smoothSingularChainHomotopyEquivOfSubsingleton, HomotopyEquiv.ofIso]

/-- The inverse map of `smoothSingularChainHomotopyEquivOfSubsingleton` is the chain map induced by
`inv (smoothSingularSubcomplex I M).ι`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivOfSubsingleton_inv [Subsingleton M] (R : C) :
    (smoothSingularChainHomotopyEquivOfSubsingleton (I := I) (M := M) R).inv =
      SSet.chainComplexMap (inv (smoothSingularSubcomplex I M).ι) R := by
  simp [smoothSingularChainHomotopyEquivOfSubsingleton, HomotopyEquiv.ofIso]

end TauCeti
