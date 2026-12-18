/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Corners
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.System
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Boundary.Collar.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Atlas
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# The orientation local system along the boundary

Let `M` be a Hausdorff manifold with boundary modelled on the half-space `𝓡∂ (n + 1)`, so that its
boundary `∂M` is an `n`-manifold (`TauCeti.boundaryChartedSpace`), and let
`c : ∂M × [0, 1) → M` be a collar of the boundary (`TauCeti.IsCollar`). This file identifies the
orientation local system `or_∂M` of the boundary, the integral local homology system of `∂M` in
degree `n`, with the restriction to `∂M` of the orientation local system `or_M` of `M`
(`ModelWithCorners.orientationLocalSystem`), the half-space orientation local system defined
through the interior:

`or_∂M ≅ (or_M)|_∂M` (`TauCeti.IsCollar.orientationLocalSystemBoundaryIso`).

No orientation of `M` or of `∂M` is chosen, so this applies to non-orientable manifolds. The
isomorphism holds in every degree `k`, between the local homology system of `∂M` in degree `k` and
the restriction of the local homology system of the interior, transported to `M`, in degree
`k + 1`; both vanish unless `k = n`.

At a boundary point `y`, the isomorphism sends a local class `a ∈ H_k(∂M, ∂M ∖ {y})` to the cross
product `[−∂r] × a` with the class of the normal interval oriented *outward*, towards the boundary,
read in the product chart `ℝ × ∂M → M°`, `(s, y) ↦ c (y, Real.sigmoid s)`, of the collar
(`TauCeti.IsCollar.productChart`, in `TauCeti.Geometry.Manifold.Boundary.Collar.Product`); then it
transports the result to `y` along the collar ray `t ↦ c (y, (1 - t) / 2)`
(`TauCeti.IsCollar.collarRay`,
`TauCeti.IsCollar.orientationLocalSystemBoundaryIso_hom_app_apply`). The outward interval class
comes first, followed by the boundary class: this is the outward-normal-first convention for
boundary orientations. Since the depth increases with the normal coordinate `s`, the class of the
outward normal in `H_1(ℝ, ℝ ∖ {0})` (`TauCeti.IsCollar.outwardNormalClass`) is the class of a path
crossing `0` from right to left, which is the local orientation selected by the identity chart and
the orientation of `ℝ` in which `1` is positive
(`TauCeti.IsCollar.coe_outwardNormalClass_eq_pathPairHom`).

## Main definitions

* `TauCeti.IsCollar.outwardNormalClass`: the outward normal class `[−∂r] ∈ H_1(ℝ, ℝ ∖ {0})`.
* `TauCeti.IsCollar.orientationLocalSystemBoundaryIso`: the isomorphism `or_∂M ≅ (or_M)|_∂M`.

## Main results

* `TauCeti.IsCollar.orientationLocalSystemBoundaryIso_hom_app_apply`: the isomorphism at a
  boundary point is the cross product with the outward normal class, read in the product chart and
  followed by transport along the collar ray.

## Implementation notes

The cross product is the slice cross product of local homology systems
(`TauCeti.localHomologySystemSliceCrossIso`), which is natural in the boundary point, so the
isomorphism is natural without any choice of charts along the boundary. The product `ℝ × ∂M` is
modelled on `ℝ × ℝⁿ`, while the interior of `M` is modelled on `ℝⁿ⁺¹`; the local homology system
does not depend on the atlas (`TauCeti.localHomologySystem_eq_localHomologySystem`), so the product
is compared with the interior through the atlas `ChartedSpace.ofFinrankEq` modelled on `ℝⁿ⁺¹`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (orientations and
  the collar of the boundary) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory Set Module Topology TauCeti FundamentalGroupoidFunctor

open scoped Manifold

namespace TauCeti

namespace IsCollar

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {c : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 → M}

/-- **The outward normal class** `[−∂r] ∈ H_1(ℝ, ℝ ∖ {0})` of the product chart of a collar: the
local orientation of `ℝ` at `0` of the identity chart, for the orientation in which `1` is
positive. Since the depth increases with the normal coordinate, it is the class of a path crossing
`0` from right to left, towards the boundary
(`TauCeti.IsCollar.coe_outwardNormalClass_eq_pathPairHom`). -/
def outwardNormalClass : LocalOrientation ℝ 0 1 :=
  (OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
    (OpenPartialHomeomorph.mem_refl_source 0) (Module.Basis.singleton (Fin 1) ℝ).orientation
    (by simp)

/-- The outward normal class is the class in `H_1(ℝ, ℝ ∖ {0})` of any path `γ` with
`γ 1 < 0 < γ 0`, crossing `0` from right to left, towards the boundary. -/
theorem coe_outwardNormalClass_eq_pathPairHom (γ : C(unitInterval, ℝ)) (h₀ : 0 < γ 0)
    (h₁ : γ 1 < 0) :
    (outwardNormalClass : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({0} : Set ℝ) 1) =
      (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {0}ᶜ) γ (mem_compl_singleton_iff.2 h₀.ne')
          (mem_compl_singleton_iff.2 h₁.ne)) _ 1).hom (ULift.up 1) :=
  coe_localOrientationOfOrientedChart_refl_eq_pathPairHom γ h₀ h₁

/-- The product atlas of `ℝ × ∂M`, modelled on `ℝ × ℝⁿ`. -/
private abbrev productAtlas :
    ChartedSpace (ℝ × EuclideanSpace ℝ (Fin n)) (ℝ × (𝓡∂ (n + 1)).boundary M) :=
  prodChartedSpace ℝ ℝ (EuclideanSpace ℝ (Fin n)) _

attribute [local instance] productAtlas

variable (hc : IsCollar (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) c) [T2Space M]
include hc

/-- The product chart compares the local homology system of `ℝ × ∂M` in degree `1 + k` with the
restriction of the local homology system of the interior in degree `k + 1`. -/
private def cylinderIso (k : ℕ) :
    localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ℝ × (𝓡∂ (n + 1)).boundary M) (ℝ × EuclideanSpace ℝ (Fin n)) (1 + k) ≅
      FundamentalGroupoid.map hc.productChart ⋙
        localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
          ((𝓡∂ (n + 1)).interior M) (EuclideanSpace ℝ (Fin (n + 1))) (k + 1) :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (ℝ × (𝓡∂ (n + 1)).boundary M) :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := ℝ × EuclideanSpace ℝ (Fin n)) _
      (by simp [add_comm])
  eqToIso (by
      rw [Nat.add_comm 1 k]
      exact localHomologySystem_eq_localHomologySystem _ _ _ _) ≪≫
    localHomologySystemIsoOfIsLocalHomeomorph _ _ hc.isOpenEmbedding_productChart.isLocalHomeomorph
      (k + 1)

private lemma cylinderIso_hom_app (k : ℕ) (y : FundamentalGroupoid (ℝ × (𝓡∂ (n + 1)).boundary M)) :
    (cylinderIso hc k).hom.app y =
      eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
          {y.as}) (Nat.add_comm 1 k)) ≫
        (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ))
          hc.isOpenEmbedding_productChart.isLocalHomeomorph y.as (k + 1)).hom := by
  simp only [cylinderIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    localHomologySystemIsoOfIsLocalHomeomorph_hom_app]
  -- The fibre of `localHomologySystem` at `y` is `localHomology {y.as}` by definition, so both
  -- `eqToHom`s go between the same objects and agree by proof irrelevance.
  rfl

/-- Along the slice `y ↦ (0, y)` of the product chart, the restriction of the orientation local
system of `M` is its restriction to the boundary, by transport along the collar rays. -/
private def rayIso (k : ℕ) :
    FundamentalGroupoid.map
        ((ContinuousMap.const ((𝓡∂ (n + 1)).boundary M) (0 : ℝ)).prodMk (ContinuousMap.id _)) ⋙
      FundamentalGroupoid.map hc.productChart ⋙
        ((𝓡∂ (n + 1)).interiorFundamentalGroupoidEquivalence M).functor ⋙
          (𝓡∂ (n + 1)).orientationLocalSystem M (k + 1) ≅
      (LocalCoefficientSystem.pullback (X := TopCat.of ((𝓡∂ (n + 1)).boundary M))
        (Y := TopCat.of M) (ContinuousMap.subtypeVal _)).obj
        ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)) :=
  eqToIso (by
      rw [ModelWithCorners.interiorFundamentalGroupoidEquivalence_functor,
        FundamentalGroupoid.map_comp, FundamentalGroupoid.map_comp]
      -- The two sides differ only in the bracketing of `⋙`, which is associative by definition.
      rfl) ≪≫
    Functor.isoWhiskerRight (asIso (homotopicMapsNatIso hc.rayHomotopy)) _

private lemma rayIso_hom_app (k : ℕ) (y : FundamentalGroupoid ((𝓡∂ (n + 1)).boundary M)) :
    (rayIso hc k).hom.app y =
      eqToHom (congrArg ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).obj
          ((𝓡∂ (n + 1)).interiorFundamentalGroupoidEquivalence_functor_obj_mk
            (hc.productChart ((0 : ℝ), y.as)))) ≫
        ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).map
          (Path.Homotopic.Quotient.mk (hc.collarRay y.as) :
            FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk (y.as : M)) := by
  rw [rayIso]
  -- `erw`: the isomorphism lives in the category of local coefficient systems, which is the functor
  -- category only up to unfolding `LocalCoefficientSystem`.
  erw [Iso.trans_hom, NatTrans.comp_app]
  simp only [eqToIso.hom, eqToHom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    asIso_hom, homotopicMapsNatIso_app, hc.evalAt_rayHomotopy]
  -- `⟦p⟧` is `Path.Homotopic.Quotient.mk p` by definition; Mathlib states this simp normal form
  -- only for `Quotient.mk'` and `Quotient.mk''`.
  rfl

/-- **The orientation local system along the boundary.** For a collar `c` of the boundary of a
Hausdorff manifold `M` modelled on `𝓡∂ (n + 1)`, the local homology system of the boundary in degree
`k` is isomorphic to the restriction to `∂M` of the orientation local system of `M` in degree
`k + 1`, the local homology system of the interior transported to `M`. For `k = n` this is the
isomorphism `or_∂M ≅ (or_M)|_∂M` of orientation local systems. At a boundary point it is the cross
product with the outward normal class followed by transport along the collar ray
(`TauCeti.IsCollar.orientationLocalSystemBoundaryIso_hom_app_apply`). -/
def orientationLocalSystemBoundaryIso (k : ℕ) :
    localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((𝓡∂ (n + 1)).boundary M) (EuclideanSpace ℝ (Fin n)) k ≅
      (LocalCoefficientSystem.pullback (X := TopCat.of ((𝓡∂ (n + 1)).boundary M))
        (Y := TopCat.of M) (ContinuousMap.subtypeVal _)).obj
        ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)) :=
  localHomologySystemSliceCrossIso (E := ℝ) (0 : ℝ) (by simp) outwardNormalClass.property k ≪≫
    Functor.isoWhiskerLeft _ (cylinderIso hc k) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      ((𝓡∂ (n + 1)).orientationLocalSystemInteriorIso M (k + 1)).symm) ≪≫ rayIso hc k

/-- **The isomorphism `or_∂M ≅ (or_M)|_∂M` at a boundary point.** At a boundary point `y`, the
isomorphism sends a local class `a ∈ H_k(∂M, ∂M ∖ {y})` to the local cross product
`[−∂r] × a ∈ H_{1 + k}(ℝ × ∂M, ℝ × ∂M ∖ {(0, y)})` with the outward normal class
`[−∂r] ∈ H_1(ℝ, ℝ ∖ {0})` (`TauCeti.IsCollar.outwardNormalClass`); reads it in the interior
through the open embedding of the product chart; and transports it in the orientation local
system of `M` along the collar ray from `c (y, 1 / 2)` down to `y`. -/
theorem orientationLocalSystemBoundaryIso_hom_app_apply (k : ℕ)
    (y : FundamentalGroupoid ((𝓡∂ (n + 1)).boundary M))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {y.as} k) :
    (hc.orientationLocalSystemBoundaryIso k).hom.app y a =
      ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).map
        (Path.Homotopic.Quotient.mk (hc.collarRay y.as) :
          FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk (y.as : M))
        (eqToHom (congrArg ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).obj
            ((𝓡∂ (n + 1)).interiorFundamentalGroupoidEquivalence_functor_obj_mk
              (hc.productChart ((0 : ℝ), y.as))))
          (((𝓡∂ (n + 1)).orientationLocalSystemInteriorIso M (k + 1)).inv.app
            (FundamentalGroupoid.mk (hc.productChart ((0 : ℝ), y.as)))
            ((localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ))
              hc.isOpenEmbedding_productChart.isLocalHomeomorph ((0 : ℝ), y.as) (k + 1)).hom
              (eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ)
                  (ModuleCat.of ℤ (ULift.{0} ℤ)) {((0 : ℝ), y.as)}) (Nat.add_comm 1 k))
                (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
                  singleton_prod_singleton.ge (1 + k)
                  (localHomologyCross {(0 : ℝ)} {y.as} 1 k
                    (outwardNormalClass.val ⊗ₜ a))))))) := by
  -- The first step is the slice cross product, and the others are the components of the
  -- remaining isomorphisms.
  have h := localHomologySystemSliceCross_app_apply (E := ℝ) (F := EuclideanSpace ℝ (Fin n))
    (0 : ℝ) outwardNormalClass.val k y a
  -- `erw`: the fibre of the local homology system at `y` is the local homology at `y.as` only up to
  -- unfolding `localHomologySystem_obj`.
  erw [← h]
  simp only [orientationLocalSystemBoundaryIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
    localHomologySystemSliceCrossIso_hom, cylinderIso_hom_app, rayIso_hom_app]
  -- What remains holds by definition: a composite of `ModuleCat` maps applied to an element is the
  -- nested application (`ModuleCat.comp_apply`, which cannot rewrite here because the intermediate
  -- fibres of the local systems are only definitionally local homology groups), and
  -- `((FundamentalGroupoid.map f).obj y).as` is `f y.as`.
  rfl

end IsCollar

end TauCeti
