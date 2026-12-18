/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Corners
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.System
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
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
(`TauCeti.IsCollar.productChart`); then it transports the result to `y` along the collar ray
`t ↦ c (y, (1 - t) / 2)` (`TauCeti.IsCollar.collarRay`,
`TauCeti.IsCollar.orientationLocalSystemBoundaryIso_hom_app_apply`). The outward interval class
comes first, followed by the boundary class: this is the outward-normal-first convention for
boundary orientations. Since the depth increases with the normal coordinate `s`, the class of the
outward normal in `H_1(ℝ, ℝ ∖ {0})` is the class of a path crossing `0` from right to left, which
is the local orientation selected by the identity chart and the orientation of `ℝ` in which `1` is
positive (`TauCeti.coe_localOrientationOfOrientedChart_refl_eq_pathPairHom`).

## Main definitions

* `TauCeti.IsCollar.productChart`: the open embedding `ℝ × ∂M → M°` of the interior part of a
  collar.
* `TauCeti.IsCollar.collarRay`: the path along the collar from the product chart down to a boundary
  point.
* `TauCeti.IsCollar.orientationLocalSystemBoundaryIso`: the isomorphism `or_∂M ≅ (or_M)|_∂M`.

## Main results

* `TauCeti.IsCollar.apply_mem_interior_iff`: a collar of the boundary meets the interior exactly at
  positive depth.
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

section Interior

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : I.boundary M × Ico (0 : ℝ) 1 → M}

/-- **A collar of the boundary meets the interior exactly at positive depth.** For a collar
`c : ∂M × [0, 1) → M` of the inclusion of the boundary, `c (y, t)` is an interior point of `M`
exactly when `t ≠ 0`: at depth `0` it is the boundary point `y`, and by injectivity no point of
positive depth is a boundary point. -/
theorem apply_mem_interior_iff (hc : IsCollar (Subtype.val : I.boundary M → M) c)
    (p : I.boundary M × Ico (0 : ℝ) 1) : c p ∈ I.interior M ↔ (p.2 : ℝ) ≠ 0 := by
  rw [← I.compl_boundary, mem_compl_iff, Ne, ← hc.apply_mem_range_iff, Subtype.range_val]

end Interior

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {c : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 → M}

/-- The class of the outward normal interval in the product chart: the local orientation of `ℝ`
at `0` of the identity chart, for the orientation in which `1` is positive. Since the depth
increases with the normal coordinate, it is the class of a path crossing `0` from right to left,
towards the boundary. -/
private def outwardNormal : LocalOrientation ℝ 0 1 :=
  (OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
    (OpenPartialHomeomorph.mem_refl_source 0) (Module.Basis.singleton (Fin 1) ℝ).orientation
    (by simp)

/-- The depth `Real.sigmoid s ∈ (0, 1)` of the normal coordinate `s` of the product chart. -/
private def depth (s : ℝ) : Ico (0 : ℝ) 1 :=
  ⟨Real.sigmoid s, (Real.sigmoid_pos s).le, Real.sigmoid_lt_one s⟩

private lemma isOpenEmbedding_depth : IsOpenEmbedding depth := by
  have hg : IsOpenEmbedding Real.sigmoid :=
    continuous_sigmoid.isOpenEmbedding_of_injective (E := ℝ) (F := ℝ) Real.sigmoid_injective rfl
  refine ⟨hg.isEmbedding.codRestrict (Ico 0 1) fun s ↦ (depth s).property, ?_⟩
  have : range depth = Subtype.val ⁻¹' range Real.sigmoid := by
    ext ⟨t, ht⟩
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, congrArg Subtype.val hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, Subtype.ext hs⟩⟩
  exact this ▸ hg.isOpen_range.preimage continuous_subtypeVal

/-- The depth `(1 - τ) / 2` at time `τ` of the collar ray, from the depth `Real.sigmoid 0 = 1 / 2`
of the slice of the product chart down to the boundary. -/
private def rayDepth (τ : unitInterval) : Ico (0 : ℝ) 1 :=
  ⟨(1 - τ) * 2⁻¹, by
    have h₀ := τ.property
    constructor <;> linarith [h₀.1, h₀.2]⟩

private lemma continuous_rayDepth : Continuous rayDepth :=
  (by fun_prop : Continuous fun τ : unitInterval ↦ (1 - (τ : ℝ)) * 2⁻¹).subtype_mk _

/-- The product atlas of `ℝ × ∂M`, modelled on `ℝ × ℝⁿ`. -/
private abbrev productAtlas :
    ChartedSpace (ℝ × EuclideanSpace ℝ (Fin n)) (ℝ × (𝓡∂ (n + 1)).boundary M) :=
  prodChartedSpace ℝ ℝ (EuclideanSpace ℝ (Fin n)) _

attribute [local instance] productAtlas

variable (hc : IsCollar (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) c)
include hc

/-- **The product chart of a collar.** The interior part of a collar `c` of the boundary, read as
the open embedding `ℝ × ∂M → M°`, `(s, y) ↦ c (y, Real.sigmoid s)`, whose normal coordinate `s`
increases with the depth. -/
def productChart : C(ℝ × (𝓡∂ (n + 1)).boundary M, (𝓡∂ (n + 1)).interior M) where
  toFun p := ⟨c (p.2, depth p.1), (hc.apply_mem_interior_iff _).2 (Real.sigmoid_pos p.1).ne'⟩
  continuous_toFun := (hc.isOpenEmbedding.continuous.comp
    (continuous_snd.prodMk (isOpenEmbedding_depth.continuous.comp continuous_fst))).subtype_mk _

/-- The product chart sends `(s, y)` to the point `c (y, Real.sigmoid s)` of the collar. -/
@[simp]
theorem coe_productChart_apply (p : ℝ × (𝓡∂ (n + 1)).boundary M) :
    (hc.productChart p : M) =
      c (p.2, ⟨Real.sigmoid p.1, (Real.sigmoid_pos p.1).le, Real.sigmoid_lt_one p.1⟩) :=
  (rfl)

/-- The product chart of a collar is an open embedding. -/
theorem isOpenEmbedding_productChart : IsOpenEmbedding hc.productChart := by
  refine (IsOpenEmbedding.of_comp_iff _
    ((𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal).1 ?_
  exact hc.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap isOpenEmbedding_depth).comp
    (Homeomorph.prodComm ℝ _).isOpenEmbedding)

/-- The homotopy `(τ, y) ↦ c (y, (1 - τ) / 2)` from the slice `y ↦ c (y, 1 / 2)` of the product
chart at normal coordinate `0` to the inclusion of the boundary. -/
private def rayHomotopy : ContinuousMap.Homotopy
    ((ContinuousMap.subtypeVal _).comp (hc.productChart.comp
      ((ContinuousMap.const ((𝓡∂ (n + 1)).boundary M) (0 : ℝ)).prodMk (ContinuousMap.id _))))
    (ContinuousMap.subtypeVal ((𝓡∂ (n + 1)).boundary M)) where
  toFun q := c (q.2, rayDepth q.1)
  continuous_toFun := hc.isOpenEmbedding.continuous.comp
    (continuous_snd.prodMk (continuous_rayDepth.comp continuous_fst))
  map_zero_left y := congrArg (fun t ↦ c (y, t)) (Subtype.ext (by simp [rayDepth, depth]))
  map_one_left y := (congrArg (fun t ↦ c (y, t)) (Subtype.ext (by simp [rayDepth]))).trans
    (hc.apply_zero y)

/-- **The collar ray.** The path `t ↦ c (y, (1 - t) / 2)` along the collar from the point of the
product chart over a boundary point `y` at normal coordinate `0` down to `y`. -/
def collarRay (y : (𝓡∂ (n + 1)).boundary M) : Path (hc.productChart ((0 : ℝ), y) : M) y :=
  hc.rayHomotopy.evalAt y

/-- At time `t` the collar ray over `y` is at the point `c (y, (1 - t) / 2)` of the collar. -/
@[simp]
theorem collarRay_apply (y : (𝓡∂ (n + 1)).boundary M) (t : unitInterval) :
    hc.collarRay y t =
      c (y, ⟨(1 - t) * 2⁻¹, by constructor <;> linarith [t.property.1, t.property.2]⟩) :=
  (rfl)

variable [T2Space M]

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
      rfl) ≪≫
    Functor.isoWhiskerRight (asIso (homotopicMapsNatIso hc.rayHomotopy)) _

private lemma rayIso_hom_app (k : ℕ) (y : FundamentalGroupoid ((𝓡∂ (n + 1)).boundary M)) :
    (rayIso hc k).hom.app y =
      eqToHom (congrArg ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).obj
          (by rw [ModelWithCorners.interiorFundamentalGroupoidEquivalence_functor]; rfl :
            ((𝓡∂ (n + 1)).interiorFundamentalGroupoidEquivalence M).functor.obj
                (FundamentalGroupoid.mk (hc.productChart ((0 : ℝ), y.as))) =
              FundamentalGroupoid.mk (hc.productChart ((0 : ℝ), y.as) : M))) ≫
        ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).map
          (Path.Homotopic.Quotient.mk (hc.collarRay y.as) :
            FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk (y.as : M)) := by
  rw [rayIso]
  -- `erw`: the isomorphism lives in the category of local coefficient systems, which is the functor
  -- category only up to unfolding `LocalCoefficientSystem`.
  erw [Iso.trans_hom, NatTrans.comp_app]
  simp only [eqToIso.hom, eqToHom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    asIso_hom]
  rfl

/-- **The orientation local system along the boundary.** For a collar `c` of the boundary of a
Hausdorff manifold `M` modelled on `𝓡∂ (n + 1)`, the local homology system of the boundary in degree
`k` is isomorphic to the restriction to `∂M` of the orientation local system of `M` in degree
`k + 1`, the local homology system of the interior transported to `M`. For `k = n` this is the
isomorphism `or_∂M ≅ (or_M)|_∂M` of orientation local systems. At a boundary point it is the cross
product with the outward normal class followed by transport along the collar ray
(`TauCeti.IsCollar.orientationLocalSystemBoundaryIso_hom_app`). -/
def orientationLocalSystemBoundaryIso (k : ℕ) :
    localHomologySystem (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((𝓡∂ (n + 1)).boundary M) (EuclideanSpace ℝ (Fin n)) k ≅
      (LocalCoefficientSystem.pullback (X := TopCat.of ((𝓡∂ (n + 1)).boundary M))
        (Y := TopCat.of M) (ContinuousMap.subtypeVal _)).obj
        ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)) :=
  localHomologySystemSliceCrossIso (E := ℝ) (0 : ℝ) (by simp) outwardNormal.property k ≪≫
    Functor.isoWhiskerLeft _ (cylinderIso hc k) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      ((𝓡∂ (n + 1)).orientationLocalSystemInteriorIso M (k + 1)).symm) ≪≫ rayIso hc k

/-- **The isomorphism `or_∂M ≅ (or_M)|_∂M` at a boundary point.** At a boundary point `y`, the
isomorphism sends a local class `a ∈ H_k(∂M, ∂M ∖ {y})` to the local cross product
`[−∂r] × a ∈ H_{1 + k}(ℝ × ∂M, ℝ × ∂M ∖ {(0, y)})` with the outward normal class
`[−∂r] ∈ H_1(ℝ, ℝ ∖ {0})`, the local orientation of the identity chart for the orientation in which
`1` is positive; reads it in the interior through the open embedding of the product chart; and
transports it in the orientation local system of `M` along the collar ray from `c (y, 1 / 2)` down
to `y`. -/
theorem orientationLocalSystemBoundaryIso_hom_app_apply (k : ℕ)
    (y : FundamentalGroupoid ((𝓡∂ (n + 1)).boundary M))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {y.as} k) :
    (hc.orientationLocalSystemBoundaryIso k).hom.app y a =
      ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).map
        (Path.Homotopic.Quotient.mk (hc.collarRay y.as) :
          FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk (y.as : M))
        (eqToHom (congrArg ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).obj
            (by rw [ModelWithCorners.interiorFundamentalGroupoidEquivalence_functor]; rfl :
              ((𝓡∂ (n + 1)).interiorFundamentalGroupoidEquivalence M).functor.obj
                  (FundamentalGroupoid.mk (hc.productChart ((0 : ℝ), y.as))) =
                FundamentalGroupoid.mk (hc.productChart ((0 : ℝ), y.as) : M)))
          (((𝓡∂ (n + 1)).orientationLocalSystemInteriorIso M (k + 1)).inv.app
            (FundamentalGroupoid.mk (hc.productChart ((0 : ℝ), y.as)))
            ((localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ))
              hc.isOpenEmbedding_productChart.isLocalHomeomorph ((0 : ℝ), y.as) (k + 1)).hom
              (eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ)
                  (ModuleCat.of ℤ (ULift.{0} ℤ)) {((0 : ℝ), y.as)}) (Nat.add_comm 1 k))
                (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
                  singleton_prod_singleton.ge (1 + k)
                  (localHomologyCross {(0 : ℝ)} {y.as} 1 k
                    (((OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
                      (OpenPartialHomeomorph.mem_refl_source 0)
                      (Module.Basis.singleton (Fin 1) ℝ).orientation (by simp)).val ⊗ₜ
                      a))))))) := by
  -- The first step is the slice cross product, and the others are the components of the
  -- remaining isomorphisms.
  have h := localHomologySystemSliceCross_app_apply (E := ℝ) (F := EuclideanSpace ℝ (Fin n))
    (0 : ℝ) outwardNormal.val k y a
  -- `erw`: the fibre of the local homology system at `y` is the local homology at `y.as` only up to
  -- unfolding `localHomologySystem_obj`.
  erw [← h]
  simp only [orientationLocalSystemBoundaryIso, cylinderIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, eqToIso.hom, eqToHom_app, Iso.symm_hom,
    localHomologySystemIsoOfIsLocalHomeomorph_hom_app, localHomologySystemSliceCrossIso_hom,
    rayIso_hom_app]
  -- What remains is the composite applied to `a`, with the `eqToHom`s between the same fibres.
  rfl

end IsCollar

end TauCeti
