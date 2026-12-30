/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Naturality
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ExtChartAt.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Prod
import TauCeti.Geometry.Symplectic.JHolomorphic.Prod.Linearization
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod.Chart

/-!
# The linearized operator of a curve in a product

Let `f₁ : S → P` and `f₂ : S → M` be smooth curves from a Riemann surface `S`, and let `J` and `L`
be smooth almost complex structures on the boundaryless manifolds `P` and `M`. The curve
`f = (f₁, f₂) : S → P × M` has the product structure `J × L`
(`TauCeti.SmoothAlmostComplexStructure.prod`) on its target. This file proves that the linearized
operator of `f` is the direct sum of the linearized operators of its components: for sections
`ξ₁` along `f₁` and `ξ₂` along `f₂`, differentiable at `x`,

`D_f (ξ₁, ξ₂) = (D_{f₁} ξ₁, D_{f₂} ξ₂)` at `x`.

It is stated for the normalized linearization, read in the real pullback bundles
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_prodMk`), and for the linearized
Cauchy–Riemann operator on the complex bundles `f^*(T(P × M), J × L)`, whose fibres are the
products of the fibres of `f₁^*(TP, J)` and `f₂^*(TM, L)` under
`TauCeti.SmoothAlmostComplexStructure.prodFiberEquiv`
(`TauCeti.linearizedCauchyRiemannOperator_prodMk`). No Cauchy–Riemann equation is assumed: both
operators are given by the chart formula at every point.

The proof reads everything in the product chart at `f x`. There the coordinate expression of `f`
is the pair of the coordinate expressions of `f₁` and `f₂`, the coordinates of `(ξ₁, ξ₂)` are the
pair of the coordinates of `ξ₁` and `ξ₂`
(`TauCeti.Manifold.sectionCoord_prod_eventuallyEq`), and `J × L` is the block field
of `J` and `L` read in the charts of the factors
(`TauCeti.SmoothAlmostComplexStructure.eqOn_inChart_prod`), so the coordinate linearization splits
(`TauCeti.normalizedCauchyRiemannLinearization_prodMk`).

This splitting reduces the linearized operator of a curve in a product, such as a sphere
`z ↦ (g • z, t)` in `S² × T` for a product structure, to those of its two components. The smooth
sections along `f` are the pairs `(ξ₁, ξ₂)` of smooth sections `ξ₁` along `f₁` and `ξ₂` along `f₂`
(`TauCeti.prodSectionEquiv`), and the components of a vector along `f` are its images under the
differentials of the projections of `P × M`
(`TauCeti.prodFiberEquiv_symm_eq_targetDifferentialSection`). So for pseudoholomorphic curves:

* `D_f (ξ₁, ξ₂) = 0` exactly when `D_{f₁} ξ₁ = 0` and `D_{f₂} ξ₂ = 0`;
* `f` is regular, that is `D_f` is onto on smooth sections, exactly when `f₁` and `f₂` are.

## Main results

* `TauCeti.normalizedManifoldCauchyRiemannLinearization_prodMk`: the normalized linearization of
  a curve in a product is the pair of the normalized linearizations of its components.
* `TauCeti.linearizedCauchyRiemannOperator_prodMk`: the linearized operator of a curve in a
  product is the direct sum of the linearized operators of its components.
* `TauCeti.prodSectionEquiv`: smooth sections along a curve in a product are pairs of smooth
  sections along its components.
* `TauCeti.prodSectionEquiv_mem_ker_iff` and
  `TauCeti.mem_ker_linearizedCauchyRiemannSmoothL_prodMk_iff`: the kernel of the linearized operator
  of a curve in a product, for a pair of sections and for an arbitrary section.
* `TauCeti.linearizedCauchyRiemannSmoothL_prodMk_surjective_iff`: a curve in a product is regular
  exactly when its components are.
* `TauCeti.exists_mem_ker_linearizedCauchyRiemannSmoothL_prodMk_apply_eq`: evaluation of the kernel
  at a point is onto if it is for both components.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator `D_u`).
-/

public noncomputable section

open Bundle ContinuousLinearMap Filter Set
open scoped Topology Manifold ContDiff

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H P F H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  (f₁ : C^∞⟮𝓘(ℝ, ℂ), S; I, P⟯) (f₂ : C^∞⟮𝓘(ℝ, ℂ), S; I', M⟯)
  (J : SmoothAlmostComplexStructure I P) (L : SmoothAlmostComplexStructure I' M)

local notation "V₁" => ((f₁ : S → P) *ᵖ (TangentSpace I))
local notation "V₂" => ((f₂ : S → M) *ᵖ (TangentSpace I'))
local notation "Vf" => (((f₁.prodMk f₂ : C^∞⟮𝓘(ℝ, ℂ), S; I.prod I', P × M⟯) : S → P × M) *ᵖ
  (TangentSpace (I.prod I')))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- The coordinate data of the linearization of a single curve at `x`: the chart expression of `f₁`
sends the chart image of `x` to that of `f₁ x`, and `J` read in the chart at `f₁ x`, the chart
expression of `f₁` and the coordinates of a section differentiable at `x` are differentiable
there. -/
private theorem differentiableAt_coordinates {ξ₁ : ∀ y : S, V₁ y} {x : S}
    (hξ₁ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V₁) y (ξ₁ y)) x) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) I x f₁ (extChartAt 𝓘(ℝ, ℂ) x x) = extChartAt I (f₁ x) (f₁ x) ∧
      DifferentiableAt ℝ (J.inChart (f₁ x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f₁ (extChartAt 𝓘(ℝ, ℂ) x x)) ∧
      DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f₁) (extChartAt 𝓘(ℝ, ℂ) x x) ∧
      DifferentiableAt ℝ (Manifold.sectionCoord ℝ (F := E) f₁ ξ₁ (f₁ x) ∘
        (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) := by
  have hw := writtenInExtChartAt_apply_extChartAt (I := 𝓘(ℝ, ℂ)) (I' := I) (f := f₁)
    (mem_extChartAt_source x)
  exact ⟨hw, hw ▸ (J.contDiffAt_inChart _ (mem_extChartAt_target _)).differentiableAt (by simp),
    (f₁.contMDiff.mdifferentiable (by simp) x).differentiableAt_writtenInExtChartAt,
    (Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f₁.toContinuousMap hξ₁
      ).differentiableAt_comp_extChartAt_symm⟩

/-- **The normalized linearization of a curve in a product.** For smooth curves `f₁` in `P` and
`f₂` in `M` and sections `ξ₁` along `f₁` and `ξ₂` along `f₂` differentiable at `x`, the normalized
linearization of `(f₁, f₂)` for `J × L` in the direction `(ξ₁, ξ₂)` is, at `x`, the pair of the
normalized linearizations of `f₁` for `J` in the direction `ξ₁` and of `f₂` for `L` in the
direction `ξ₂`. -/
theorem normalizedManifoldCauchyRiemannLinearization_prodMk {ξ₁ : ∀ y : S, V₁ y}
    {ξ₂ : ∀ y : S, V₂ y} {x : S}
    (hξ₁ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V₁) y (ξ₁ y)) x)
    (hξ₂ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := V₂) y (ξ₂ y)) x) (v : ℂ) :
    Manifold.tangentSpaceProdEquiv (f₁ x, f₂ x)
        (normalizedManifoldCauchyRiemannLinearization (f₁.prodMk f₂) (J.prod L)
          (fun y ↦ (Manifold.tangentSpaceProdEquiv (f₁ y, f₂ y)).symm (ξ₁ y, ξ₂ y)) x v) =
      (normalizedManifoldCauchyRiemannLinearization f₁ J ξ₁ x v,
        normalizedManifoldCauchyRiemannLinearization f₂ L ξ₂ x v) := by
  obtain ⟨hw₁, hJ₁, hd₁, hη₁⟩ := differentiableAt_coordinates f₁ J hξ₁
  obtain ⟨hw₂, hJ₂, hd₂, hη₂⟩ := differentiableAt_coordinates f₂ L hξ₂
  set f : C^∞⟮𝓘(ℝ, ℂ), S; I.prod I', P × M⟯ := f₁.prodMk f₂
  set ξ : ∀ y : S, Vf y := fun y ↦ (Manifold.tangentSpaceProdEquiv (f₁ y, f₂ y)).symm (ξ₁ y, ξ₂ y)
  set ψ := (extChartAt 𝓘(ℝ, ℂ) x).symm
  set a := extChartAt 𝓘(ℝ, ℂ) x x
  set w₁ := writtenInExtChartAt 𝓘(ℝ, ℂ) I x f₁
  set w₂ := writtenInExtChartAt 𝓘(ℝ, ℂ) I' x f₂
  set η₁ := Manifold.sectionCoord ℝ (F := E) f₁ ξ₁ (f₁ x) ∘ ψ
  set η₂ := Manifold.sectionCoord ℝ (F := F) f₂ ξ₂ (f₂ x) ∘ ψ
  -- In the product chart the curve is the pair of its components read in the charts of the factors.
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) (I.prod I') x f = fun z ↦ (w₁ z, w₂ z) :=
    writtenInExtChartAt_prodMk
  -- Near the chart image of `x`, the section `ξ = (ξ₁, ξ₂)` has the pair of coordinates of `ξ₁`
  -- and `ξ₂`.
  have hsec : Manifold.sectionCoord ℝ (F := E × F) f ξ (f x) ∘ ψ =ᶠ[𝓝 a]
      fun z ↦ (η₁ z, η₂ z) := by
    have h := Manifold.sectionCoord_prod_eventuallyEq (𝕜 := ℝ) (V := ξ₁) (W := ξ₂) (t := x)
      (s := univ) f₁.contMDiff.continuous.continuousWithinAt
      f₂.contMDiff.continuous.continuousWithinAt
    rw [nhdsWithin_univ] at h
    exact h.comp_tendsto (by simpa only [ψ, a, extChartAt_to_inv] using
      (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto)
  -- The coordinate expressions of the components send the chart image of `x` to the chart images
  -- of `f₁ x` and `f₂ x`, near which `J × L` is the block field of `J` and `L`.
  have hJ : (J.prod L).inChart (f x) =ᶠ[𝓝 (w₁ a, w₂ a)]
      fun q ↦ (J.inChart (f₁ x) q.1).prodMap (L.inChart (f₂ x) q.2) := by
    have hmem : (extChartAt (I.prod I') (f x)).target ∈ 𝓝 (w₁ a, w₂ a) := by
      rw [hw₁, hw₂]
      exact extChartAt_target_mem_nhds (I := I.prod I') (f₁ x, f₂ x)
    exact Filter.eventuallyEq_of_mem hmem (SmoothAlmostComplexStructure.eqOn_inChart_prod J L _)
  have hcoord : normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I)
      ((J.prod L).inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) (I.prod I') x f)
      (Manifold.sectionCoord ℝ (F := E × F) f ξ (f x) ∘ ψ) a v =
      (normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) (J.inChart (f₁ x)) w₁ η₁ a v,
        normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) (L.inChart (f₂ x)) w₂ η₂ a
          v) := by
    rw [hw, hsec.normalizedCauchyRiemannLinearization_eq .rfl,
      normalizedCauchyRiemannLinearization_prodMk hJ hJ₁ hJ₂ hd₁ hd₂ hη₁ hη₂,
      ContinuousLinearMap.prod_apply]
  -- Each linearization is its coordinate formula in the preferred charts at `x` and its image.
  refine (Manifold.tangentSpaceProdEquiv_apply (f x) _).trans
    ((normalizedManifoldCauchyRiemannLinearization_apply f (J.prod L) ξ x v).trans
      (hcoord.trans ?_))
  rw [normalizedManifoldCauchyRiemannLinearization_apply f₁ J ξ₁ x v,
    normalizedManifoldCauchyRiemannLinearization_apply f₂ L ξ₂ x v]
  -- The two sides differ only by the abbreviations introduced above.
  rfl

omit [I.Boundaryless] [I'.Boundaryless] in
open Bundle.ContinuousComplexStructure in
/-- The section `(v₁, v₂)` of `f^*(T(P × M), J × L)` at `y`, read in the real bundle
`f *ᵖ T(P × M)`, is the pair of the real readings of `v₁` and `v₂`. -/
private theorem fiberEquiv_prodFiberEquiv (y : S) (v₁ : (J.pullbackComplexStructure f₁).Fiber y)
    (v₂ : (L.pullbackComplexStructure f₂).Fiber y) :
    ((J.prod L).pullbackComplexStructure (f₁.prodMk f₂)).fiberEquiv y
        (J.prodFiberEquiv L (f₁ y) (f₂ y) (v₁, v₂)) =
      (Manifold.tangentSpaceProdEquiv (f₁ y, f₂ y)).symm
        ((J.pullbackComplexStructure f₁).fiberEquiv y v₁,
          (L.pullbackComplexStructure f₂).fiberEquiv y v₂) :=
  -- Every identification of fibres here is the identity of the underlying tangent vectors. The
  -- vector `v₁` of `f₁^*(TP, J)` at `y` is a vector of `(TP, J)` at `f₁ y` only by the definition
  -- of `pullbackComplexStructure`, which `simp` and `rw` do not unfold, so the steps on the
  -- left-hand side are applied as terms.
  (fiberEquiv_apply _ y _).trans <| (J.prodFiberEquiv_apply L _ _ _).trans <|
    (fiberEquiv_symm_apply _ _ _).trans <| by
      simp only [fiberEquiv_apply]
      exact (Prod.ext (fiberEquiv_apply _ (f₁ y) v₁) (fiberEquiv_apply _ (f₂ y) v₂)).trans
        (Manifold.tangentSpaceProdEquiv_symm_apply _ _).symm

open Bundle.ContinuousComplexStructure in
/-- **The linearized operator of a curve in a product is the direct sum of the linearized operators
of its components.** For smooth curves `f₁` in `P` and `f₂` in `M` and sections `ξ₁` of
`f₁^*(TP, J)` and `ξ₂` of `f₂^*(TM, L)` differentiable at `x`, the operator `D_f` of `f = (f₁, f₂)`
for `J × L`, applied at `x` to the section `(ξ₁, ξ₂)` of `f^*(T(P × M), J × L)`, is the pair
`(D_{f₁} ξ₁, D_{f₂} ξ₂)`, the fibres of `f^*(T(P × M), J × L)` being the products of those of
`f₁^*(TP, J)` and `f₂^*(TM, L)` (`TauCeti.SmoothAlmostComplexStructure.prodFiberEquiv`). -/
theorem linearizedCauchyRiemannOperator_prodMk
    {ξ₁ : ∀ y : S, (J.pullbackComplexStructure f₁).Fiber y}
    {ξ₂ : ∀ y : S, (L.pullbackComplexStructure f₂).Fiber y} {x : S}
    (hξ₁ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V₁) y ((J.pullbackComplexStructure f₁).fiberEquiv y (ξ₁ y)))
      x)
    (hξ₂ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := V₂) y ((L.pullbackComplexStructure f₂).fiberEquiv y (ξ₂ y)))
      x)
    (v : ℂ) :
    (J.prodFiberEquiv L (f₁ x) (f₂ x)).symm
        (linearizedCauchyRiemannOperator (f₁.prodMk f₂) (J.prod L)
          (fun y ↦ J.prodFiberEquiv L (f₁ y) (f₂ y) (ξ₁ y, ξ₂ y)) x v) =
      (linearizedCauchyRiemannOperator f₁ J ξ₁ x v,
        linearizedCauchyRiemannOperator f₂ L ξ₂ x v) := by
  -- Compare both sides in the real bundle `f *ᵖ T(P × M)`, where the section `(ξ₁, ξ₂)` and the
  -- pair `(D_{f₁} ξ₁, D_{f₂} ξ₂)` are pairs of real readings (`fiberEquiv_prodFiberEquiv`), so the
  -- claim becomes the splitting of the normalized linearization.
  refine (ContinuousLinearEquiv.symm_apply_eq _).2
    (((J.prod L).pullbackComplexStructure (f₁.prodMk f₂)).fiberEquiv x |>.injective ?_)
  refine (fiberEquiv_linearizedCauchyRiemannOperator_apply _ _ _ x v).trans
    (Eq.trans ?_ (fiberEquiv_prodFiberEquiv f₁ f₂ J L x _ _).symm)
  rw [funext fun y ↦ fiberEquiv_prodFiberEquiv f₁ f₂ J L y (ξ₁ y) (ξ₂ y)]
  -- The pairs here put vectors of the pullback bundles in the tangent spaces of `P` and `M`, which
  -- `rw` rejects as ill-typed, so the remaining steps are applied as terms.
  exact ((Manifold.tangentSpaceProdEquiv (f₁ x, f₂ x)).symm_apply_apply _).symm.trans <|
    congrArg _ <| (normalizedManifoldCauchyRiemannLinearization_prodMk f₁ f₂ J L hξ₁ hξ₂ v).trans <|
      Prod.ext (fiberEquiv_linearizedCauchyRiemannOperator_apply f₁ J ξ₁ x v).symm
        (fiberEquiv_linearizedCauchyRiemannOperator_apply f₂ L ξ₂ x v).symm

/-! ### Smooth sections: kernel and regularity -/

section Section

open SmoothAlmostComplexStructure Module
open scoped TauCeti.ComplexManifold

omit [I.Boundaryless] [I'.Boundaryless]

variable (G₁ G₂ G : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
  [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ F = 2 * finrank ℂ G₂)]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (E × F) = 2 * finrank ℂ G)]

/-- The complex structure `x ↦ J (f₁ x)` on `f₁ *ᵖ TP`. -/
local notation "J₁" => (pullbackComplexStructure J f₁)

/-- The complex structure `x ↦ L (f₂ x)` on `f₂ *ᵖ TM`. -/
local notation "J₂" => (pullbackComplexStructure L f₂)

/-- The complex structure `x ↦ (J × L) (f₁ x, f₂ x)` on the pullback of `T(P × M)`. -/
local notation "J₁₂" => (pullbackComplexStructure (prod J L)
  (f₁.prodMk f₂ : C^∞⟮𝓘(ℝ, ℂ), S; I.prod I', P × M⟯))

local instance instVectorBundleRealPullbackProdFst : VectorBundle ℝ G₁ (J₁).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G₁ _

local instance instVectorBundleRealPullbackProdSnd : VectorBundle ℝ G₂ (J₂).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G₂ _

local instance instVectorBundleRealPullbackProdMk : VectorBundle ℝ G (J₁₂).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

variable {f₁ f₂ J L G₁ G₂}

/-- **A pair of smooth sections is a smooth section.** If `ξ₁` and `ξ₂` are smooth sections of
`f₁^*(TP, J)` and `f₂^*(TM, L)`, then `(ξ₁, ξ₂)` is a smooth section of `f^*(T(P × M), J × L)` for
`f = (f₁, f₂)`. -/
private theorem contMDiff_mk_prodFiberEquiv {ξ₁ : ∀ y : S, (J.pullbackComplexStructure f₁).Fiber y}
    {ξ₂ : ∀ y : S, (L.pullbackComplexStructure f₂).Fiber y}
    (h₁ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G₁)) ∞ (fun y ↦ TotalSpace.mk' G₁ y (ξ₁ y)))
    (h₂ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G₂)) ∞ (fun y ↦ TotalSpace.mk' G₂ y (ξ₂ y))) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞ (fun y ↦ TotalSpace.mk' G
      (E := ((J.prod L).pullbackComplexStructure (f₁.prodMk f₂)).Fiber) y
        (J.prodFiberEquiv L (f₁ y) (f₂ y) (ξ₁ y, ξ₂ y))) := by
  have h₁' := (Bundle.Pullback.contMDiff_mk_iff f₁ f₁.contMDiff).1
    ((J.pullbackComplexStructure f₁).contMDiff_section_fiberEquiv G₁
    (fun x ↦ J.contMDiffAt_pullbackComplexStructure (f₁.contMDiff x)) h₁)
  have h₂' := (Bundle.Pullback.contMDiff_mk_iff f₂ f₂.contMDiff).1
    ((L.pullbackComplexStructure f₂).contMDiff_section_fiberEquiv G₂
    (fun x ↦ L.contMDiffAt_pullbackComplexStructure (f₂.contMDiff x)) h₂)
  have h : ContMDiff 𝓘(ℝ, ℂ) ((I.prod I').prod 𝓘(ℝ, E × F)) ∞ (fun y ↦ TotalSpace.mk' (E × F)
      (E := (TangentSpace (I.prod I') : P × M → Type _)) (f₁ y, f₂ y)
        ((Manifold.tangentSpaceProdEquiv (f₁ y, f₂ y)).symm
          ((J.pullbackComplexStructure f₁).fiberEquiv y (ξ₁ y),
            (L.pullbackComplexStructure f₂).fiberEquiv y (ξ₂ y)))) :=
    (contMDiff_equivTangentBundleProd_symm.comp (h₁'.prodMk h₂')).congr fun y ↦
      Manifold.mk_tangentSpaceProdEquiv_symm (f₁ y, f₂ y) _ _
  refine (((J.prod L).pullbackComplexStructure (f₁.prodMk f₂)).contMDiff_section_fiberEquiv_symm G
    (fun x ↦ (J.prod L).contMDiffAt_pullbackComplexStructure ((f₁.prodMk f₂).contMDiff x))
      ((Bundle.Pullback.contMDiff_mk_iff (E := (TangentSpace (I.prod I') : P × M → Type _))
        (f₁.prodMk f₂) (f₁.prodMk f₂).contMDiff).2 h)).congr fun y ↦ ?_
  exact congrArg _ (((J.prod L).pullbackComplexStructure (f₁.prodMk f₂)).fiberEquiv y
    |>.eq_symm_apply.2 (fiberEquiv_prodFiberEquiv f₁ f₂ J L y (ξ₁ y) (ξ₂ y)))

variable (f₁ f₂ J L G₁ G₂)

/-- The differential of the projection `P × M → P` along `f = (f₁, f₂)`, as a smooth bundle map from
`f^*(T(P × M), J × L)` to `f₁^*(TP, J)`. -/
local notation "dfst" => (targetDifferentialSection G G₁ ContMDiffMap.fst
  (f₁.prodMk f₂ : C^∞⟮𝓘(ℝ, ℂ), S; I.prod I', P × M⟯) (J := prod J L) (J' := J)
    fun _ ↦ isPseudoholomorphic_fst_prod.isPseudoholomorphicAt _)

/-- The differential of the projection `P × M → M` along `f = (f₁, f₂)`, as a smooth bundle map from
`f^*(T(P × M), J × L)` to `f₂^*(TM, L)`. -/
local notation "dsnd" => (targetDifferentialSection G G₂ ContMDiffMap.snd
  (f₁.prodMk f₂ : C^∞⟮𝓘(ℝ, ℂ), S; I.prod I', P × M⟯) (J := prod J L) (J' := L)
    fun _ ↦ isPseudoholomorphic_snd_prod.isPseudoholomorphicAt _)

/-- The two components of a vector of `f^*(T(P × M), J × L)` are its images under the differentials
of the projections of `P × M`. -/
theorem prodFiberEquiv_symm_eq_targetDifferentialSection (x : S) (w : (J₁₂).Fiber x) :
    (J.prodFiberEquiv L (f₁ x) (f₂ x)).symm w = (dfst x w, dsnd x w) := by
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (J.prodFiberEquiv L (f₁ x) (f₂ x)).surjective w
  have h := fiberEquiv_prodFiberEquiv f₁ f₂ J L x v₁ v₂
  -- Compare the components in the real tangent spaces. There `dfst` is `mfderiv Prod.fst` at
  -- `(f₁ x, f₂ x)`, which takes the first component of the reading `h`; likewise for `dsnd`. The
  -- reading `h` is a vector of the fibre of `f *ᵖ T(P × M)` at `x`, while the derivative acts on
  -- `T_(f₁ x, f₂ x) (P × M)`, and `ContMDiffMap.fst` coerces to `Prod.fst`. These agree only by
  -- unfolding definitions, which `rw` does not do, so the steps are applied as terms.
  refine ((J.prodFiberEquiv L (f₁ x) (f₂ x)).symm_apply_apply _).trans (Prod.ext ?_ ?_)
  · refine ((J₁).fiberEquiv x).injective ?_
    refine Eq.symm ((fiberEquiv_targetDifferentialSection_apply G G₁ ContMDiffMap.fst
      (f₁.prodMk f₂) _ x _).trans ?_)
    refine (congrArg _ h).trans ((mfderiv_fst_apply (I := I) (J := I') (f₁ x, f₂ x) _).trans ?_)
    rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  · refine ((J₂).fiberEquiv x).injective ?_
    refine Eq.symm ((fiberEquiv_targetDifferentialSection_apply G G₂ ContMDiffMap.snd
      (f₁.prodMk f₂) _ x _).trans ?_)
    refine (congrArg _ h).trans ((mfderiv_snd_apply (I := I) (J := I') (f₁ x, f₂ x) _).trans ?_)
    rw [Manifold.tangentSpaceProdEquiv_symm_apply]

/-- The smooth section `(ξ₁, ξ₂)` of `f^*(T(P × M), J × L)`; the function underlying
`TauCeti.prodSectionEquiv`. -/
private def prodMkSection (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯ × Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) :
    Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J₁₂).Fiber⟯ :=
  ⟨fun y ↦ J.prodFiberEquiv L (f₁ y) (f₂ y) (ξ.1 y, ξ.2 y),
    contMDiff_mk_prodFiberEquiv G ξ.1.contMDiff ξ.2.contMDiff⟩

private theorem prodMkSection_apply
    (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯ × Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) (y : S) :
    prodMkSection f₁ f₂ J L G₁ G₂ G ξ y = J.prodFiberEquiv L (f₁ y) (f₂ y) (ξ.1 y, ξ.2 y) :=
  rfl

private theorem prodMkSection_clmApply (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J₁₂).Fiber⟯) :
    prodMkSection f₁ f₂ J L G₁ G₂ G ((dfst).clmApply ξ, (dsnd).clmApply ξ) = ξ :=
  -- The fibres of `f₁^*(TP, J)` and `f₂^*(TM, L)` at `y` are those of `(TP, J)` at `f₁ y` and of
  -- `(TM, L)` at `f₂ y` only by unfolding `pullbackComplexStructure`, so the evaluation lemmas are
  -- applied as terms.
  ContMDiffSection.ext fun y ↦ (prodMkSection_apply f₁ f₂ J L G₁ G₂ G _ y).trans <|
    (congrArg (J.prodFiberEquiv L (f₁ y) (f₂ y)) (Prod.ext (ContMDiffSection.clmApply_apply ..)
      (ContMDiffSection.clmApply_apply ..))).trans
        ((J.prodFiberEquiv L (f₁ y) (f₂ y)).symm_apply_eq.1
          (prodFiberEquiv_symm_eq_targetDifferentialSection f₁ f₂ J L G₁ G₂ G y (ξ y))).symm

private theorem clmApply_prodMkSection
    (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯ × Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) :
    ((dfst).clmApply (prodMkSection f₁ f₂ J L G₁ G₂ G ξ),
      (dsnd).clmApply (prodMkSection f₁ f₂ J L G₁ G₂ G ξ)) = ξ := by
  have h (y : S) := (prodFiberEquiv_symm_eq_targetDifferentialSection f₁ f₂ J L G₁ G₂ G y
    (prodMkSection f₁ f₂ J L G₁ G₂ G ξ y)).symm.trans
      ((J.prodFiberEquiv L (f₁ y) (f₂ y)).symm_apply_apply _)
  refine Prod.ext (ContMDiffSection.ext fun y ↦ ?_) (ContMDiffSection.ext fun y ↦ ?_)
  · exact (ContMDiffSection.clmApply_apply ..).trans (congrArg Prod.fst (h y))
  · exact (ContMDiffSection.clmApply_apply ..).trans (congrArg Prod.snd (h y))

/-- The components of a smooth section along `(f₁, f₂)`, as a linear map; the inverse of
`TauCeti.prodSectionEquiv`. -/
private def prodSectionProj : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J₁₂).Fiber⟯ →ₗ[ℝ]
    (Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯ × Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) :=
  ((dfst).clmApplyLinearMap.restrictScalars ℝ).prod ((dsnd).clmApplyLinearMap.restrictScalars ℝ)

private theorem prodSectionProj_apply (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J₁₂).Fiber⟯) :
    prodSectionProj f₁ f₂ J L G₁ G₂ G ξ = ((dfst).clmApply ξ, (dsnd).clmApply ξ) :=
  Prod.ext (ContMDiffSection.clmApplyLinearMap_apply _ ξ)
    (ContMDiffSection.clmApplyLinearMap_apply _ ξ)

/-- **Smooth sections along a curve in a product are pairs of smooth sections.** For `f = (f₁, f₂)`,
the real linear equivalence which takes a pair of smooth sections `ξ₁` of `f₁^*(TP, J)` and `ξ₂` of
`f₂^*(TM, L)` to the smooth section `(ξ₁, ξ₂)` of `f^*(T(P × M), J × L)`. Its inverse applies the
differentials of the projections of `P × M`. -/
def prodSectionEquiv :
    (Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯ × Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) ≃ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J₁₂).Fiber⟯ :=
  LinearEquiv.symm
    { prodSectionProj f₁ f₂ J L G₁ G₂ G with
      invFun := prodMkSection f₁ f₂ J L G₁ G₂ G
      left_inv := fun ξ ↦ (congrArg _ (prodSectionProj_apply f₁ f₂ J L G₁ G₂ G ξ)).trans
        (prodMkSection_clmApply f₁ f₂ J L G₁ G₂ G ξ)
      right_inv := fun ξ ↦ (prodSectionProj_apply f₁ f₂ J L G₁ G₂ G _).trans
        (clmApply_prodMkSection f₁ f₂ J L G₁ G₂ G ξ) }

/-- The value at `y` of the section `(ξ₁, ξ₂)` is the pair `(ξ₁ y, ξ₂ y)`. -/
@[simp]
theorem prodSectionEquiv_apply
    (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯ × Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) (y : S) :
    prodSectionEquiv f₁ f₂ J L G₁ G₂ G ξ y =
      J.prodFiberEquiv L (f₁ y) (f₂ y) (ξ.1 y, ξ.2 y) :=
  (rfl)

/-- The components of a smooth section along `(f₁, f₂)` are its images under the differentials of
the projections of `P × M`. -/
@[simp]
theorem prodSectionEquiv_symm_apply (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J₁₂).Fiber⟯) :
    (prodSectionEquiv f₁ f₂ J L G₁ G₂ G).symm ξ = ((dfst).clmApply ξ, (dsnd).clmApply ξ) :=
  prodSectionProj_apply f₁ f₂ J L G₁ G₂ G ξ

/-- The differential of the projection `P × M → P` takes the section `(ξ₁, ξ₂)` to `ξ₁`. -/
@[simp]
theorem clmApply_fst_prodSectionEquiv
    (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯ × Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) :
    (dfst).clmApply (prodSectionEquiv f₁ f₂ J L G₁ G₂ G ξ) = ξ.1 :=
  congrArg Prod.fst (clmApply_prodMkSection f₁ f₂ J L G₁ G₂ G ξ)

/-- The differential of the projection `P × M → M` takes the section `(ξ₁, ξ₂)` to `ξ₂`. -/
@[simp]
theorem clmApply_snd_prodSectionEquiv
    (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯ × Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) :
    (dsnd).clmApply (prodSectionEquiv f₁ f₂ J L G₁ G₂ G ξ) = ξ.2 :=
  congrArg Prod.snd (clmApply_prodMkSection f₁ f₂ J L G₁ G₂ G ξ)

/-- A smooth section along `(f₁, f₂)` is the pair of its images under the differentials of the
projections of `P × M`. -/
@[simp]
theorem prodSectionEquiv_clmApply (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J₁₂).Fiber⟯) :
    prodSectionEquiv f₁ f₂ J L G₁ G₂ G ((dfst).clmApply ξ, (dsnd).clmApply ξ) = ξ :=
  prodMkSection_clmApply f₁ f₂ J L G₁ G₂ G ξ

variable [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [I'.Boundaryless]
variable {f₁ f₂ J L}

omit [IsManifold 𝓘(ℂ) ∞ S] in
/-- The linearized operator of `(f₁, f₂)` on a pair of smooth sections is the pair of the linearized
operators of `f₁` and `f₂`. This is `TauCeti.linearizedCauchyRiemannOperator_prodMk` for smooth
sections. -/
theorem linearizedCauchyRiemannOperator_prodSectionEquiv (ξ₁ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯)
    (ξ₂ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    linearizedCauchyRiemannOperator (f₁.prodMk f₂) (J.prod L)
        (prodSectionEquiv f₁ f₂ J L G₁ G₂ G (ξ₁, ξ₂)) x v =
      J.prodFiberEquiv L (f₁ x) (f₂ x) (linearizedCauchyRiemannOperator f₁ J ξ₁ x v,
        linearizedCauchyRiemannOperator f₂ L ξ₂ x v) :=
  (J.prodFiberEquiv L (f₁ x) (f₂ x)).symm_apply_eq.1 <|
    linearizedCauchyRiemannOperator_prodMk f₁ f₂ J L
    (J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G₁
      ((f₁.contMDiff x).of_le (by simp)) ((ξ₁.contMDiff x).mdifferentiableAt (by simp)))
    (L.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G₂
      ((f₂.contMDiff x).of_le (by simp)) ((ξ₂.contMDiff x).mdifferentiableAt (by simp))) v

/-- **The kernel of the linearized operator of a curve in a product.** The pair `(ξ₁, ξ₂)` solves
`D_f ξ = 0` for `f = (f₁, f₂)` exactly when `D_{f₁} ξ₁ = 0` and `D_{f₂} ξ₂ = 0`. -/
theorem prodSectionEquiv_mem_ker_iff
    (hf₁ : IsPseudoholomorphic (ofComplexManifold ℂ S) J f₁)
    (hf₂ : IsPseudoholomorphic (ofComplexManifold ℂ S) L f₂)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.prod L) (f₁.prodMk f₂))
    {ξ₁ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₁, (J₁).Fiber⟯} {ξ₂ : Cₛ^∞⟮𝓘(ℝ, ℂ); G₂, (J₂).Fiber⟯} :
    prodSectionEquiv f₁ f₂ J L G₁ G₂ G (ξ₁, ξ₂) ∈
        LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) ↔
      ξ₁ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G₁ hf₁) ∧
        ξ₂ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G₂ hf₂) := by
  simp only [mem_ker_linearizedCauchyRiemannSmoothL_iff]
  rw [← forall_and]
  refine forall_congr' fun x ↦ ?_
  rw [← forall_and]
  refine forall_congr' fun v ↦ ?_
  rw [linearizedCauchyRiemannOperator_prodSectionEquiv]
  exact (J.prodFiberEquiv L (f₁ x) (f₂ x)).map_eq_zero_iff.trans Prod.mk_eq_zero

/-- **The kernel of the linearized operator of a curve in a product, for an arbitrary section.** A
smooth section `ξ` along `f = (f₁, f₂)` solves `D_f ξ = 0` exactly when its images under the
differentials of the projections of `P × M` solve the linearized equations of `f₁` and `f₂`. -/
theorem mem_ker_linearizedCauchyRiemannSmoothL_prodMk_iff
    (hf₁ : IsPseudoholomorphic (ofComplexManifold ℂ S) J f₁)
    (hf₂ : IsPseudoholomorphic (ofComplexManifold ℂ S) L f₂)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.prod L) (f₁.prodMk f₂))
    {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (J₁₂).Fiber⟯} :
    ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hf) ↔
      (dfst).clmApply ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G₁ hf₁) ∧
        (dsnd).clmApply ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G₂ hf₂) := by
  have h := prodSectionEquiv_mem_ker_iff G₁ G₂ G hf₁ hf₂ hf (ξ₁ := (dfst).clmApply ξ)
    (ξ₂ := (dsnd).clmApply ξ)
  rwa [prodSectionEquiv_clmApply] at h

/-- **A curve in a product with regular components is regular.** If the linearized operators of `f₁`
for `J` and of `f₂` for `L` are onto on smooth sections, then so is that of `(f₁, f₂)` for
`J × L`. -/
theorem linearizedCauchyRiemannSmoothL_prodMk_surjective
    (hf₁ : IsPseudoholomorphic (ofComplexManifold ℂ S) J f₁)
    (hf₂ : IsPseudoholomorphic (ofComplexManifold ℂ S) L f₂)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.prod L) (f₁.prodMk f₂))
    (h₁ : Function.Surjective (linearizedCauchyRiemannSmoothL G₁ hf₁))
    (h₂ : Function.Surjective (linearizedCauchyRiemannSmoothL G₂ hf₂)) :
    Function.Surjective (linearizedCauchyRiemannSmoothL G hf) := by
  intro η
  obtain ⟨ξ₁, hξ₁⟩ := h₁ (smoothZeroOneSectionsMap dfst (targetDifferentialSection_I_smul G G₁ _) η)
  obtain ⟨ξ₂, hξ₂⟩ := h₂ (smoothZeroOneSectionsMap dsnd (targetDifferentialSection_I_smul G G₂ _) η)
  refine ⟨prodSectionEquiv f₁ f₂ J L G₁ G₂ G (ξ₁, ξ₂), ?_⟩
  ext x v
  rw [linearizedCauchyRiemannSmoothL_apply, linearizedCauchyRiemannOperator_prodSectionEquiv,
    ← linearizedCauchyRiemannSmoothL_apply hf₁, ← linearizedCauchyRiemannSmoothL_apply hf₂, hξ₁,
    hξ₂]
  refine ((J.prodFiberEquiv L (f₁ x) (f₂ x)).eq_symm_apply).1 ?_
  refine Eq.trans ?_ (prodFiberEquiv_symm_eq_targetDifferentialSection f₁ f₂ J L G₁ G₂ G x _).symm
  exact Prod.ext (smoothZeroOneSectionsMap_apply _ _ η x v)
    (smoothZeroOneSectionsMap_apply _ _ η x v)

/-- **A curve in a product is regular exactly when its components are.** On a σ-compact Hausdorff
Riemann surface, the linearized operator of `(f₁, f₂)` for `J × L` is onto on smooth sections
exactly when those of `f₁` for `J` and of `f₂` for `L` are. -/
theorem linearizedCauchyRiemannSmoothL_prodMk_surjective_iff [T2Space S] [SigmaCompactSpace S]
    (hf₁ : IsPseudoholomorphic (ofComplexManifold ℂ S) J f₁)
    (hf₂ : IsPseudoholomorphic (ofComplexManifold ℂ S) L f₂)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.prod L) (f₁.prodMk f₂)) :
    Function.Surjective (linearizedCauchyRiemannSmoothL G hf) ↔
      Function.Surjective (linearizedCauchyRiemannSmoothL G₁ hf₁) ∧
        Function.Surjective (linearizedCauchyRiemannSmoothL G₂ hf₂) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦
    linearizedCauchyRiemannSmoothL_prodMk_surjective G₁ G₂ G hf₁ hf₂ hf h.1 h.2⟩
  · exact linearizedCauchyRiemannSmoothL_comp_surjective G G₁ (g := ContMDiffMap.fst)
      isPseudoholomorphic_fst_prod hf (fun x v ↦ ⟨(v, 0), mfderiv_fst_apply _ _⟩) h
  · exact linearizedCauchyRiemannSmoothL_comp_surjective G G₂ (g := ContMDiffMap.snd)
      isPseudoholomorphic_snd_prod hf (fun x v ↦ ⟨(0, v), mfderiv_snd_apply _ _⟩) h

/-- **Evaluation of the kernel for a curve in a product.** If the smooth solutions of
`D_{f₁} ξ = 0` and of `D_{f₂} ξ = 0` take every value at `x`, then so do those of `D_f ξ = 0` for
`f = (f₁, f₂)`. -/
theorem exists_mem_ker_linearizedCauchyRiemannSmoothL_prodMk_apply_eq
    (hf₁ : IsPseudoholomorphic (ofComplexManifold ℂ S) J f₁)
    (hf₂ : IsPseudoholomorphic (ofComplexManifold ℂ S) L f₂)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.prod L) (f₁.prodMk f₂)) {x : S}
    (h₁ : ∀ v, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G₁ hf₁), ξ x = v)
    (h₂ : ∀ v, ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G₂ hf₂), ξ x = v)
    (v : (J₁₂).Fiber x) :
    ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hf), ξ x = v := by
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (J.prodFiberEquiv L (f₁ x) (f₂ x)).surjective v
  obtain ⟨ξ₁, hξ₁, rfl⟩ := h₁ v₁
  obtain ⟨ξ₂, hξ₂, rfl⟩ := h₂ v₂
  exact ⟨prodSectionEquiv f₁ f₂ J L G₁ G₂ G (ξ₁, ξ₂),
    (prodSectionEquiv_mem_ker_iff G₁ G₂ G hf₁ hf₂ hf).2 ⟨hξ₁, hξ₂⟩, prodSectionEquiv_apply ..⟩

end Section

end TauCeti
