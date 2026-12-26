/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Cauchy–Riemann operator of the holomorphic tangent bundle of a Riemann surface

The holomorphic tangent bundle `TS` of a Riemann surface `S` is a holomorphic line bundle, with
Cauchy–Riemann operator `∂bar` (`TauCeti.dbarSection`). A section `a` of `TS` is a vector field
on the underlying real surface. This file reads `∂bar a` in a chart: at `x` it is the conjugate
Wirtinger derivative of the representative of the vector field `a` in the chart at `x`
(`TauCeti.dbarSection_tangentSpace_apply`).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]

/-- The holomorphic tangent bundle of the Riemann surface `S`. -/
local notation "TS" => (TangentSpace 𝓘(ℂ, ℂ) : S → Type)

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentCauchyRiemann : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- **`∂bar` of a vector field in a chart.** `∂bar` of a section `a` of the holomorphic tangent
bundle of a Riemann surface at `x` is the conjugate Wirtinger derivative of the representative of
the vector field `a` in the chart at `x`. -/
theorem dbarSection_tangentSpace_apply {a : Π x : S, TangentSpace 𝓘(ℂ, ℂ) x} {x : S}
    (ha : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (a y)) x)
    (v : ℂ) :
    TangentSpace.complexToRealEquiv x (dbarSection ℂ ℂ a x v) =
      conjWirtingerDeriv (VectorField.mpullbackWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm
        (fun y ↦ TangentSpace.complexToRealEquiv y (a y)) (range 𝓘(ℝ, ℂ)))
        (extChartAt 𝓘(ℝ, ℂ) x x) v := by
  set e := trivializationAt ℂ TS x
  set c := extChartAt 𝓘(ℝ, ℂ) x x
  -- In the chart at `x`, the vector field is given by its coordinates in `e`.
  have hcoord : VectorField.mpullbackWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm
      (fun y ↦ TangentSpace.complexToRealEquiv y (a y)) (range 𝓘(ℝ, ℂ)) =ᶠ[𝓝 c]
      (fun y ↦ (e ⟨y, a y⟩).2) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) x] with z hz
    have hy := (extChartAt 𝓘(ℝ, ℂ) x).map_target hz
    have h := VectorField.mpullbackWithin_extChartAt_symm_apply
      (fun y ↦ TangentSpace.complexToRealEquiv y (a y)) hy
    rw [(extChartAt 𝓘(ℝ, ℂ) x).right_inv hz] at h
    rw [h, Function.comp_apply]
    have h' := TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ S x
      ⟨(extChartAt 𝓘(ℝ, ℂ) x).symm z, a _⟩ (by simpa using hy)
    rw [TangentBundle.restrictScalarsHomeomorph_apply,
      ← TangentSpace.complexToRealEquiv_apply] at h'
    exact congrArg Prod.snd h'
  have hv := (ofComplexManifold ℂ S).dbarFunction_apply (fun y ↦ (e ⟨y, a y⟩).2) x v
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm] at hv
  -- The trivialization at `x` is the identity on the fibre over `x`.
  have he (w : ℂ) : TangentSpace.complexToRealEquiv x (e.symmL ℝ x w) = w := by
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have h := Manifold.symmL_trivializationAt_self (𝕜 := ℂ) (I := 𝓘(ℂ, ℂ)) x w
    rw [Trivialization.symmL_apply _ hx] at h
    rw [Trivialization.symmL_apply _ hx]
    exact (TangentSpace.complexToRealEquiv_apply x _).trans h
  -- The formula of `hv` evaluates the derivative at the vector `ofComplexManifold ℂ S x v`, typed
  -- in `TangentSpace 𝓘(ℝ, ℂ) x`, where `ofComplexManifold_apply` cannot rewrite it. So `hL`
  -- abstracts that vector as `w`, to be identified with `i • v` in `ℂ` by
  -- `ofComplexManifold_apply_tangentSpace`; it also turns the real scalar `2⁻¹` into a complex one.
  have hL (L : ℂ →L[ℝ] ℂ) {w : ℂ} (hw : w = Complex.I • v) :
      (2⁻¹ : ℝ) • (L v + Complex.I • L w) = (2⁻¹ : ℂ) • (L v + Complex.I • L (Complex.I • v)) := by
    rw [hw, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul]
  -- `∂bar` of the coordinates of `a` at `x` is the conjugate Wirtinger derivative of their reading
  -- in the chart at `x`.
  have hdbar : (ofComplexManifold ℂ S).dbarFunction (fun y ↦ (e ⟨y, a y⟩).2) x v =
      conjWirtingerDeriv ((fun y ↦ (e ⟨y, a y⟩).2) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) c v := by
    rw [conjWirtingerDeriv_apply]
    exact hv.trans (hL _ (ofComplexManifold_apply_tangentSpace (E := ℂ) x v))
  rw [hcoord.conjWirtingerDeriv_eq, dbarSection_eq_symmL_comp_dbarFunction_trivializationAt ha]
  exact (he _).trans hdbar

end TauCeti
