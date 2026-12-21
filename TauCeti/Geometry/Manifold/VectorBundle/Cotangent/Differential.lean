/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The differential of a smooth function as a covector field

The differential `df` of a smooth real function `f` on a manifold `M` is a smooth section
`x ↦ mvfderiv I f x` of the cotangent bundle `fun x ↦ TangentSpace I x →L[ℝ] ℝ`
(`ContMDiff.contMDiff_totalSpaceMk_mvfderiv`). By the product rule `d(fg) = f dg + g df`, the map
`f ↦ df` is a derivation of the algebra `C^∞⟮I, M; ℝ⟯` with values in its module of smooth covector
fields (`TauCeti.mvfderivDerivation`). Its value at a point only depends on the germ of `f` there
(`TauCeti.mvfderivDerivation_apply_eq_of_eventuallyEq`).
-/

public section

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I M) in
/-- The differential `f ↦ df` of smooth real functions, a derivation of `C^∞⟮I, M; ℝ⟯` with values
in the smooth sections of the cotangent bundle: `df` is the covector field `x ↦ mvfderiv I f x`. -/
def mvfderivDerivation :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ :=
  Derivation.mk'
    { toFun f := ⟨mvfderiv I f, (f.contMDiff.of_le (by simp)).contMDiff_totalSpaceMk_mvfderiv⟩
      map_add' f g := by
        ext x : 1
        exact mvfderiv_add (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
          (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      map_smul' c f := by
        ext x : 1
        exact mvfderiv_const_smul_field (I := I) (⇑f) x c }
    fun f g ↦ by
      ext x : 1
      rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
        ContMDiffSection.smul_apply]
      exact mvfderiv_mul (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt

/-- The differential of a smooth function is its derivative `mvfderiv I f` at every point. -/
@[simp]
theorem mvfderivDerivation_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    mvfderivDerivation I M f x = mvfderiv I f x :=
  (rfl)

/-- The differential of a smooth function at a point only depends on the germ of the function
there. -/
theorem mvfderivDerivation_apply_eq_of_eventuallyEq {f g : C^∞⟮I, M; ℝ⟯} {x : M}
    (h : (f : M → ℝ) =ᶠ[𝓝 x] g) :
    mvfderivDerivation I M f x = mvfderivDerivation I M g x := by
  rw [mvfderivDerivation_apply, mvfderivDerivation_apply, h.mvfderiv_eq]

end TauCeti
