/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic

/-!
# Pseudoholomorphic maps of the Riemann sphere

The Riemann sphere `OnePoint ℂ` is covered by two charts, the affine chart on `ℂ` and the
inverted chart `OnePoint.invChart`, which reads a point `z` as `z⁻¹` and `∞` as `0`
(`TauCeti.Geometry.Manifold.Instances.OnePoint.Basic`). A map `v` of the Riemann sphere into a
manifold `M` is therefore pseudoholomorphic, for the complex structure of the sphere and an almost
complex structure `J` on `M`, exactly when its restriction `z ↦ v z` to the plane is, and its
expression `v ∘ invChart.symm` in the inverted chart is at `0`, the coordinate of `∞`
(`TauCeti.isPseudoholomorphic_onePoint_iff`). This is how a pseudoholomorphic sphere is built from
a pseudoholomorphic plane whose singularity at infinity has been removed. The corresponding
smoothness criterion for the real structure of the sphere is `TauCeti.contMDiff_onePoint_iff`.

Conversely, a pseudoholomorphic sphere read on the plane in real coordinates, `w(s, t) = v(s + it)`,
solves the Cauchy–Riemann equation `∂ₜw = J(w) ∂ₛw`
(`TauCeti.IsPseudoholomorphic.mfderiv_coe_equivRealProdCLM_symm_stdComplexLineImag`), the form of
the equation in which energy quantization for planes is stated.
-/

public section

open OnePoint
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {v : OnePoint ℂ → M}

/-- **Pseudoholomorphic maps of the Riemann sphere.** A map `v` of the Riemann sphere is
pseudoholomorphic for the complex structure of the sphere and an almost complex structure `J`
exactly when its restriction to the plane is pseudoholomorphic and its expression
`v ∘ invChart.symm` in the inverted chart is pseudoholomorphic at `0`, the coordinate of `∞`. -/
theorem isPseudoholomorphic_onePoint_iff {J : SmoothAlmostComplexStructure I M} :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J v ↔
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
          (fun z : ℂ ↦ v z) ∧
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
          (v ∘ invChart.symm) 0 := by
  -- The charts at every point are holomorphic.
  have hch (x : OnePoint ℂ) : IsPseudoholomorphicAt
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) (chartAt ℂ x) x :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) (mem_chart_source ℂ x))
  refine ⟨fun h ↦ ⟨isPseudoholomorphic_iff.2 fun z ↦
    (h.isPseudoholomorphicAt _).comp (isPseudoholomorphicAt_ofComplexManifold_iff.2
      ((contMDiff_coe z).mdifferentiableAt (by simp))),
    (h.isPseudoholomorphicAt _).comp (isPseudoholomorphicAt_ofComplexManifold_iff.2
      ((contMDiff_invChart_symm 0).mdifferentiableAt (by simp)))⟩,
    fun ⟨h, h₀⟩ ↦ isPseudoholomorphic_iff.2 fun x ↦ ?_⟩
  -- Near `x`, `v` is its expression in the chart at `x` read in that chart.
  have hx : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
      (v ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    induction x using OnePoint.rec with
    | infty => simpa using h₀
    | coe z =>
      simp only [chartAt_coe, affineChart_coe, funext affineChart_symm_apply]
      exact h.isPseudoholomorphicAt z
  exact (hx.comp (hch x)).congr_of_eventuallyEq
    (((chartAt ℂ x).eventually_left_inverse (mem_chart_source ℂ x)).mono fun _ hy ↦
      congrArg v hy.symm)

/-- **A pseudoholomorphic sphere read on the plane solves the Cauchy–Riemann equation.** If `v` is
pseudoholomorphic for the complex structure of the Riemann sphere and an almost complex structure
`J`, then its restriction to the plane read in real coordinates, `w(s, t) = v(s + it)`, satisfies
`∂ₜw = J(w) ∂ₛw`. -/
theorem IsPseudoholomorphic.mfderiv_coe_equivRealProdCLM_symm_stdComplexLineImag
    {J : SmoothAlmostComplexStructure I M}
    (hv : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J v)
    (y : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun y ↦ v (Complex.equivRealProdCLM.symm y)) y stdComplexLineImag =
      J (v (Complex.equivRealProdCLM.symm y))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun y ↦ v (Complex.equivRealProdCLM.symm y)) y
          stdComplexLineReal) := by
  -- The affine chart read on the plane, `y ↦ y.1 + i y.2 ∈ OnePoint ℂ`, solves the Cauchy–Riemann
  -- equation for the complex structure of the Riemann sphere, and `w` is `v` composed with it.
  let a : ℝ × ℝ → OnePoint ℂ := fun y ↦ (Complex.equivRealProdCLM.symm y : ℂ)
  have ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 a :=
    contMDiff_coe_real.comp (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).contMDiff
  have h := mfderiv_symm_comp_apply_stdComplexLineImag_of_mem_maximalAtlas (z := y)
    affineChart_mem_maximalAtlas (by simp [affineChart_target])
  have hfun : (fun y ↦ affineChart.symm (Complex.equivRealProdCLM.symm y)) = a :=
    funext fun y ↦ affineChart_symm_apply _
  rw [hfun, affineChart_symm_apply] at h
  have hah : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) a y :=
    (isPseudoholomorphicAt_stdComplexLine_iff _ a y).2
      ⟨_, ((ha y).mdifferentiableAt one_ne_zero).hasMFDerivAt, h⟩
  exact ((isPseudoholomorphic_iff.1 hv (a y)).comp hah).mfderiv_stdComplexLineImag

end TauCeti
