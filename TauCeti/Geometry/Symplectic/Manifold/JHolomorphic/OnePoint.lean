/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Smooth and pseudoholomorphic maps of the Riemann sphere

The Riemann sphere `OnePoint ℂ` is covered by two charts, the affine chart on `ℂ` and the
inverted chart `OnePoint.invChart`, which reads a point `z` as `z⁻¹` and `∞` as `0`
(`TauCeti.Geometry.Manifold.Instances.OnePoint.Basic`). A map `v` of the Riemann sphere into a
manifold `M` is therefore smooth, or pseudoholomorphic for the complex structure of the sphere and
an almost complex structure `J` on `M`, exactly when its restriction `z ↦ v z` to the plane is, and
its expression `v ∘ invChart.symm` in the inverted chart is at `0`, the coordinate of `∞`
(`TauCeti.contMDiff_onePoint_iff`, `TauCeti.isPseudoholomorphic_onePoint_iff`). This is how a
pseudoholomorphic sphere is built from a pseudoholomorphic plane whose singularity at infinity has
been removed.

The smoothness criterion is stated for the real manifold structures `𝓘(ℝ, ℂ)` of the sphere and
of the plane, in which the regularity of pseudoholomorphic maps is measured.
-/

public section

open Filter OnePoint Set Topology
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {v : OnePoint ℂ → M}

/-- **Smooth maps of the Riemann sphere.** A map `v` of the Riemann sphere is `Cⁿ` exactly when
its restriction to the plane is `Cⁿ` and its expression `v ∘ invChart.symm` in the inverted chart
is `Cⁿ` at `0`, the coordinate of `∞`. -/
theorem contMDiff_onePoint_iff {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) I n v ↔
      ContMDiff 𝓘(ℝ, ℂ) I n (fun z : ℂ ↦ v z) ∧
        ContMDiffAt 𝓘(ℝ, ℂ) I n (v ∘ invChart.symm) 0 := by
  -- The charts and their inverses are smooth on their sources and targets.
  have hcs (x : OnePoint ℂ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (chartAt ℂ x) x :=
    ((contMDiffOn_chart (n := (⊤ : WithTop ℕ∞)) (x := x)).contMDiffAt
      ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))).of_le le_top
  have hcs' (x : OnePoint ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (chartAt ℂ x).symm := by
    refine (contMDiffOn_univ.1 ?_).of_le le_top
    have h := contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := (⊤ : WithTop ℕ∞)) (x := x)
    induction x using OnePoint.rec <;> simpa using h
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ((↑) : ℂ → OnePoint ℂ) := by
    simpa [funext affineChart_symm_apply] using hcs' ((0 : ℂ) : OnePoint ℂ)
  refine ⟨fun h ↦ ⟨h.comp hcoe, h.contMDiffAt.comp 0 ((hcs' ∞) 0)⟩, fun ⟨h, h₀⟩ x ↦ ?_⟩
  -- Near `x`, `v` is its expression in the chart at `x` read in that chart.
  have hx : ContMDiffAt 𝓘(ℝ, ℂ) I n (v ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    induction x using OnePoint.rec with
    | infty => simpa using h₀
    | coe z =>
      simp only [chartAt_coe, affineChart_coe, funext affineChart_symm_apply]
      exact h z
  exact (hx.comp x (hcs x)).congr_of_eventuallyEq
    (((chartAt ℂ x).eventually_left_inverse (mem_chart_source ℂ x)).mono fun _ hy ↦
      congrArg v hy.symm)

variable [IsManifold I (⊤ : ℕ∞) M]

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
  -- The charts and their inverses are holomorphic.
  have hch (x : OnePoint ℂ) : IsPseudoholomorphicAt
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) (chartAt ℂ x) x :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) (mem_chart_source ℂ x))
  have hch' (x : OnePoint ℂ) (z : ℂ) : IsPseudoholomorphicAt
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (chartAt ℂ x).symm z := by
    refine isPseudoholomorphicAt_ofComplexManifold_iff.2
      (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) ?_)
    induction x using OnePoint.rec <;> simp
  refine ⟨fun h ↦ ⟨isPseudoholomorphic_iff.2 fun z ↦
    (h.isPseudoholomorphicAt _).comp
      (by simpa [funext affineChart_symm_apply] using hch' ((0 : ℂ) : OnePoint ℂ) z),
    (h.isPseudoholomorphicAt _).comp (hch' ∞ 0)⟩,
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

end TauCeti
