/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Lojasiewicz

/-!
# Łojasiewicz's inequality for the norm square of a torus moment map

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a finite-dimensional
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ : M → 𝔤*`, and
let `T : 𝔤* → V` be a linear map into a real inner product space, for instance an isometry for an
inner product on `𝔤*`. The function `f = ‖T ∘ μ‖²` is the norm square of the moment map whose
negative gradient flow drives Kirwan's stratification. Its critical points are in general
degenerate, so the Morse–Bott form of Łojasiewicz's gradient inequality, with exponent `1 / 2`,
fails. This file proves that `f` satisfies the inequality with exponent `3 / 4` near every point
`x₀` of `M`, read in the preferred chart at `x₀`:

`c |f x - f x₀| ^ (3 / 4) ≤ ‖D(f ∘ φ⁻¹)(φ x)‖` for `x` near `x₀`, with `φ = extChartAt I' x₀`

(`TauCeti.SmoothTwoForm.IsMomentMap.exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm`).
The exponent `3 / 4` does not depend on the point, the action or `T`. No compactness of `M` and no
condition on the isotropy of the action are needed.

## The argument

The weight chart `ψ` of the stabilizer `G_{x₀}` at its fixed point `x₀`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`) has coordinates `z ∈ ℂⁿ` in
which `μ = μ(x₀) + μ_β(z)` on a subspace `F ⊇ 𝔤_{x₀}` of `𝔤`, for weights `βₖ ∈ F*`, and in which
the derivative of `μ` at `x₀` is onto the covectors vanishing on `𝔤_{x₀}` and does not see the
coordinates of nonzero weight. A map reading so in a chart has norm square satisfying the
inequality at `0` (`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv_of_comp_eq_weightMomentMap`):
there `‖T ∘ μ‖² ∘ ψ⁻¹` is the polynomial model of
`TauCeti.Analysis.Calculus.Lojasiewicz.WeightMomentNormSq` composed with a submersion. Finally
the change of coordinates from `ψ` to the preferred chart is `C¹`, so it distorts the differential
by a bounded factor (`TauCeti.exists_norm_fderiv_comp_le_mul_norm_fderiv`).

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (Łojasiewicz's inequality for the norm square of a moment map,
  through the local normal form).
* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984 (the norm square of a moment map).
* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The norm square `‖T ∘ μ‖²` read in the weight chart `ψ` of the stabilizer at `x₀` satisfies
Łojasiewicz's gradient inequality with exponent `3 / 4` at `0 = ψ x₀`. -/
private theorem exists_chart_mul_abs_sub_rpow_le_norm_fderiv
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (T : StrongDual ℝ E →L[ℝ] V) (x₀ : M) :
    ∃ (n : ℕ) (ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      x₀ ∈ ψ.source ∧ ψ x₀ = 0 ∧ ∃ c > 0, ∀ᶠ v in 𝓝 0,
        c * |‖T (LinearMap.toContinuousLinearMap (μ (ψ.symm v)))‖ ^ 2 -
          ‖T (LinearMap.toContinuousLinearMap (μ x₀))‖ ^ 2| ^ (3 / 4 : ℝ) ≤
        ‖fderiv ℝ (fun v ↦ ‖T (LinearMap.toContinuousLinearMap (μ (ψ.symm v)))‖ ^ 2) v‖ := by
  obtain ⟨n, F, β, ψ, hiso, hx₀, hψ0, hμψ, hrange, hvan⟩ :=
    h.exists_weightChart_stabilizer hσ hG x₀
  refine ⟨n, ψ, hx₀, hψ0, ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ ψ.target :=
    hψ0 ▸ ψ.map_source hx₀
  have hs0 : ψ.symm 0 = x₀ := hψ0 ▸ ψ.left_inv hx₀
  -- In the chart, `μ` is smooth and reads as the weight model on `F`.
  set m : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hg : ContDiffOn ℝ ∞ (m ∘ ψ.symm) ψ.target :=
    contMDiffOn_iff_contDiffOn.1
      (h.contMDiff_toContinuousLinearMap.comp_contMDiffOn ψ.symm.contMDiffOn_toFun)
  have hg0 : (m ∘ ψ.symm) 0 = m x₀ := by simp only [comp_apply, hs0]
  have hgF : ∀ᶠ v in 𝓝 0,
      ((m ∘ ψ.symm) v - (m ∘ ψ.symm) 0).comp F.subtypeL = weightMomentMap β v :=
    eventually_of_mem (ψ.open_target.mem_nhds h0) fun v hv ↦ by
      rw [hg0]
      refine ContinuousLinearMap.ext fun η ↦ ?_
      have hη := hμψ _ (ψ.map_target hv) η
      rw [ψ.right_inv hv] at hη
      -- Both sides are values of the linear maps `μ y` at `η`.
      exact sub_eq_iff_eq_add'.2 hη
  have h := exists_mul_abs_sub_rpow_le_norm_fderiv_of_comp_eq_weightMomentMap
    ((hg.contDiffAt (ψ.open_target.mem_nhds h0)).of_le (by simp)) hgF
    (fun a ha ↦ hrange a fun ξ hξ ↦ by simpa using congr($ha ⟨ξ, hiso ξ hξ⟩)) hvan T
  rwa [hg0] at h

/-- **Łojasiewicz's gradient inequality for the norm square of a torus moment map.** Let a compact
commutative Lie group `G` act smoothly on a finite-dimensional symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with moment map `μ`, and let `T : 𝔤* → V` be a linear map into
a real inner product space. Near every point `x₀`, the function `f = ‖T ∘ μ‖²` satisfies the
gradient inequality with exponent `3 / 4`, read in the preferred chart `φ` at `x₀`:

`c |f x - f x₀| ^ (3 / 4) ≤ ‖D(f ∘ φ⁻¹)(φ x)‖` for `x` near `x₀`, for some `c > 0`.

The exponent `1 / 2` of a Morse–Bott critical point fails in general: for the circle acting on
`ℂ` by rotation, `f = |z|⁴ / 4`, whose differential has norm `|z|³`. -/
theorem exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] V) (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |‖T (μ x)‖ ^ 2 - ‖T (μ x₀)‖ ^ 2| ^ (3 / 4 : ℝ) ≤
      ‖fderiv ℝ ((fun y ↦ ‖T (μ y)‖ ^ 2) ∘ (extChartAt I' x₀).symm) (extChartAt I' x₀ x)‖ := by
  -- Read `T` as a continuous linear map on the continuous dual `𝔤*`.
  set T' : StrongDual ℝ E →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun ν ↦ T (ν : E →ₗ[ℝ] ℝ)
      map_add' := fun a b ↦ map_add T (a : E →ₗ[ℝ] ℝ) b
      map_smul' := fun c a ↦ map_smul T c (a : E →ₗ[ℝ] ℝ) }
  -- `T'` applied to `μ y`, read in `𝔤*`, is `T (μ y)`, by definition.
  have hT' (y : M) : ‖T' (LinearMap.toContinuousLinearMap (μ y))‖ = ‖T (μ y)‖ := rfl
  simp only [← hT']
  set fM : M → ℝ := fun y ↦ ‖T' (LinearMap.toContinuousLinearMap (μ y))‖ ^ 2
  have hfM : ContMDiff I' 𝓘(ℝ) ∞ fM :=
    ((contDiff_norm_sq ℝ).comp T'.contDiff).contMDiff.comp h.contMDiff_toContinuousLinearMap
  obtain ⟨n, ψ, hx₀, hψ0, c, hc, hloj⟩ := exists_chart_mul_abs_sub_rpow_le_norm_fderiv h hσ hG T' x₀
  set φ := extChartAt I' x₀
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ ψ.target :=
    hψ0 ▸ ψ.map_source hx₀
  have hs0 : ψ.symm 0 = x₀ := hψ0 ▸ ψ.left_inv hx₀
  -- The change of coordinates `χ = φ ∘ ψ⁻¹` is smooth on the open set `S` around `0`.
  set S := ψ.target ∩ ψ.symm ⁻¹' φ.source
  have hS : IsOpen S :=
    ψ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage ψ.open_target
      (isOpen_extChartAt_source x₀)
  have h0S : 0 ∈ S := ⟨h0, by rw [mem_preimage, hs0]; exact mem_extChartAt_source x₀⟩
  have hχ : ContDiffOn ℝ ∞ (φ ∘ ψ.symm) S :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := ∞)).comp
      (ψ.symm.contMDiffOn_toFun.mono inter_subset_left)
      fun v hv ↦ by simpa [φ] using hv.2)
  have hχd : ∀ᶠ v in 𝓝 0, DifferentiableAt ℝ (φ ∘ ψ.symm) v :=
    eventually_of_mem (hS.mem_nhds h0S) fun v hv ↦
      (hχ.contDiffAt (hS.mem_nhds hv)).differentiableAt (by simp)
  have hχt : Tendsto (φ ∘ ψ.symm) (𝓝 0) (𝓝 (φ x₀)) := by
    convert hχd.self_of_nhds.continuousAt.tendsto using 2
    rw [comp_apply, hs0]
  -- Near `0`, the expression of `f` in `ψ` is that in the preferred chart composed with `χ`, so
  -- its differential is at most `K` times that in the preferred chart.
  obtain ⟨K, hK, hKb⟩ := exists_norm_fderiv_comp_le_mul_norm_fderiv
    (f := fM ∘ φ.symm) (φ := φ ∘ ψ.symm) (g := fun v ↦ fM (ψ.symm v))
    (eventually_of_mem (hS.mem_nhds h0S) fun v hv ↦ by
      rw [comp_apply, comp_apply, comp_apply, φ.left_inv hv.2])
    hχd ((hχ.continuousOn_fderiv_of_isOpen hS (by simp)).continuousAt (hS.mem_nhds h0S))
    (hχt.eventually ((((hfM x₀).of_le (by simp)).contDiffAt_comp_extChartAt_symm
      (n := 1)).eventually (by simp) |>.mono fun w hw ↦ hw.differentiableAt one_ne_zero))
  -- Read both bounds at `v = ψ x` for `x` near `x₀`.
  have hψ : Tendsto ψ (𝓝 x₀) (𝓝 0) :=
    hψ0 ▸ (ψ.contMDiffOn_toFun.continuousOn.continuousAt (ψ.open_source.mem_nhds hx₀)).tendsto
  refine ⟨c / K, by positivity, ?_⟩
  filter_upwards [hψ.eventually hloj, hψ.eventually hKb, ψ.open_source.mem_nhds hx₀]
    with x h₁ h₂ hx
  have hxx : ψ.symm (ψ x) = x := ψ.left_inv hx
  simp only [hxx, comp_apply] at h₁ h₂
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  linarith

end SmoothTwoForm.IsMomentMap

end TauCeti
