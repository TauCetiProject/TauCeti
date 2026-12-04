/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Puncture
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.RemovableSingularity.Smooth
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Removal of finite-energy punctures of Floer solutions in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on a punctured
disc `B_R(z₀) \ {z₀}` of `ℝ × ℝ`, for a Hamiltonian perturbation `K = K_s ds + K_t dt` and
domain-dependent almost complex structures `J(z, x)` tamed by `ω`, with finite energy
`∫ ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})`. This file proves that `u` extends continuously across the
puncture (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuousOn_update_of_floer`), with no
condition on where the map takes its values. Such punctures are the bubbling points of a limit of
Floer solutions in Gromov–Floer compactness, once the limit is known to be a finite-energy
solution off them. For a `C¹` pseudoholomorphic map, the Floer equation for the zero
perturbation and a domain-independent structure `J₀`, this is
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuousOn_update_of_finite_energy`. For a map
into a symplectic vector space with compact image it is
`TauCeti.SymplecticForm.exists_continuousOn_update_of_floer`.

When a pseudoholomorphic `u` is `C¹`, the filled map is smooth on the whole disc
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`). Off the
puncture this is elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero`). At the
puncture, in the chart at the limit, a punctured disc about `z₀` is mapped into a compact ball on
which `J₀` is tamed by a constant form, and the removal of singularities in a vector space
(`TauCeti.Floer.exists_contDiffOn_update_of_finite_energy`) applies to the coordinate expression of
`u`, since `J₀` is smooth. Together these are the removal of singularities for pseudoholomorphic
curves in a closed manifold.

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.Puncture`, sizes in `M` are measured through
an injective differentiable map `e : M → F`, such as a Whitney embedding, with respect to which
the structures are uniformly tame.

The proof localizes the map in a single chart and then applies the vector-space theorem.

* **A chart in which the structures are tamed by a constant form.** Around a limit point `q` of
  `u` at the puncture, read `J` in the chart of `M` at `q`, in the complex coordinate `w` of the
  domain and in linear coordinates `L` on a Euclidean space `W` in which `J(z₀, q)` is an
  orthogonal complex structure `J_c`. Then the constant form `ω₀ = ⟪J_c ·, ·⟫` satisfies
  `ω₀(v, J_c w) = ⟪v, w⟫`, and it tames the structures read in the chart, with constant `1 / 2`,
  on a closed ball about the point `(w₀, y₀)` of the puncture and the image of `q`. There the
  coordinate expression `v` of `u` solves the coordinate Floer equation
  `∂ₜv - X(w, v) i = J(w, v) (∂ₛv - X(w, v) 1)`.
* **Decay.** By `IsNondegenerate.tendsto_norm_sub_sq_mul_floerEnergyDensity_nhdsNE`,
  `|z - z₀|² ρ(z) → 0` for the energy density `ρ`. Where the map lies in the chart, `ρ` controls
  `‖∂ₛv‖`, so `|w - w₀| ‖∂ₛv(w)‖ → 0` there
  (`TauCeti.eventually_norm_sub_mul_le_of_sq_le_mul_add`); and the images of small circles about
  the puncture are small (`IsNondegenerate.tendsto_norm_sub_mul_norm_fderiv_comp_nhdsNE`).
* **Small annuli have small image.** On an annulus about the puncture mapped into the chart, the
  rescaled graph `w ↦ (μ w, v w)` is pseudoholomorphic for Gromov's structure, tamed by the split
  form `σ ⊕ ω₀` for a large scale `μ` (`TauCeti.Floer.exists_graphStructure_of_isCompact`).
  Its energy and scaled derivative are small on small annuli, so the whole annulus has small image
  under the graph, hence under `v` (`TauCeti.Floer.eventually_norm_sub_le_annulus`, from
  `TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_annulus_of_norm_sub_mul_norm_fderiv_le`).
* **Localization.** Starting from a small circle near `q`, an induction on the outer radius of the
  annulus (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo`) keeps every annulus about the
  puncture inside the chart, so a whole punctured disc is mapped into the chart.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuousOn_update_of_floer`: a finite-energy
  Floer solution on a punctured disc in a closed manifold has a limit at the puncture and extends
  continuously across it.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuousOn_update_of_finite_energy`: the same
  for a finite-energy pseudoholomorphic map.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`: the filling
  of a `C¹` finite-energy pseudoholomorphic map is smooth.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 8.1 (the graph construction for the inhomogeneous
  equation).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold Real RealInnerProductSpace

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

section Chart

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The real coordinates of the domain point and the chart coordinates of a point `(w, y)` read in
linear coordinates `L : E ≃L[ℝ] W`. -/
private def chartCoord (L : E ≃L[ℝ] W) (p : ℂ × W) : (ℝ × ℝ) × E :=
  (equivRealProdCLM p.1, L.symm p.2)

omit [FiniteDimensional ℝ E] in
private theorem contDiff_chartCoord (L : E ≃L[ℝ] W) : ContDiff ℝ ⊤ (chartCoord L) :=
  (equivRealProdCLM.contDiff.comp contDiff_fst).prodMk (L.symm.contDiff.comp contDiff_snd)

/-- The structures `J(z, x)` read in the chart of `M` at `q`, at the domain point with complex
coordinate `w` and the chart coordinate `L⁻¹ y`, and written in the linear coordinates `L`. -/
private def chartStructure (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (q : M) (L : E ≃L[ℝ] W) (p : ℂ × W) : W →L[ℝ] W :=
  (L : E →L[ℝ] W) ∘L Floer.almostComplexInChartAt I q J (chartCoord L p) ∘L (L.symm : W →L[ℝ] E)

/-- The Hamiltonian one-form of `K_s ds + K_t dt` read in the chart of `M` at `q`, at the domain
point with complex coordinate `w` and the chart coordinate `L⁻¹ y`, and written in the complex
coordinate of the domain and the linear coordinates `L`. -/
private def chartOneForm (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ) (q : M)
    (L : E ≃L[ℝ] W) (p : ℂ × W) : ℂ →L[ℝ] W :=
  (L : E →L[ℝ] W) ∘L ω.hamiltonianOneFormInChartAt q Ks Kt (chartCoord L p) ∘L
    (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)

variable {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ks Kt : ℝ × ℝ → M → ℝ} {q : M} {L : E ≃L[ℝ] W}

private theorem chartStructure_apply (p : ℂ × W) (v : W) :
    chartStructure J q L p v = L (Floer.almostComplexInChartAt I q J (chartCoord L p) (L.symm v)) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
private theorem chartOneForm_apply (p : ℂ × W) (ξ : ℂ) :
    chartOneForm ω Ks Kt q L p ξ =
      L (ω.hamiltonianOneFormInChartAt q Ks Kt (chartCoord L p) (equivRealProdCLM ξ)) :=
  (rfl)

private theorem chartStructure_apply_apply {p : ℂ × W} (hp : L.symm p.2 ∈ (extChartAt I q).target)
    (v : W) : chartStructure J q L p (chartStructure J q L p v) = -v := by
  rw [chartStructure_apply, chartStructure_apply, L.symm_apply_apply]
  exact (congrArg L (Floer.almostComplexInChartAt_apply_apply hp _ _)).trans (by simp)

private theorem contDiffOn_chartStructure {U : Set (ℝ × ℝ)} {n : ℕ∞}
    (hJ : ContDiffOn ℝ n (Floer.almostComplexInChartAt I q J) (U ×ˢ (extChartAt I q).target)) :
    ContDiffOn ℝ n (chartStructure J q L) (chartCoord L ⁻¹' (U ×ˢ (extChartAt I q).target)) :=
  contDiffOn_const.clm_comp ((hJ.comp ((contDiff_chartCoord L).of_le le_top).contDiffOn
    (mapsTo_preimage _ _)).clm_comp contDiffOn_const)

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_chartOneForm {U : Set (ℝ × ℝ)} {n : ℕ∞}
    (hXs : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt q Ks) (U ×ˢ (extChartAt I q).target))
    (hXt : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt q Kt)
      (U ×ˢ (extChartAt I q).target)) :
    ContDiffOn ℝ n (chartOneForm ω Ks Kt q L) (chartCoord L ⁻¹' (U ×ˢ (extChartAt I q).target)) :=
  contDiffOn_const.clm_comp (((contDiffOn_hamiltonianOneFormInChartAt hXs hXt).comp
    ((contDiff_chartCoord L).of_le le_top).contDiffOn (mapsTo_preimage _ _)).clm_comp
      contDiffOn_const)

/-- **A Floer solution read in a chart, in the complex coordinate.** Let `u` be `C³` and solve the
Floer equation on an open set `U` of `ℝ × ℝ`, and let `w ∈ ℂ` have real coordinates in `U`, with
`u` there in the source of the chart at `q`. Then the coordinate expression
`v = L ∘ φ ∘ u ∘ equivRealProdCLM` of `u`, for the chart `φ` at `q` and linear coordinates `L`, is
`C³` at `w` and solves `∂ₜv - X(w, v) i = J(w, v) (∂ₛv - X(w, v) 1)` there, for the structures
`J = chartStructure J q L` and the one-form `X = chartOneForm ω Ks Kt q L` read in the chart. -/
private theorem contDiffAt_and_fderiv_I_sub_eq_chartStructure (ω : SmoothTwoForm I M)
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    {w : ℂ} (hw : equivRealProdCLM w ∈ U) (hwq : u (equivRealProdCLM w) ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 3 (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w ∧
      fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w Complex.I -
          chartOneForm ω Ks Kt q L (w, L (extChartAt I q (u (equivRealProdCLM w)))) Complex.I =
        chartStructure J q L (w, L (extChartAt I q (u (equivRealProdCLM w))))
          (fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w 1 -
            chartOneForm ω Ks Kt q L (w, L (extChartAt I q (u (equivRealProdCLM w)))) 1) := by
  set U' := U ∩ u ⁻¹' (extChartAt I q).source
  have hU' : IsOpen U' := hu.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source q)
  obtain ⟨hcd, heq⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub
    (J := J) (Ks := Ks) (Kt := Kt) hU' (hu.mono inter_subset_left) (by norm_num) (fun _ hz ↦ hz.2)
    fun z hz ↦ hfl z hz.1
  have hzU' : equivRealProdCLM w ∈ U' := ⟨hw, hwq⟩
  have hcomp : (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) =
      (L ∘ (extChartAt I q ∘ u)) ∘ equivRealProdCLM := rfl
  have hc : chartCoord L (w, L (extChartAt I q (u (equivRealProdCLM w)))) =
      (equivRealProdCLM w, (extChartAt I q ∘ u) (equivRealProdCLM w)) := by
    simp [chartCoord]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact (L.contDiff.contDiffAt.comp _ (hcd.contDiffAt (hU'.mem_nhds hzU'))).comp w
      equivRealProdCLM.contDiff.contDiffAt
  · have h := heq _ hzU'
    rw [hcomp, fderiv_comp_equivRealProdCLM_I, fderiv_comp_equivRealProdCLM_one, L.comp_fderiv,
      chartStructure_apply, chartOneForm_apply, chartOneForm_apply, hc, equivRealProdCLM_I,
      equivRealProdCLM_one]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← map_sub,
      L.symm_apply_apply]
    exact congrArg L h

end Chart

/-- **A chart in which the structures are tamed by a constant form.** Let the structures `J(z, x)`
read in the chart at `q` be `C²` on `U × (extChartAt I q).target` for an open set `U ∋ z₀`. In
suitable linear coordinates `L` on a Euclidean space, the structure `J(z₀, q)` read in the chart is
an orthogonal complex structure `J_c`, and on a closed ball about the point `(w₀, L (φ q))`, for
the complex coordinate `w₀` of `z₀` and the chart `φ` at `q`, inside the domain of the chart, the
structures `chartStructure J q L` are tamed with constant `1 / 2` by the constant form
`⟪J_c ·, ·⟫`. In particular the closed ball of radius `r` about `L (φ q)` lies in the chart
target. -/
private theorem exists_chartStructure_tames [I.Boundaryless]
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} (q : M)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I q J) (U ×ˢ (extChartAt I q).target)) :
    ∃ (Jc : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (hJc : ∀ v w, ⟪Jc v, Jc w⟫ = ⟪v, w⟫)
      (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r : ℝ), 0 < r ∧
      closedBall (equivRealProdCLM.symm z₀, L (extChartAt I q q)) r ⊆
        chartCoord L ⁻¹' (U ×ˢ (extChartAt I q).target) ∧
      (∀ y ∈ closedBall (L (extChartAt I q q)) r, L.symm y ∈ (extChartAt I q).target) ∧
      ∀ p ∈ closedBall (equivRealProdCLM.symm z₀, L (extChartAt I q q)) r, ∀ v,
        1 / 2 * ‖v‖ ^ 2 ≤ Jc.symplecticForm hJc v (chartStructure J q L p v) := by
  set φ := extChartAt I q
  have hqt : φ q ∈ φ.target := mem_extChartAt_target q
  -- The structure `J(z₀, q)` read in the chart, conjugated to an orthogonal one.
  let A : AlmostComplexStructure E :=
    ⟨(Floer.almostComplexInChartAt I q J (z₀, φ q)).toLinearMap, LinearMap.ext fun v ↦ by
        simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.neg_apply,
          LinearMap.id_apply] using Floer.almostComplexInChartAt_apply_apply hqt z₀ v⟩
  have hA (v : E) : A v = Floer.almostComplexInChartAt I q J (z₀, φ q) v := rfl
  obtain ⟨Jc, hJco, L, hL⟩ := A.exists_continuousLinearEquiv_euclideanSpace_conj
  set p₀ := (equivRealProdCLM.symm z₀, L (φ q))
  set S := chartCoord L ⁻¹' (U ×ˢ φ.target)
  have hS : IsOpen S := (hU.prod (isOpen_extChartAt_target q)).preimage
    (contDiff_chartCoord L).continuous
  have hc₀ : chartCoord L p₀ = (z₀, φ q) := by simp [chartCoord, p₀]
  have hp₀ : p₀ ∈ S := by
    simpa only [S, mem_preimage, hc₀] using ⟨hz₀, hqt⟩
  have hcenter (v) : chartStructure J q L p₀ v = Jc v := by
    have h := hL (L.symm v)
    rw [L.apply_symm_apply, hA] at h
    rw [chartStructure_apply, hc₀, h]
  obtain ⟨r, hr, hrS, htame⟩ :=
    AlmostComplexStructure.exists_pos_forall_tames_of_continuousAt hJco (hS.mem_nhds hp₀)
    ((contDiffOn_chartStructure hJ).continuousOn.continuousAt (hS.mem_nhds hp₀)) hcenter
  refine ⟨Jc, hJco, L, r, hr, hrS, fun y hy ↦ ?_, htame⟩
  have hp : (equivRealProdCLM.symm z₀, y) ∈ closedBall p₀ r := by
    rw [← closedBall_prod_same]
    exact ⟨mem_closedBall_self hr.le, hy⟩
  exact (hrS hp).2

/-- **The energy density bounds the derivative in a chart.** On a compact set `D` of the domain
inside an open set `U`, where a Floer solution `u` lies in the chart `φ` at `q` with coordinates,
in linear coordinates `L`, in a compact set `K` inside the chart, its coordinate expression
satisfies `‖∂ₛ(L ∘ φ ∘ u)‖² ≤ A ρ + B` for the energy density `ρ`. -/
private theorem IsNondegenerate.exists_forall_norm_fderiv_chart_sq_le
    (hω : ω.IsNondegenerate) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : ℝ × ℝ → M → ℝ} (q : M) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : E ≃L[ℝ] W) {U D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I q J) (U ×ˢ (extChartAt I q).target))
    (hXs : ContinuousOn (ω.hamiltonianVectorFieldInChartAt q Ks) (U ×ˢ (extChartAt I q).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {K : Set W} (hK : IsCompact K)
    (hKt : K ⊆ L.symm ⁻¹' (extChartAt I q).target) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, z ∈ D → u z ∈ (extChartAt I q).source →
      L (extChartAt I q (u z)) ∈ K → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap →
      ‖fderiv ℝ (fun z ↦ L (extChartAt I q (u z))) z stdComplexLineReal‖ ^ 2 ≤
        A * ω.floerEnergyDensity Ks Kt u z + B := by
  set φ := extChartAt I q
  set KE := L.symm '' K
  have hKE : IsCompact KE := hK.image L.symm.continuous
  have hKEt : KE ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hKt hy
  have hπ : MapsTo (fun p : (Unit × (ℝ × ℝ)) × E ↦ (p.1.2, p.2)) ((univ ×ˢ D) ×ˢ KE)
      (U ×ˢ φ.target) :=
    fun p hp ↦ ⟨hDU hp.1.2, hKEt hp.2⟩
  obtain ⟨Ac, hAc, Bc, hBc, hcmp⟩ := hω.exists_forall_norm_fderiv_extChartAt_comp_sq_le
    (J := fun (_ : Unit) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) q isCompact_univ hD hKE hKEt
    (Floer.continuousOn_almostComplexInChartAt_uncurry_const hJ hπ)
    (continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const hXs hπ)
    fun _ _ z hz _ _ ↦ hJt z hz _
  set Lc : ℝ := ‖L.toContinuousLinearMap‖
  refine ⟨Lc ^ 2 * Ac, by positivity, Lc ^ 2 * Bc, by positivity,
    fun u z hz hus huK hmd hfl ↦ ?_⟩
  have h := hcmp (p := ()) (mem_univ _) hz hus ⟨L (φ (u z)), huK, L.symm_apply_apply _⟩ hmd hfl
  have hfd : fderiv ℝ (fun z ↦ L (φ (u z))) z stdComplexLineReal =
      L (fderiv ℝ (φ ∘ u) z stdComplexLineReal) := by
    rw [show (fun z ↦ L (φ (u z))) = L ∘ (φ ∘ u) from rfl, L.comp_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hfd]
  calc ‖L (fderiv ℝ (φ ∘ u) z stdComplexLineReal)‖ ^ 2
      ≤ (Lc * ‖fderiv ℝ (φ ∘ u) z stdComplexLineReal‖) ^ 2 := by
        gcongr
        exact L.toContinuousLinearMap.le_opNorm _
    _ = Lc ^ 2 * ‖fderiv ℝ (φ ∘ u) z stdComplexLineReal‖ ^ 2 := by ring
    _ ≤ Lc ^ 2 * (Ac * ω.floerEnergyDensity Ks Kt u z + Bc) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- **Finite energy from a pointwise bound.** If `v` is `C¹` on the punctured disc
`B_R(w₀) \ {w₀}`, with `‖∂ₛv‖² ≤ g` there for `g` integrable on the disc, then `‖∂ₛv‖²` is
integrable on the disc. -/
private theorem integrableOn_sq_norm_fderiv_one_ball {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {v : ℂ → W} {g : ℂ → ℝ} {w₀ : ℂ} {R : ℝ}
    (hv : ContDiffOn ℝ 1 v (ball w₀ R \ {w₀})) (hg : IntegrableOn g (ball w₀ R))
    (hvg : ∀ w ∈ ball w₀ R \ {w₀}, ‖fderiv ℝ v w 1‖ ^ 2 ≤ g w) :
    IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) (ball w₀ R) := by
  have hS : MeasurableSet (ball w₀ R \ {w₀}) := measurableSet_ball.diff (measurableSet_singleton _)
  refine (integrableOn_of_le_mul_add (A := 1) (B := 0) hS
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    ((((hv.continuousOn_fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
      le_rfl).clm_apply continuousOn_const).norm.pow 2).aestronglyMeasurable hS)
    (hg.mono_set sdiff_subset) (fun _ _ ↦ sq_nonneg _) fun w hw ↦ ?_).congr_set_ae
      (sdiff_null_ae_eq_self (measure_singleton _)).symm
  rw [one_mul, add_zero]
  exact hvg w hw

/-- **Finite energy in the complex coordinate.** Let a Floer solution `u` be `C¹` on the punctured
disc `B_R(z₀) \ {z₀}` with energy density `ρ` integrable on `B_R(z₀)`, where `closedBall z₀ R ⊆ U`
and the structures are tamed by `ω`. Read `u` in the complex coordinate `w`, with `z = L' w` and
`w₀ = L'⁻¹ z₀`, and in the chart `φ` at `q` with linear coordinates `L`, as `v = L ∘ φ ∘ u ∘ L'`.
For a compact set `K` of coordinates inside the chart, there are `A, B ≥ 0` such that
`A ρ ∘ L' + B` is integrable on `B_R(w₀)` and bounds `‖∂ₛv‖²` wherever `v` takes values in `K`, so
that `‖∂ₛv‖²` is integrable on every disc `B_b(w₀)`, `b ≤ R`, whose punctured disc `v` maps
`C¹` into `K`. -/
private theorem IsNondegenerate.exists_forall_norm_fderiv_one_sq_le_and_integrableOn
    (hω : ω.IsNondegenerate) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : ℝ × ℝ → M → ℝ} (q : M) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : E ≃L[ℝ] W) {U : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ} {R : ℝ} (hRU : closedBall z₀ R ⊆ U)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I q J) (U ×ˢ (extChartAt I q).target))
    (hXs : ContinuousOn (ω.hamiltonianVectorFieldInChartAt q Ks) (U ×ˢ (extChartAt I q).target))
    (hJt : ∀ z ∈ closedBall z₀ R, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (ball z₀ R \ {z₀}))
    (hfl : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ R)) {K : Set W}
    (hK : IsCompact K) (hKt : K ⊆ L.symm ⁻¹' (extChartAt I q).target) :
    ∃ A ≥ 0, ∃ B ≥ 0,
      IntegrableOn (fun w ↦ A * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) + B)
        (ball (equivRealProdCLM.symm z₀) R) ∧
      (∀ w ∈ ball (equivRealProdCLM.symm z₀) R \ {equivRealProdCLM.symm z₀},
        u (equivRealProdCLM w) ∈ (extChartAt I q).source →
        L (extChartAt I q (u (equivRealProdCLM w))) ∈ K →
        ‖fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w 1‖ ^ 2 ≤
          A * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) + B) ∧
      ∀ b ≤ R, ContDiffOn ℝ 1 (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w))))
          (ball (equivRealProdCLM.symm z₀) b \ {equivRealProdCLM.symm z₀}) →
        (∀ w ∈ ball (equivRealProdCLM.symm z₀) b \ {equivRealProdCLM.symm z₀},
          u (equivRealProdCLM w) ∈ (extChartAt I q).source ∧
            L (extChartAt I q (u (equivRealProdCLM w))) ∈ K) →
        IntegrableOn
          (fun w ↦ ‖fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w 1‖ ^ 2)
          (ball (equivRealProdCLM.symm z₀) b) := by
  obtain ⟨A, hA, B, hB, hcmp⟩ := hω.exists_forall_norm_fderiv_chart_sq_le (Kt := Kt) q L
    (isCompact_closedBall z₀ R) hRU hJ hXs hJt hK hKt
  have hgint : IntegrableOn (fun w ↦ A * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) + B)
      (ball (equivRealProdCLM.symm z₀) R) :=
    ((integrableOn_comp_equivRealProdCLM_ball hint).const_mul A).add
      (integrableOn_const (C := B) measure_ball_lt_top.ne)
  have hbound (w : ℂ) (hw : w ∈ ball (equivRealProdCLM.symm z₀) R \ {equivRealProdCLM.symm z₀})
      (hus : u (equivRealProdCLM w) ∈ (extChartAt I q).source)
      (huK : L (extChartAt I q (u (equivRealProdCLM w))) ∈ K) :
      ‖fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w 1‖ ^ 2 ≤
        A * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) + B := by
    have hz := mapsTo_equivRealProdCLM_ball_diff_singleton z₀ R hw
    rw [show (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) =
      (fun z ↦ L (extChartAt I q (u z))) ∘ equivRealProdCLM from rfl,
      fderiv_comp_equivRealProdCLM_one]
    exact hcmp (ball_subset_closedBall hz.1) hus huK ((hu.mdifferentiableOn one_ne_zero)
      |>.mdifferentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)) (hfl _ hz)
  refine ⟨A, hA, B, hB, hgint, hbound, fun b hb hv hvK ↦ ?_⟩
  exact integrableOn_sq_norm_fderiv_one_ball hv (hgint.mono_set (ball_subset_ball hb))
    fun w hw ↦ hbound w ⟨ball_subset_ball hb hw.1, hw.2⟩ (hvK w hw).1 (hvK w hw).2

/-- **Localization.** Let `e` be a continuous injective map from a compact space `X` to a metric
space and `ψ` a map continuous on an open set `s ⊆ X`, such that the pieces
`S ρ = s ∩ ψ⁻¹ (closedBall y₀ ρ)` are closed for `ρ ≤ r`. Let `f` be continuous on a punctured disc
`B_R(w₀) \ {w₀}` of `ℂ`, and suppose that
* `f` takes values in `s ∩ ψ⁻¹ (ball y₀ (r / 8))` arbitrarily close to `w₀`,
* the images of the circles about `w₀` under `e ∘ f` have diameter tending to `0`, and
* below some radius, every annulus about `w₀` mapped by `f` into `S r` has image under `ψ ∘ f` of
  diameter at most `r / 4`.

Then `f` maps a whole punctured disc about `w₀` into `S (3 r / 8)`. -/
private theorem exists_pos_forall_mem_of_tendsto_diam {X Y W : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetricSpace Y] [NormedAddCommGroup W] {e : X → Y} (he : Continuous e)
    (he_inj : Injective e) {s : Set X} (hs : IsOpen s) {ψ : X → W} (hψ : ContinuousOn ψ s)
    {y₀ : W} {r : ℝ} (hr : 0 < r) (hS : ∀ ρ ≤ r, IsClosed (s ∩ ψ ⁻¹' closedBall y₀ ρ))
    {f : ℂ → X} {w₀ : ℂ} {R : ℝ} (hR : 0 < R) (hf : ContinuousOn f (ball w₀ R \ {w₀}))
    (hfreq : ∃ᶠ w in 𝓝[≠] w₀, f w ∈ s ∩ ψ ⁻¹' ball y₀ (r / 8))
    (hcirc : Tendsto (fun ρ ↦ diam ((fun w ↦ e (f w)) '' sphere w₀ ρ)) (𝓝[>] 0) (𝓝 0))
    (hneck : ∀ᶠ b in 𝓝[>] 0, ∀ a ρ, 0 < a → ρ < b →
      MapsTo f {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ} (s ∩ ψ ⁻¹' closedBall y₀ r) →
      ∀ z ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ}, ∀ z' ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ},
        ‖ψ (f z) - ψ (f z')‖ ≤ r / 4) :
    ∃ b, 0 < b ∧ b ≤ R ∧ ∀ w ∈ ball w₀ b \ {w₀}, f w ∈ s ∩ ψ ⁻¹' closedBall y₀ (3 * r / 8) := by
  set S : ℝ → Set X := fun ρ ↦ s ∩ ψ ⁻¹' closedBall y₀ ρ
  set O : ℝ → Set X := fun ρ ↦ s ∩ ψ ⁻¹' ball y₀ ρ
  have hO (ρ : ℝ) : IsOpen (O ρ) := hψ.isOpen_inter_preimage hs isOpen_ball
  have hSO {ρ ρ' : ℝ} (h : ρ < ρ') : S ρ ⊆ O ρ' := fun x hx ↦ ⟨hx.1, closedBall_subset_ball h hx.2⟩
  have hOS {ρ ρ' : ℝ} (h : ρ ≤ ρ') : O ρ ⊆ S ρ' :=
    fun x hx ↦ ⟨hx.1, ball_subset_closedBall.trans (closedBall_subset_closedBall h) hx.2⟩
  have hOO {ρ ρ' : ℝ} (h : ρ ≤ ρ') : O ρ ⊆ O ρ' := fun x hx ↦ ⟨hx.1, ball_subset_ball h hx.2⟩
  -- **Separation.** Points close, through `e`, to a point of `S (r / 8)` lie in `O (r / 4)`.
  obtain ⟨εe, hεe, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset he he_inj
    (hS (r / 8) (by linarith)) (hO (r / 4)) (hSO (by linarith))
  -- **The radius.** Below `b` the circles have small image through `e`, and the annuli small image
  -- through `ψ`.
  obtain ⟨b₃, hb₃, hb₃s⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (hcirc.eventually (gt_mem_nhds hεe))
  obtain ⟨b, hbn, hb⟩ := (hneck.and (Ioo_mem_nhdsGT (lt_min hR hb₃))).exists
  have hbR : b < R := hb.2.trans_le (min_le_left _ _)
  have hb₃' : b < b₃ := hb.2.trans_le (min_le_right _ _)
  refine ⟨b, hb.1, hbR.le, fun w hw ↦ ?_⟩
  /- Start from a point `w₁` closer to `w₀`, mapped into `O (r / 8)`, whose circle is mapped into
  `O (r / 4)`, and induct on the outer radius of the annulus about `w₀` from it. -/
  have hwpos : 0 < ‖w - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2)
  have hwb : ‖w - w₀‖ < b := mem_ball_iff_norm.1 hw.1
  have hev : ∀ᶠ w' in 𝓝[≠] w₀, w' ∈ ball w₀ ‖w - w₀‖ ∧ w' ≠ w₀ :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w₀ hwpos))
      self_mem_nhdsWithin
  obtain ⟨w₁, hw₁O, hw₁b, hw₁ne⟩ := (hfreq.and_eventually hev).exists
  set a := ‖w₁ - w₀‖
  have ha : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hw₁ne)
  have haw : a < ‖w - w₀‖ := mem_ball_iff_norm.1 hw₁b
  have hann {z : ℂ} (hz₁ : a ≤ ‖z - w₀‖) (hz₂ : ‖z - w₀‖ ≤ ‖w - w₀‖) : z ∈ ball w₀ R \ {w₀} :=
    setOf_le_norm_sub_le_subset_ball_sdiff_singleton ha (hwb.trans hbR) ⟨hz₁, hz₂⟩
  refine mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo (O := O (r / 2)) (S := S (3 * r / 8)) ha.le
    (hO _) (hS _ (by linarith)) (hSO (by linarith)) (hf.mono fun z hz ↦ hann hz.1 hz.2)
    (fun z hz ↦ ?_) (fun ρ' hρ' hmapsO z hz ↦ ?_) ⟨haw.le, le_rfl⟩
  · -- The circle of radius `a` has small image through `e`, so it is mapped into `O (r / 4)`.
    have hcont : ContinuousOn (fun w ↦ e (f w)) (sphere w₀ a) :=
      he.comp_continuousOn (hf.mono fun z' hz' ↦
        hann (mem_sphere_iff_norm.1 hz').ge ((mem_sphere_iff_norm.1 hz').trans_le haw.le))
    refine hOO (by linarith) (hsep _ _ (hOS le_rfl hw₁O) ?_)
    exact (dist_le_diam_of_mem ((isCompact_sphere w₀ a).image_of_continuousOn
      hcont).isBounded (mem_image_of_mem _ (mem_sphere_iff_norm.2 hz))
      (mem_image_of_mem _ (mem_sphere_iff_norm.2 rfl))).trans_lt
      (hb₃s ⟨ha, (haw.trans hwb).trans hb₃'⟩)
  · -- An annulus mapped into `O (r / 2)` has image within `r / 4` of `ψ (f w₁)`.
    have hd := hbn a ρ' ha (hρ'.trans_lt hwb) (fun z' hz' ↦ hOS (by linarith) (hmapsO hz')) z hz
      w₁ ⟨le_rfl, hz.1.trans hz.2⟩
    have h2 : ‖ψ (f w₁) - y₀‖ < r / 8 := mem_ball_iff_norm.1 hw₁O.2
    refine ⟨(hmapsO hz).1, ?_⟩
    rw [mem_preimage, mem_closedBall_iff_norm]
    calc ‖ψ (f z) - y₀‖ ≤ ‖ψ (f z) - ψ (f w₁)‖ + ‖ψ (f w₁) - y₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 3 * r / 8 := by linarith

section Closed

variable [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Ks Kt : ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R c B : ℝ}

/-- The main step of `IsNondegenerate.exists_continuousOn_update_of_floer`: the limit at the
puncture exists. -/
private theorem IsNondegenerate.exists_tendsto_nhdsNE_of_floer
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hR : 0 < R)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ ball z₀ R, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (hc : 0 < c)
    (hJc : ∀ z ∈ ball z₀ R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ ball z₀ R, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ ball z₀ R, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hfl : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) := by
  /- The proof chooses a chart at a limit point `q` of `u` in which the structures are tamed by a
  constant form near `(z₀, q)`, and reads `u` there as `v` in the complex coordinate `w`. Near the
  puncture, `‖w - w₀‖ ‖∂ₛv‖` decays (`TauCeti.eventually_norm_sub_mul_le_of_sq_le_mul_add`), so
  the graph estimate makes small annuli mapped into the chart have small image
  (`TauCeti.Floer.eventually_norm_sub_le_annulus`); and small circles have small image in `M`
  (`TauCeti.tendsto_diam_image_sphere_comp_equivRealProdCLM_nhdsGT_zero`). Then
  `exists_pos_forall_mem_of_tendsto_diam` maps a punctured disc into the chart, where the
  vector-space theorem gives the limit. -/
  /- **Setup.** The domain is read in the complex coordinate `w`, with `z = L' w` and
  `w₀ = L'⁻¹ z₀`; Euclidean discs about `w₀` lie in the sup-norm discs about `z₀`. The graph
  construction is applied on the window `closedBall z₀ (R / 2)`. -/
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w₀ := L'.symm z₀
  have hmap : map L' (𝓝[≠] w₀) = 𝓝[≠] z₀ := map_equivRealProdCLM_nhdsNE z₀
  set R₂ := R / 2
  have hR₂ : 0 < R₂ := half_pos hR
  have hR₂R : R₂ ≤ R := half_le_self hR.le
  have hDR : closedBall z₀ R₂ ⊆ ball z₀ R := closedBall_subset_ball (half_lt_self hR)
  have hpunct {w : ℂ} (hw : w ∈ ball w₀ R₂ \ {w₀}) : L' w ∈ ball z₀ R₂ \ {z₀} :=
    mapsTo_equivRealProdCLM_ball_diff_singleton z₀ R₂ hw
  have hΩR : ball z₀ R₂ \ {z₀} ⊆ ball z₀ R \ {z₀} := sdiff_subset_sdiff_left (ball_subset_ball hR₂R)
  set ρ := ω.floerEnergyDensity Ks Kt u
  have hρ0 {z : ℝ × ℝ} (hz : z ∈ ball z₀ R \ {z₀}) : 0 ≤ ρ z :=
    floerEnergyDensity_nonneg hω (hJt z hz.1 _) (hfl z hz)
  have hdecay := hω.tendsto_norm_sub_sq_mul_floerEnergyDensity_nhdsNE he he_inj hR hJ hXs hXt hJt
    hc hJc hBs hBt hu hfl hint
  have hdecaye := hω.tendsto_norm_sub_mul_norm_fderiv_comp_nhdsNE he he_inj hR hJ hXs hXt hJt hc
    hJc hBs hBt hu hfl hint
  /- **A limit point `q` of `u` at the puncture, and the chart at `q`.** In linear coordinates
  `L`, the structure `J(z₀, q)` read in the chart is an orthogonal complex structure `J_c`, and on a
  closed ball about `(w₀, y₀)` the structures `JW` read in the chart are tamed by `⟪J_c ·, ·⟫`. -/
  obtain ⟨q, hq⟩ := exists_clusterPt_of_compactSpace (map u (𝓝[≠] z₀))
  set φ := extChartAt I q
  obtain ⟨Jc, hJco, L, r, hr, hrS, hyt, htame⟩ :=
    exists_chartStructure_tames (J := J) q isOpen_ball (mem_ball_self hR) (hJ q)
  set y₀ := L (φ q)
  set JW := chartStructure J q L
  set XW := chartOneForm ω Ks Kt q L
  set S := chartCoord L ⁻¹' (ball z₀ R ×ˢ φ.target)
  have hS : IsOpen S :=
    (isOpen_ball.prod (isOpen_extChartAt_target q)).preimage (contDiff_chartCoord L).continuous
  have hJW : ContDiffOn ℝ 2 JW S := contDiffOn_chartStructure (hJ q)
  have hXW : ContDiffOn ℝ 2 XW S := contDiffOn_chartOneForm (hXs q) (hXt q)
  set ω₀ := Jc.symplecticForm hJco
  have hg : ∀ v w, ω₀ v (Jc w) = ⟪v, w⟫ := fun v w ↦ by simp [ω₀, hJco]
  /- **The chart pieces of `M`.** `Sm ρ` is the set of points of the chart source whose
  coordinates lie in the closed ball of radius `ρ` about `y₀`, the image under the inverse chart of
  a compact set. -/
  set ψ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ L (φ x)
  set Sm : ℝ → Set M := fun ρ ↦ φ.source ∩ ψ ⁻¹' closedBall y₀ ρ
  have hψ : ContinuousOn ψ φ.source := L.continuous.comp_continuousOn (continuousOn_extChartAt q)
  have hScl {ρ : ℝ} (hρ : ρ ≤ r) : IsClosed (Sm ρ) := by
    have h := ((isCompact_closedBall y₀ ρ).image
      L.symm.continuous).isClosed_extChartAt_source_inter_preimage q
        (image_subset_iff.2 fun y hy ↦ hyt y (closedBall_subset_closedBall hρ hy))
    rwa [L.image_symm_eq_preimage] at h
  /- **The coordinate expression** `v = L ∘ φ ∘ u ∘ L'` is `C³` and solves the coordinate Floer
  equation for `JW` and `XW` where `u` lies in the chart. -/
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun w ↦ L (φ (u (L' w)))
  have hvchart {w : ℂ} (hw : w ∈ ball w₀ R₂ \ {w₀}) (hwS : u (L' w) ∈ φ.source) :
      ContDiffAt ℝ 3 v w ∧ fderiv ℝ v w Complex.I - XW (w, v w) Complex.I =
        JW (w, v w) (fderiv ℝ v w 1 - XW (w, v w) 1) :=
    contDiffAt_and_fderiv_I_sub_eq_chartStructure ω (isOpen_ball.sdiff isClosed_singleton) hu
      hfl (hΩR (hpunct hw)) hwS
  /- **The energy density bounds the derivative of `v`.** In the chart, on the compact set of
  coordinates `L⁻¹ (closedBall y₀ r)`, `‖∂ₛv‖² ≤ A ρ + B'` for the energy density `ρ`. -/
  obtain ⟨Ac, hAc, Bc, hBc, hgint₂, hbound₂, hfin⟩ :=
    hω.exists_forall_norm_fderiv_one_sq_le_and_integrableOn q L hDR (hJ q).continuousOn
      (hXs q).continuousOn (fun z hz ↦ hJt z (hDR hz)) ((hu.of_le (by norm_num)).mono hΩR)
      (fun z hz ↦ hfl z (hΩR hz)) (hint.mono_set (ball_subset_ball hR₂R))
      (isCompact_closedBall y₀ r) hyt
  set R₁ := min r R₂
  have hR₁ : 0 < R₁ := lt_min hr hR₂
  have hR₁r : R₁ ≤ r := min_le_left _ _
  have hR₁R₂ : R₁ ≤ R₂ := min_le_right _ _
  have hpw {w : ℂ} (hw : w ∈ ball w₀ R₁ \ {w₀}) : w ∈ ball w₀ R₂ \ {w₀} :=
    ⟨ball_subset_ball hR₁R₂ hw.1, hw.2⟩
  set g : ℂ → ℝ := fun w ↦ Ac * ρ (L' w) + Bc
  set P : Set ℂ := (fun w ↦ u (L' w)) ⁻¹' Sm r
  have hbound {w : ℂ} (hw : w ∈ (ball w₀ R₁ \ {w₀}) ∩ P) : ‖fderiv ℝ v w 1‖ ^ 2 ≤ g w :=
    hbound₂ w (hpw hw.1) hw.2.1 hw.2.2
  have hgint : IntegrableOn g (ball w₀ R₁) := hgint₂.mono_set (ball_subset_ball hR₁R₂)
  have hg0 {w : ℂ} (hw : w ∈ ball w₀ R₁ \ {w₀}) : 0 ≤ g w :=
    add_nonneg (mul_nonneg hAc (hρ0 (hΩR (hpunct (hpw hw))))) hBc
  have hwK {w : ℂ} (hw : w ∈ (ball w₀ R₁ \ {w₀}) ∩ P) : (w, v w) ∈ closedBall (w₀, y₀) r :=
    (closedBall_prod_same _ _ _).subset
      ⟨ball_subset_closedBall (ball_subset_ball hR₁r hw.1.1), hw.2.2⟩
  /- **Small annuli have small image in the chart.** Near `w₀` the scaled derivative of `v` and
  its energy on annuli in `P` are small, so the graph estimate bounds the image under `v` of every
  small annulus mapped into `Sm r` by `r / 4`. -/
  have hannulus := Floer.eventually_norm_sub_le_annulus hg hS hJW hXW
    (isCompact_closedBall (w₀, y₀) r) hrS (fun p hp v ↦ chartStructure_apply_apply (hrS hp).2 v)
    one_half_pos htame (P := P) hR₁ hgint (fun w hw ↦ hg0 hw)
    (fun w hw ↦ hvchart (hpw hw.1) hw.2.1) (fun w hw ↦ hwK hw) (fun w hw ↦ hbound hw)
    (fun η hη ↦ eventually_norm_sub_mul_le_of_sq_le_mul_add hAc hη hdecay
      (fun w hw ↦ hρ0 (hΩR (hpunct (hpw hw.1)))) fun w hw ↦ hbound hw)
    (by positivity : 0 < r / 4)
  /- **Localization.** Small circles about `w₀` have small image in `M`, measured through `e`,
  and `u` comes back near `q` arbitrarily close to `z₀`, so a punctured disc is mapped into
  `Sm (3 r / 8)`. -/
  have hdiff : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℝ (e ∘ u) z := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds z₀ hR) {z₀}] with z hz
    exact mdifferentiableAt_iff_differentiableAt.1 ((he _).comp _
      ((hu.mdifferentiableOn (by norm_num)).mdifferentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)))
  have hcirc := tendsto_diam_image_sphere_comp_equivRealProdCLM_nhdsGT_zero hdiff hdecaye
  have hfreq : ∃ᶠ w in 𝓝[≠] w₀, u (L' w) ∈ φ.source ∩ ψ ⁻¹' ball y₀ (r / 8) := by
    have hO : IsOpen (φ.source ∩ ψ ⁻¹' ball y₀ (r / 8)) :=
      hψ.isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball
    have h1 := hq.frequently (hO.mem_nhds ⟨mem_extChartAt_source q, mem_ball_self (by positivity)⟩)
    rwa [Filter.frequently_map, ← hmap, Filter.frequently_map] at h1
  obtain ⟨b₁, hb₁, hb₁R, hloc⟩ := exists_pos_forall_mem_of_tendsto_diam (f := fun w ↦ u (L' w))
    hecont he_inj (isOpen_extChartAt_source q) hψ hr (fun ρ hρ ↦ hScl hρ) hR₁
    (hu.continuousOn.comp L'.continuous.continuousOn fun w hw ↦ hΩR (hpunct (hpw hw))) hfreq
    hcirc hannulus
  have hpb {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : w ∈ ball w₀ R₁ \ {w₀} :=
    ⟨ball_subset_ball hb₁R hw.1, hw.2⟩
  /- **Conclusion.** On the punctured disc of radius `b₁`, `v` is a finite-energy solution of the
  coordinate Floer equation with values in the compact ball `closedBall y₀ r`, so it has a limit
  at `w₀` by the vector-space theorem, and so does `u`. -/
  have hlocS {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : w ∈ (ball w₀ R₁ \ {w₀}) ∩ P :=
    ⟨hpb hw, (hloc w hw).1, closedBall_subset_closedBall (by linarith) (hloc w hw).2⟩
  have hv3 : ContDiffOn ℝ 3 v (ball w₀ b₁ \ {w₀}) :=
    fun w hw ↦ (hvchart (hpw (hpb hw)) (hlocS hw).2.1).1.contDiffWithinAt
  have hvint := hfin b₁ (hb₁R.trans hR₁R₂) (hv3.of_le (by norm_num)) fun w hw ↦ (hlocS hw).2
  obtain ⟨q', hq'K, hlim, -⟩ := Floer.exists_continuousOn_update_of_finite_energy hg
    one_half_pos hb₁ hS hJW hXW (isCompact_closedBall y₀ r)
    (fun p hp ↦ hrS ((closedBall_prod_same _ _ _).subset
      ⟨ball_subset_closedBall (ball_subset_ball (hb₁R.trans hR₁r) hp.1), hp.2⟩))
    (fun p hp v ↦ chartStructure_apply_apply (hyt _ hp.2) v) hv3
    (fun w hw ↦ (hvchart (hpw (hpb hw)) (hlocS hw).2.1).2) (fun w hw ↦ (hlocS hw).2.2)
    (fun w hw ↦ htame _ (hwK (hlocS hw))) hvint
  refine ⟨φ.symm (L.symm q'), ?_⟩
  have hcont : ContinuousAt (fun y ↦ φ.symm (L.symm y)) q' :=
    (continuousAt_extChartAt_symm'' (hyt _ hq'K)).comp L.symm.continuous.continuousAt
  rw [← hmap, tendsto_map'_iff]
  refine (hcont.tendsto.comp hlim).congr' ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds w₀ hb₁) {w₀}] with w hw
  simp [v, φ.left_inv (hlocS hw).2.1]

open Classical in
/-- **Removal of a finite-energy puncture of a Floer solution in a closed manifold.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, and let the structures `J(z, x)`
and the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point, be `C²` on
`B_R(z₀) × (extChartAt I α).target`, with `J(z, x)` tamed by `ω`. Let `e : M → F` be an injective
differentiable map into a normed space, such as the Whitney embedding, with the structures
uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards
`d e (X_{K_s})`, `d e (X_{K_t})` at most `B`. Let `u` be a `C³` solution of the Floer equation
`(du - X_K)^{0,1} = 0` on the punctured disc `B_R(z₀) \ {z₀}` of `ℝ × ℝ`, with integrable Floer
energy density on `B_R(z₀)`. Then `u` has a limit `q ∈ M` at `z₀`, and updating `u` at `z₀` to `q`
gives a continuous map on `B_R(z₀)`.

No condition is put on where `u` takes its values. No regularity at `z₀` is concluded beyond
continuity. -/
theorem IsNondegenerate.exists_continuousOn_update_of_floer
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hR : 0 < R)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ ball z₀ R, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (hc : 0 < c)
    (hJc : ∀ z ∈ ball z₀ R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ ball z₀ R, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ ball z₀ R, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hfl : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ ContinuousOn (Function.update u z₀ q) (ball z₀ R) := by
  obtain ⟨q, hq⟩ := hω.exists_tendsto_nhdsNE_of_floer he he_inj hR hJ hXs hXt hJt hc hJc hBs hBt
    hu hfl hint
  exact ⟨q, hq, continuousOn_update_iff.mpr ⟨hu.continuousOn, fun _ ↦
    hq.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))⟩⟩

open Classical in
/-- **Removal of a finite-energy puncture of a pseudoholomorphic map in a closed manifold.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M` taming a smooth almost
complex structure `J₀`, uniformly tame with respect to an injective differentiable map `e : M → F`
with constant `c > 0`. Let `u` be `C¹` and `J₀`-holomorphic on a punctured disc `B_R(z₀) \ {z₀}` of
`ℝ × ℝ`, with integrable energy density `ρ = ω(∂ₛu, ∂ₜu)` on `B_R(z₀)`. Then `u` has a limit
`q ∈ M` at `z₀`, and updating `u` at `z₀` to `q` gives a continuous map on `B_R(z₀)`.

Off the puncture `u` is smooth by elliptic regularity, and then this is
`IsNondegenerate.exists_continuousOn_update_of_floer` for the zero perturbation and the
domain-independent structure `J₀`. No condition is put on where `u` takes its values. No
regularity at `z₀` is concluded beyond continuity. -/
theorem IsNondegenerate.exists_continuousOn_update_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    (hR : 0 < R) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ ContinuousOn (Function.update u z₀ q) (ball z₀ R) := by
  -- Off the puncture `u` is smooth by elliptic regularity, in particular `C³`.
  have hu3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}) :=
    (ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀
      (isOpen_ball.sdiff isClosed_singleton) hu hhol).of_le (WithTop.coe_le_coe.2 le_top)
  exact hω.exists_continuousOn_update_of_floer (J := fun _ x ↦ J₀.almostComplexStructureAt x) he
    he_inj hR (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const J₀ α).mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α)
    (fun α ↦ ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α) (fun _ _ ↦ hJ₀) hc
    (fun _ _ ↦ hJc) (fun _ _ ↦ ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e)
    (fun _ _ ↦ ω.norm_mvfderiv_hamiltonianVectorField_zero_le_zero e) hu3 hhol hint

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- **Back to the manifold.** Let `φ` be the chart at `q` and `L` linear coordinates on its model
space. Let `f` be `Cⁿ` on a disc about the complex coordinate `w₀` of `z₀`, with value `L (φ q)`
at `w₀`, and away from `w₀` let `f` be the coordinate expression `L ∘ φ ∘ u` of a map `u` with
values in the chart source. Then `u`, updated at `z₀` to `q`, is `Cⁿ` at `z₀`. -/
private theorem contMDiffAt_update_of_eq_chart {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (q : M) (L : E ≃L[ℝ] W) {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {f : ℂ → W} {b : ℝ}
    (hb : 0 < b) {n : ℕ∞} (hf : ContDiffOn ℝ n f (ball (equivRealProdCLM.symm z₀) b))
    (hf₀ : f (equivRealProdCLM.symm z₀) = L (extChartAt I q q))
    (hfu : ∀ w ∈ ball (equivRealProdCLM.symm z₀) b \ {equivRealProdCLM.symm z₀},
      u (equivRealProdCLM w) ∈ (extChartAt I q).source ∧
        f w = L (extChartAt I q (u (equivRealProdCLM w)))) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (Function.update u z₀ q) z₀ := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set φ := extChartAt I q
  -- Near `z₀` the updated map is `φ⁻¹ ∘ L⁻¹ ∘ f` in the complex coordinate.
  have heq : (fun z ↦ φ.symm (L.symm (f (L'.symm z)))) =ᶠ[𝓝 z₀] Function.update u z₀ q := by
    filter_upwards [L'.symm.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hb)]
      with z hz
    by_cases hz₀ : z = z₀
    · subst hz₀
      simp [hf₀, φ]
    · obtain ⟨hs, hfz⟩ := hfu _ ⟨hz, fun h ↦ hz₀ (L'.symm.injective h)⟩
      simp only [L', ContinuousLinearEquiv.apply_symm_apply] at hs hfz
      rw [Function.update_of_ne hz₀, hfz, L.symm_apply_apply, φ.left_inv hs]
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I n φ.symm (L.symm (f (L'.symm z₀))) := by
    rw [hf₀, L.symm_apply_apply]
    exact (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
  have hfn : ContDiffAt ℝ n f (L'.symm z₀) :=
    hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hb))
  exact (hsymm.comp z₀ (L.symm.contDiff.contDiffAt.comp _
    (hfn.comp _ L'.symm.contDiff.contDiffAt)).contMDiffAt).congr_of_eventuallyEq heq.symm

omit [CompactSpace M] in
/-- The main step of `IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`: if a `C³`,
`J₀`-holomorphic map `u` of finite energy on a punctured disc has the limit `q` at the puncture,
then `u` updated to `q` at the puncture is smooth there. -/
private theorem IsNondegenerate.contMDiffAt_update_of_tendsto
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R))
    {q : M} (hq : Tendsto u (𝓝[≠] z₀) (𝓝 q)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (Function.update u z₀ q) z₀ := by
  /- **Setup.** The domain is read in the complex coordinate `w`, with `z = L' w`, and the target
  in the chart `φ` at `q` and linear coordinates `L`, in which the structures `JW` read in the
  chart are tamed on `closedBall (w₀, y₀) r` by the constant form `⟪J_c ·, ·⟫`. The structure
  `J₀`, read as a domain-independent structure, is smooth in every chart. -/
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w₀ := L'.symm z₀
  set J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
    fun _ x ↦ J₀.almostComplexStructureAt x
  set K₀ : ℝ × ℝ → M → ℝ := fun _ _ ↦ 0
  set φ := extChartAt I q
  have hJn (m : ℕ∞) : ContDiffOn ℝ m (Floer.almostComplexInChartAt I q J) (univ ×ˢ φ.target) :=
    Floer.contDiffOn_almostComplexInChartAt_const J₀ q
  have hXn (m : ℕ∞) : ContDiffOn ℝ m (ω.hamiltonianVectorFieldInChartAt q K₀)
      (univ ×ˢ φ.target) :=
    ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero q
  obtain ⟨Jc, hJco, L, r, hr, hrS, hyt, htame⟩ :=
    exists_chartStructure_tames (J := J) q isOpen_univ (mem_univ z₀) (hJn 2)
  have hg : ∀ v w, Jc.symplecticForm hJco v (Jc w) = ⟪v, w⟫ := fun v w ↦ by simp [hJco]
  set y₀ := L (φ q)
  set S := chartCoord L ⁻¹' (univ ×ˢ φ.target)
  have hS : IsOpen S :=
    (isOpen_univ.prod (isOpen_extChartAt_target q)).preimage (contDiff_chartCoord L).continuous
  /- **Localization.** Near `z₀`, `u` lies in the open set `O` of points of the chart source with
  coordinates in `ball y₀ r`, so a punctured disc of radius `b₁ ≤ min r R` about `w₀` is mapped
  into it. -/
  set O : Set M := φ.source ∩ (fun x ↦ L (φ x)) ⁻¹' ball y₀ r
  have hO : O ∈ 𝓝 q :=
    ((L.continuous.comp_continuousOn (continuousOn_extChartAt q)).isOpen_inter_preimage
      (isOpen_extChartAt_source q) isOpen_ball).mem_nhds ⟨mem_extChartAt_source q, mem_ball_self hr⟩
  have hqw : Tendsto (fun w ↦ u (L' w)) (𝓝[≠] w₀) (𝓝 q) :=
    hq.comp (map_equivRealProdCLM_nhdsNE z₀).le
  obtain ⟨b, hb, hbO⟩ := Metric.mem_nhdsWithin_iff.1 (hqw hO)
  set b₁ := min b (min r R)
  have hb₁ : 0 < b₁ := lt_min hb (lt_min hr hR)
  have hb₁r : b₁ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hb₁R : b₁ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  have hpw {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : L' w ∈ ball z₀ R \ {z₀} :=
    mapsTo_equivRealProdCLM_ball_diff_singleton z₀ R ⟨ball_subset_ball hb₁R hw.1, hw.2⟩
  have hwO {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : u (L' w) ∈ O :=
    hbO ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
  /- **The coordinate expression** `v = L ∘ φ ∘ u ∘ L'` is a `C³` solution of the coordinate
  Floer equation on the punctured disc, with values in `closedBall y₀ r`. -/
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun w ↦ L (φ (u (L' w)))
  have hvK {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : v w ∈ closedBall y₀ r :=
    ball_subset_closedBall (hwO hw).2
  have hwK {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : (w, v w) ∈ closedBall (w₀, y₀) r :=
    (closedBall_prod_same _ _ _).subset
      ⟨ball_subset_closedBall (ball_subset_ball hb₁r hw.1), hvK hw⟩
  have hvchart {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) :=
    contDiffAt_and_fderiv_I_sub_eq_chartStructure (J := J) (Ks := K₀) (Kt := K₀) (L := L) ω
      (isOpen_ball.sdiff isClosed_singleton) hu hhol (hpw hw) (hwO hw).1
  have hv3 : ContDiffOn ℝ 3 v (ball w₀ b₁ \ {w₀}) := fun w hw ↦ (hvchart hw).1.contDiffWithinAt
  /- **Finite energy.** The energy density bounds `‖∂ₛv‖²`, so `‖∂ₛv‖²` is integrable on the
  disc. -/
  obtain ⟨_, -, _, -, -, -, hfin⟩ :=
    hω.exists_forall_norm_fderiv_one_sq_le_and_integrableOn (J := J) (Ks := K₀) q L
      (subset_univ _) (hJn 0).continuousOn (hXn 0).continuousOn (fun _ _ ↦ hJ₀)
      (hu.of_le (by norm_num)) hhol hint (isCompact_closedBall y₀ r) hyt
  have hvint : IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) (ball w₀ b₁) :=
    hfin b₁ hb₁R (hv3.of_le (by norm_num)) fun w hw ↦ ⟨(hwO hw).1, hvK hw⟩
  /- **The vector-space removal of singularities** fills `v` at `w₀` to a smooth map; its value
  there is `y₀`, the limit of `v`. -/
  obtain ⟨q', -, hlim, -, hvn, -⟩ := Floer.exists_contDiffOn_update_of_finite_energy (ℓ := ⊤)
    le_top hg one_half_pos hb₁ hS (contDiffOn_chartStructure (hJn ⊤))
    (contDiffOn_chartOneForm (hXn ⊤) (hXn ⊤)) (isCompact_closedBall y₀ r)
    (fun p hp ↦ hrS ((closedBall_prod_same _ _ _).subset
      ⟨ball_subset_closedBall (ball_subset_ball hb₁r hp.1), hp.2⟩))
    (fun p hp v ↦ chartStructure_apply_apply (hyt _ hp.2) v) hv3 (fun w hw ↦ (hvchart hw).2)
    (fun w hw ↦ hvK hw) (fun w hw ↦ htame _ (hwK hw)) hvint
  have hq' : q' = y₀ := tendsto_nhds_unique hlim
    ((L.continuous.continuousAt.comp (continuousAt_extChartAt q)).tendsto.comp hqw)
  subst hq'
  exact contMDiffAt_update_of_eq_chart q L hb₁ hvn (Function.update_self _ _ _)
    fun w hw ↦ ⟨(hwO hw).1, Function.update_of_ne hw.2 _ _⟩

open Classical in
/-- **Smooth removal of a finite-energy puncture in a closed manifold.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M` taming a smooth almost complex
structure `J₀`, uniformly tame with respect to an injective differentiable map `e : M → F` with
constant `c > 0`. Let `u` be `C¹` and `J₀`-holomorphic on a punctured disc `B_R(z₀) \ {z₀}` of
`ℝ × ℝ`, with integrable energy density `ρ = ω(∂ₛu, ∂ₜu)` on `B_R(z₀)`. Then `u` has a limit
`q ∈ M` at `z₀`, and updating `u` at `z₀` to `q` gives a smooth map on `B_R(z₀)`.

The filling is `J₀`-holomorphic at `z₀` too, by
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_ne`. -/
theorem IsNondegenerate.exists_contMDiffOn_update_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (Function.update u z₀ q) (ball z₀ R) := by
  -- Off the puncture, `u` is smooth by elliptic regularity.
  have hreg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (ball z₀ R \ {z₀}) :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀
      (isOpen_ball.sdiff isClosed_singleton) hu hhol
  have hreg3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}) :=
    hreg.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨q, hq, -⟩ := hω.exists_continuousOn_update_of_finite_energy J₀ hJ₀ he he_inj hc hJc hR
    hu hhol hint
  exact ⟨q, hq, contMDiffOn_update_of_contMDiffOn_diff_singleton isOpen_ball hreg
    (hω.contMDiffAt_update_of_tendsto J₀ hJ₀ hR hreg3 hhol hint hq)⟩

end Closed

end TauCeti.SmoothTwoForm
