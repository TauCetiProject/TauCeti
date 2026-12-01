/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Puncture
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Removal of finite-energy punctures of pseudoholomorphic maps in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, taming a smooth almost complex structure `J₀`, and let `u` be a
`J₀`-holomorphic map on a punctured disc `B_R(z₀) \ {z₀}` of `ℝ × ℝ`, written as the Floer
equation with zero perturbation, of finite energy `∫ ω(∂ₛu, ∂ₜu)`. This file proves that `u`
extends continuously across the puncture
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuousOn_update_of_finite_energy`). This is the
continuous part of the removal of singularities for pseudoholomorphic curves in a manifold, with no
condition on where the map takes its values; for a map into a symplectic vector space with compact
image it is `TauCeti.SymplecticForm.exists_continuousOn_update_of_finite_energy`.

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.Puncture`, sizes in `M` are measured through
an injective differentiable map `e : M → F`, such as a Whitney embedding, with respect to which
`J₀` is uniformly tame.

The proof localizes the map in a single chart and then applies the vector-space theorem.

* **A chart in which `J₀` is tamed by a constant form.** Around a limit point `q` of `u` at the
  puncture, read `J₀` in the chart of `M` at `q` and then in linear coordinates `L` on a Euclidean
  space `W` in which its value at `q` is an orthogonal complex structure `J_c`. Then the constant
  form `ω₀ = ⟪J_c ·, ·⟫` satisfies `ω₀(v, J_c w) = ⟪v, w⟫`, and it tames the structure read in
  the chart, with constant `1 / 2`, on a closed ball `K` about the image of `q`.
* **Decay.** By `IsNondegenerate.tendsto_norm_sub_sq_mul_floerEnergyDensity_nhdsNE`,
  `|z - z₀|² ρ(z) → 0` for the energy density `ρ`. Where the map lies in the chart, `ρ` controls the
  derivative of its coordinate expression `v`, so `|w - w₀| ‖dv(w)‖ → 0` there, in the complex
  coordinate `w` of the domain; and the images of small circles about the puncture are small
  (`IsNondegenerate.tendsto_norm_sub_mul_norm_fderiv_comp_nhdsNE`).
* **Localization.** On an annulus about the puncture mapped into the chart ball `K`, the energy
  and the scaled derivative of `v` are small, so the whole annulus has small image
  (`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_annulus_of_norm_sub_mul_norm_fderiv_le`).
  Starting from a small circle near `q`, an induction on the outer radius of the annulus
  (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo`) keeps every annulus about the puncture
  inside the chart, so a whole punctured disc is mapped into the chart.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold Real RealInnerProductSpace

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- The structure `J₀` read in the chart of `M` at `q`, at the chart coordinate `L⁻¹ y`, and
written in the linear coordinates `L : E ≃L[ℝ] W`. -/
private def chartStructure (J₀ : SmoothAlmostComplexStructure I M) (q : M) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E ≃L[ℝ] W) (y : W) : W →L[ℝ] W :=
  (L : E →L[ℝ] W) ∘L Floer.almostComplexInChartAt I q
    (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x) (0, L.symm y) ∘L (L.symm : W →L[ℝ] E)

section ChartStructure

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (J₀ : SmoothAlmostComplexStructure I M) (q : M) (L : E ≃L[ℝ] W)

private theorem chartStructure_apply (y v : W) :
    chartStructure J₀ q L y v = L (Floer.almostComplexInChartAt I q
      (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x) (0, L.symm y) (L.symm v)) :=
  (rfl)

private theorem chartStructure_apply_apply {y : W} (hy : L.symm y ∈ (extChartAt I q).target)
    (v : W) : chartStructure J₀ q L y (chartStructure J₀ q L y v) = -v := by
  simp only [chartStructure_apply, L.symm_apply_apply,
    Floer.almostComplexInChartAt_apply_apply hy, map_neg, L.apply_symm_apply]

private theorem contDiffOn_chartStructure :
    ContDiffOn ℝ 2 (chartStructure J₀ q L) (L.symm ⁻¹' (extChartAt I q).target) :=
  (contDiffOn_const.clm_comp (((Floer.contDiffOn_almostComplexInChartAt_const J₀ q
    (Q := ℝ × ℝ) (n := 2)).comp ((contDiff_const.prodMk contDiff_id).comp
      L.symm.contDiff).contDiffOn fun _ hy ↦ ⟨mem_univ _, hy⟩))).clm_comp contDiffOn_const

end ChartStructure

/-- **A chart in which `J₀` is tamed by a constant form.** Around every point `q` of a manifold,
the structure `J₀`, read in the chart at `q` and in suitable linear coordinates `L` on a Euclidean
space, is at the image of `q` an orthogonal complex structure `J_c`. On a closed ball about that
point, inside the chart, it is bounded and tamed with constant `1 / 2` by the constant form
`⟪J_c ·, ·⟫`. -/
private theorem exists_chartStructure_tames [I.Boundaryless]
    (J₀ : SmoothAlmostComplexStructure I M) (q : M) :
    ∃ (Jc : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (hJc : ∀ v w, ⟪Jc v, Jc w⟫ = ⟪v, w⟫)
      (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (r B : ℝ), 0 < r ∧
      closedBall (L (extChartAt I q q)) r ⊆ L.symm ⁻¹' (extChartAt I q).target ∧
      (∀ y ∈ closedBall (L (extChartAt I q q)) r, ‖chartStructure J₀ q L y‖ ≤ B) ∧
      ∀ y ∈ closedBall (L (extChartAt I q q)) r, ∀ v,
        1 / 2 * ‖v‖ ^ 2 ≤ Jc.symplecticForm hJc v (chartStructure J₀ q L y v) := by
  set φ := extChartAt I q
  have hq : φ q ∈ φ.target := mem_extChartAt_target q
  let A : AlmostComplexStructure E :=
    ⟨(Floer.almostComplexInChartAt I q (fun (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x)
      (0, φ q)).toLinearMap, LinearMap.ext fun v ↦ by
        simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.neg_apply,
          LinearMap.id_apply] using Floer.almostComplexInChartAt_apply_apply hq (0 : ℝ × ℝ) v⟩
  obtain ⟨Jc, hJc, L, hL⟩ := A.exists_continuousLinearEquiv_euclideanSpace_conj
  set f := chartStructure J₀ q L
  set y₀ := L (φ q)
  -- At `y₀` the structure in the chart is `J_c`.
  have hcenter (v) : f y₀ v = Jc v := by
    rw [chartStructure_apply, L.symm_apply_apply]
    -- `A` is, by definition, the structure read in the chart at `φ q`.
    exact (hL (L.symm v)).trans (by rw [L.apply_symm_apply])
  have hopen : IsOpen (L.symm ⁻¹' φ.target) :=
    (isOpen_extChartAt_target q).preimage L.symm.continuous
  have hy₀ : y₀ ∈ L.symm ⁻¹' φ.target := by simpa [y₀] using hq
  have hcont : ContinuousAt f y₀ :=
    (contDiffOn_chartStructure J₀ q L).continuousOn.continuousAt (hopen.mem_nhds hy₀)
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ L.symm ⁻¹' φ.target ∧ dist (f y) (f y₀) < 1 / 2 :=
    Filter.Eventually.and (hopen.mem_nhds hy₀) (Metric.tendsto_nhds.1 hcont (1 / 2) one_half_pos)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  refine ⟨Jc, hJc, L, r, ‖f y₀‖ + 1, hr, fun y hy ↦ (hsub hy).1, fun y hy ↦ ?_,
    fun y hy v ↦ ?_⟩
  · have h := (hsub hy).2
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (f y) (f y₀)]
  · -- `⟪J_c v, f y v⟫ = ‖v‖² + ⟪J_c v, (f y - f y₀) v⟫`, and the error term is at most `‖v‖² / 2`.
    have h := (hsub hy).2
    rw [dist_eq_norm] at h
    have hJv : ‖Jc v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hJc]
    have herr : |⟪Jc v, (f y - f y₀) v⟫| ≤ ‖v‖ * (1 / 2 * ‖v‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hJv]
      gcongr
      exact ((f y - f y₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
    have hsplit : Jc.symplecticForm hJc v (f y v) = ‖v‖ ^ 2 + ⟪Jc v, (f y - f y₀) v⟫ := by
      rw [AlmostComplexStructure.symplecticForm_apply, sub_apply, hcenter,
        inner_sub_right, hJc, real_inner_self_eq_norm_sq]
      ring
    rw [hsplit]
    nlinarith [neg_abs_le ⟪Jc v, (f y - f y₀) v⟫]

omit [FiniteDimensional ℝ E] in
/-- **A pseudoholomorphic map read in a chart, in the complex coordinate.** Let `u` be `C³` and
`J₀`-holomorphic on an open set `U` of `ℝ × ℝ`, and let `w ∈ ℂ` have real coordinates in `U`, with
`u` there in the source of the chart at `q`. Then the coordinate expression
`v = L ∘ φ ∘ u ∘ equivRealProdCLM` of `u`, for the chart `φ` at `q` and linear coordinates `L`, is
`C³` at `w` and solves `∂ₜv = J(v) ∂ₛv` there, for the structure `J = chartStructure J₀ q L`. -/
private theorem contDiffAt_and_fderiv_I_eq_chartStructure [FiniteDimensional ℝ E] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) (q : M) (L : E ≃L[ℝ] W) {u : ℝ × ℝ → M}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hhol : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    {w : ℂ} (hw : equivRealProdCLM w ∈ U) (hwq : u (equivRealProdCLM w) ∈ (extChartAt I q).source) :
    ContDiffAt ℝ 3 (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w ∧
      fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w Complex.I =
        chartStructure J₀ q L (L (extChartAt I q (u (equivRealProdCLM w))))
          (fderiv ℝ (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) w 1) := by
  set U' := U ∩ u ⁻¹' (extChartAt I q).source
  have hU' : IsOpen U' := hu.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source q)
  obtain ⟨hcd, heq⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub
    (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ x ↦ J₀.almostComplexStructureAt x) hU'
    (hu.mono inter_subset_left) (by norm_num) (fun _ hz ↦ hz.2) fun z hz ↦ hhol z hz.1
  have hzU' : equivRealProdCLM w ∈ U' := ⟨hw, hwq⟩
  have hcomp : (fun w ↦ L (extChartAt I q (u (equivRealProdCLM w)))) =
      (L ∘ (extChartAt I q ∘ u)) ∘ equivRealProdCLM := rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact (L.contDiff.contDiffAt.comp _ (hcd.contDiffAt (hU'.mem_nhds hzU'))).comp w
      equivRealProdCLM.contDiff.contDiffAt
  · have h := heq _ hzU'
    simp only [hamiltonianOneFormInChartAt_stdComplexLineReal,
      hamiltonianOneFormInChartAt_stdComplexLineImag, hamiltonianVectorFieldInChartAt_zero,
      Pi.zero_apply, sub_zero] at h
    rw [hcomp, fderiv_comp_equivRealProdCLM_I, fderiv_comp_equivRealProdCLM_one, L.comp_fderiv,
      chartStructure_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
    -- The structure read in the chart does not depend on the domain point.
    have hJ0 := (Floer.almostComplexInChartAt_comp (I := I) (α := q)
      (J := fun (_ : Unit) x ↦ J₀.almostComplexStructureAt x) (fun (_ : ℝ × ℝ) ↦ ())
        (equivRealProdCLM w, extChartAt I q (u (equivRealProdCLM w)))).trans
      (Floer.almostComplexInChartAt_comp (J := fun (_ : Unit) x ↦ J₀.almostComplexStructureAt x)
        (fun (_ : ℝ × ℝ) ↦ ()) (0, extChartAt I q (u (equivRealProdCLM w)))).symm
    rw [Function.comp_apply, hJ0] at h
    exact congrArg L h

/-- **Separation through an injective map.** If `X` is compact and `e : X → Y` is continuous and
injective, then the points of `X` mapped by `e` close enough to the image of a closed set `S` lie
in any open set `O` containing `S`. -/
private theorem exists_pos_forall_dist_lt_mem_of_subset {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetricSpace Y] {e : X → Y} (hecont : Continuous e) (he_inj : Injective e)
    {S O : Set X} (hS : IsClosed S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ ε > 0, ∀ x y, y ∈ S → dist (e x) (e y) < ε → x ∈ O := by
  -- Apply the Lebesgue number of the open cover `{O, Sᶜ}`.
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_dist_lt_exists_mem hecont he_inj
    (W := fun b : Bool ↦ bif b then O else Sᶜ) (fun b ↦ by cases b <;> simp [hO, hS.isOpen_compl])
    fun x _ ↦ by
      by_cases hx : x ∈ S
      · exact mem_iUnion.2 ⟨true, hSO hx⟩
      · exact mem_iUnion.2 ⟨false, hx⟩
  refine ⟨ε, hε, fun x y hy hxy ↦ ?_⟩
  obtain ⟨b, hxb, hyb⟩ := h x y hxy
  cases b
  · exact absurd hy hyb
  · exact hxb

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] in
/-- The points of the chart source at `q` whose coordinates, in linear coordinates `L`, lie in a
closed ball inside the chart target form a closed set. -/
private theorem isClosed_extChartAt_source_inter_preimage_closedBall [T2Space M] (q : M)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W] (L : E ≃L[ℝ] W) {y₀ : W}
    {ρ : ℝ} (hρ : closedBall y₀ ρ ⊆ L.symm ⁻¹' (extChartAt I q).target) :
    IsClosed ((extChartAt I q).source ∩ (fun x ↦ L (extChartAt I q x)) ⁻¹' closedBall y₀ ρ) := by
  set φ := extChartAt I q
  have hmaps : MapsTo L.symm (closedBall y₀ ρ) φ.target := hρ
  have hSeq : φ.source ∩ (fun x ↦ L (φ x)) ⁻¹' closedBall y₀ ρ =
      (φ.symm ∘ L.symm) '' closedBall y₀ ρ := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      exact ⟨L (φ x), hxb, by simp [φ.left_inv hx]⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨φ.map_target (hmaps hy), ?_⟩
      simpa [φ.right_inv (hmaps hy)] using hy
  rw [hSeq]
  exact ((isCompact_closedBall y₀ ρ).image_of_continuousOn
    ((continuousOn_extChartAt_symm q).comp L.symm.continuous.continuousOn hmaps)).isClosed

/-- **The energy density bounds the derivative in a chart.** On a compact set `D` of the domain,
where a `J₀`-holomorphic map `u` lies in the chart `φ` at `q` with coordinates, in linear
coordinates `L`, in a compact set `K` inside the chart, its coordinate expression satisfies
`‖∂ₛ(L ∘ φ ∘ u)‖² ≤ A ρ + B` for the energy density `ρ`. -/
private theorem IsNondegenerate.exists_forall_norm_fderiv_chart_sq_le
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) (q : M)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : E ≃L[ℝ] W) {K : Set W}
    (hK : IsCompact K) (hKt : K ⊆ L.symm ⁻¹' (extChartAt I q).target) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, z ∈ D → u z ∈ (extChartAt I q).source →
      L (extChartAt I q (u z)) ∈ K → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap →
      ‖fderiv ℝ (fun z ↦ L (extChartAt I q (u z))) z stdComplexLineReal‖ ^ 2 ≤
        A * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z + B := by
  set φ := extChartAt I q
  set KE := L.symm '' K
  have hKE : IsCompact KE := hK.image L.symm.continuous
  have hKEt : KE ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hKt hy
  have hπ : MapsTo (fun p : (Unit × (ℝ × ℝ)) × E ↦ (p.1.2, p.2)) ((univ ×ˢ D) ×ˢ KE) (D ×ˢ KE) :=
    fun p hp ↦ ⟨hp.1.2, hp.2⟩
  have hX0 : ContinuousOn (ω.hamiltonianVectorFieldInChartAt q (fun (_ : ℝ × ℝ) (_ : M) ↦ 0))
      (D ×ˢ KE) := by
    rw [hamiltonianVectorFieldInChartAt_zero]
    exact continuousOn_const
  obtain ⟨Ac, hAc, Bc, hBc, hcmp⟩ := hω.exists_forall_norm_fderiv_extChartAt_comp_sq_le
    (J := fun (_ : Unit) (_ : ℝ × ℝ) x ↦ J₀.almostComplexStructureAt x)
    (Ks := fun _ _ _ ↦ 0) (Kt := fun _ _ _ ↦ 0) q isCompact_univ hD hKE
    hKEt (Floer.continuousOn_almostComplexInChartAt_uncurry_const
      ((Floer.contDiffOn_almostComplexInChartAt_const J₀ q (Q := ℝ × ℝ) (n := 0)).continuousOn.mono
        fun p (hp : p ∈ D ×ˢ KE) ↦ ⟨mem_univ _, hKEt hp.2⟩) hπ)
    (continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const hX0 hπ) fun _ _ _ _ _ _ ↦ hJ₀ _
  set Lc : ℝ := ‖L.toContinuousLinearMap‖
  refine ⟨Lc ^ 2 * Ac, by positivity, Lc ^ 2 * Bc, by positivity,
    fun u z hz hus huK hmd hhol ↦ ?_⟩
  have h := hcmp (p := ()) (mem_univ _) hz hus ⟨L (φ (u z)), huK, L.symm_apply_apply _⟩ hmd hhol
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
    _ ≤ Lc ^ 2 * (Ac * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z + Bc) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- **Constants for the localization.** For `r > 0`, `B ≥ 0` and `δ > 0` there are `η > 0` and
`0 < ε ≤ δ` such that the bound of the neck estimate, with tameness constant `1 / 2`, bound `B` on
the structure, bound `η` on the scaled derivative and energy below `ε`, is at most `r / 4`. -/
private theorem exists_pos_neck_bound_le {r B δ : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ η > 0, ∃ ε > 0, ε ≤ δ ∧ ∀ E' < ε, 6 * (π + 1) * η +
      2 * ((1 + B) * (2 * π + (1 + B) ^ 2 / (1 / 2)) * √(32 * E' / π)) ≤ r / 4 := by
  set C₁ : ℝ := (1 + B) * (2 * π + (1 + B) ^ 2 / (1 / 2))
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨r / (48 * (π + 1)), by positivity, min δ (π / 32 * (r / (16 * C₁)) ^ 2),
    lt_min hδ (by positivity), min_le_left _ _, fun E' hE' ↦ ?_⟩
  have h1 : 6 * (π + 1) * (r / (48 * (π + 1))) = r / 8 := by
    field_simp
    ring
  have h3 : 32 * E' / π ≤ (r / (16 * C₁)) ^ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [min_le_right δ (π / 32 * (r / (16 * C₁)) ^ 2)]
  have h2 : C₁ * √(32 * E' / π) ≤ r / 16 := by
    calc C₁ * √(32 * E' / π) ≤ C₁ * (r / (16 * C₁)) := by
          gcongr
          exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
      _ = r / 16 := by field_simp
  linarith

section Closed

variable [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The main step of `IsNondegenerate.exists_continuousOn_update_of_finite_energy`: the limit at
the puncture exists. -/
private theorem IsNondegenerate.exists_tendsto_nhdsNE_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) := by
  /- **Setup.** The domain is read in the complex coordinate `w`, with `z = L' w` and
  `w₀ = L'⁻¹ z₀`; Euclidean discs about `w₀` lie in the sup-norm discs about `z₀`. -/
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w₀ := L'.symm z₀
  have hmap : map L' (𝓝[≠] w₀) = 𝓝[≠] z₀ := by
    simpa [w₀] using L'.toHomeomorph.map_punctured_nhds_eq w₀
  have hL'sub (w : ℂ) : L' w - z₀ = L' (w - w₀) := by simp [w₀, L', map_sub]
  have hle₁ (w : ℂ) : ‖L' w - z₀‖ ≤ ‖w - w₀‖ := by
    have h := norm_le_norm_equivRealProdCLM_symm (L' (w - w₀))
    rwa [L'.symm_apply_apply, ← hL'sub] at h
  have hle₂ (w : ℂ) : ‖w - w₀‖ ≤ 2 * ‖L' w - z₀‖ := by
    have h := norm_equivRealProdCLM_symm_le_two_mul (L' (w - w₀))
    rwa [L'.symm_apply_apply, ← hL'sub] at h
  have hpunct {b : ℝ} (hb : b ≤ R) {w : ℂ} (hw : w ∈ ball w₀ b \ {w₀}) :
      L' w ∈ ball z₀ R \ {z₀} := by
    refine ⟨?_, fun h ↦ hw.2 ?_⟩
    · rw [mem_ball, dist_eq_norm]
      exact (hle₁ w).trans_lt ((mem_ball_iff_norm.1 hw.1).trans_le hb)
    · simpa [w₀] using congrArg L'.symm (mem_singleton_iff.1 h)
  -- A limit point `q` of `u` at the puncture, and the chart at `q`.
  obtain ⟨q, hq⟩ := exists_clusterPt_of_compactSpace (map u (𝓝[≠] z₀))
  obtain ⟨Jc, hJco, L, r, B, hr, hrsub, hB, htame⟩ := exists_chartStructure_tames J₀ q
  set φ := extChartAt I q
  set ω₀ := Jc.symplecticForm hJco
  have hg : ∀ v w, ω₀ v (Jc w) = ⟪v, w⟫ := fun v w ↦ by simp [ω₀, hJco]
  set y₀ := L (φ q)
  set JW := chartStructure J₀ q L
  have hWo : IsOpen (L.symm ⁻¹' φ.target) :=
    (isOpen_extChartAt_target q).preimage L.symm.continuous
  have hJWsq : ∀ y ∈ closedBall y₀ r, ∀ v, JW y (JW y v) = -v :=
    fun y hy v ↦ chartStructure_apply_apply J₀ q L (hrsub hy) v
  obtain ⟨δ, hδ, hneck⟩ :=
    SymplecticForm.exists_pos_forall_norm_sub_le_annulus_of_norm_sub_mul_norm_fderiv_le hg hWo
      (contDiffOn_chartStructure J₀ q L) (isCompact_closedBall y₀ r) hrsub hJWsq
  /- **The chart pieces of `M`.** `S ρ` and `O ρ` are the points of the chart source whose
  coordinates lie in the closed and the open ball of radius `ρ` about `y₀`. -/
  set ψ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ L (φ x)
  set S : ℝ → Set M := fun ρ ↦ φ.source ∩ ψ ⁻¹' closedBall y₀ ρ
  set O : ℝ → Set M := fun ρ ↦ φ.source ∩ ψ ⁻¹' ball y₀ ρ
  have hOopen (ρ : ℝ) : IsOpen (O ρ) :=
    (L.continuous.comp_continuousOn (continuousOn_extChartAt q)).isOpen_inter_preimage
      (isOpen_extChartAt_source q) isOpen_ball
  have hScl {ρ : ℝ} (hρ : ρ ≤ r) : IsClosed (S ρ) :=
    isClosed_extChartAt_source_inter_preimage_closedBall q L
      fun y hy ↦ hrsub (closedBall_subset_closedBall hρ hy)
  have hSO {ρ ρ' : ℝ} (h : ρ < ρ') : S ρ ⊆ O ρ' := fun x hx ↦ ⟨hx.1, closedBall_subset_ball h hx.2⟩
  have hOS {ρ ρ' : ℝ} (h : ρ ≤ ρ') : O ρ ⊆ S ρ' :=
    fun x hx ↦ ⟨hx.1, ball_subset_closedBall.trans (closedBall_subset_closedBall h) hx.2⟩
  have hOO {ρ ρ' : ℝ} (h : ρ ≤ ρ') : O ρ ⊆ O ρ' := fun x hx ↦ ⟨hx.1, ball_subset_ball h hx.2⟩
  /- **The coordinate expression** `v = L ∘ φ ∘ u ∘ L'` is `C³` and `J`-holomorphic where `u`
  lies in the chart, for the structure `J = chartStructure J₀ q L` read in the chart. -/
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun w ↦ L (φ (u (L' w)))
  have hvchart {w : ℂ} (hw : w ∈ ball w₀ R \ {w₀}) (hwS : u (L' w) ∈ φ.source) :
      ContDiffAt ℝ 3 v w ∧ fderiv ℝ v w Complex.I = JW (v w) (fderiv ℝ v w 1) :=
    contDiffAt_and_fderiv_I_eq_chartStructure ω J₀ q L (isOpen_ball.sdiff isClosed_singleton) hu
      hhol (hpunct le_rfl hw) hwS
  /- **The energy density bounds the derivative of `v`.** In the chart, on the compact set of
  coordinates `L⁻¹ (closedBall y₀ r)`, `‖∂ₛ(φ ∘ u)‖² ≤ A ρ + B'` for the energy density `ρ`. -/
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u
  have hρ0 {z : ℝ × ℝ} (hz : z ∈ ball z₀ R \ {z₀}) : 0 ≤ ρ z :=
    floerEnergyDensity_nonneg hω (hJ₀ _) (hhol z hz)
  obtain ⟨Ac, hAc, Bc, hBc, hcmp⟩ := hω.exists_forall_norm_fderiv_chart_sq_le J₀ hJ₀ q L
    (isCompact_closedBall y₀ r) hrsub (isCompact_closedBall z₀ R)
  set g : ℂ → ℝ := fun w ↦ Ac * ρ (L' w) + Bc
  have hbound {w : ℂ} (hw : w ∈ ball w₀ R \ {w₀}) (hwS : u (L' w) ∈ S r) :
      ‖fderiv ℝ v w 1‖ ^ 2 ≤ g w := by
    have hz := hpunct le_rfl hw
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (L' w) :=
      (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
    have hv : v = (fun z ↦ L (φ (u z))) ∘ L' := rfl
    rw [hv, fderiv_comp_equivRealProdCLM_one]
    exact hcmp (ball_subset_closedBall hz.1) hwS.1 hwS.2 hmd (hhol _ hz)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀ (mem_closedBall_self hr.le))
  /- **Decay of the scaled derivative.** Since `|z - z₀|² ρ(z) → 0`, where `u` lies in the chart,
  `|w - w₀| ‖dv(w)‖ → 0`. -/
  have hscaled {η : ℝ} (hη : 0 < η) : ∀ᶠ w in 𝓝[≠] w₀, w ∈ ball w₀ R \ {w₀} →
      u (L' w) ∈ S r → ‖w - w₀‖ * ‖fderiv ℝ v w‖ ≤ η := by
    have hdecay : Tendsto (fun w ↦ ‖L' w - z₀‖ ^ 2 * ρ (L' w)) (𝓝[≠] w₀) (𝓝 0) := by
      have h := hω.tendsto_norm_sub_sq_mul_floerEnergyDensity_nhdsNE J₀ hJ₀ he he_inj hc hJc hR
        hu hhol hint
      rw [← hmap] at h
      exact tendsto_map'_iff.1 h
    have hsq : Tendsto (fun w ↦ ‖w - w₀‖ ^ 2) (𝓝[≠] w₀) (𝓝 0) := by
      have h : Continuous fun w : ℂ ↦ ‖w - w₀‖ ^ 2 := by fun_prop
      simpa using (h.tendsto w₀).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun w ↦ Ac * (4 * (‖L' w - z₀‖ ^ 2 * ρ (L' w))) + Bc * ‖w - w₀‖ ^ 2)
        (𝓝[≠] w₀) (𝓝 0) := by
      simpa using ((hdecay.const_mul 4).const_mul Ac).add (hsq.const_mul Bc)
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < (η / (1 + B)) ^ 2))]
      with w hgw hw hwS
    have h4 : ‖w - w₀‖ ^ 2 ≤ 4 * ‖L' w - z₀‖ ^ 2 := by
      nlinarith [hle₂ w, norm_nonneg (w - w₀), norm_nonneg (L' w - z₀)]
    have hsq' : (‖w - w₀‖ * ‖fderiv ℝ v w 1‖) ^ 2 < (η / (1 + B)) ^ 2 := by
      calc (‖w - w₀‖ * ‖fderiv ℝ v w 1‖) ^ 2 = ‖w - w₀‖ ^ 2 * ‖fderiv ℝ v w 1‖ ^ 2 := by ring
        _ ≤ ‖w - w₀‖ ^ 2 * g w := by gcongr; exact hbound hw hwS
        _ = Ac * (‖w - w₀‖ ^ 2 * ρ (L' w)) + Bc * ‖w - w₀‖ ^ 2 := by ring
        _ ≤ Ac * (4 * (‖L' w - z₀‖ ^ 2 * ρ (L' w))) + Bc * ‖w - w₀‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right h4 (hρ0 (hpunct le_rfl hw))
            exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hAc) _
        _ < (η / (1 + B)) ^ 2 := hgw
    have hlt : ‖w - w₀‖ * ‖fderiv ℝ v w 1‖ < η / (1 + B) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq'
    have hop : ‖fderiv ℝ v w‖ ≤ (1 + B) * ‖fderiv ℝ v w 1‖ :=
      (fderiv ℝ v w).norm_le_of_apply_I_eq (hvchart hw hwS.1).2 (hB _ hwS.2) le_rfl
    calc ‖w - w₀‖ * ‖fderiv ℝ v w‖ ≤ ‖w - w₀‖ * ((1 + B) * ‖fderiv ℝ v w 1‖) := by gcongr
      _ = (1 + B) * (‖w - w₀‖ * ‖fderiv ℝ v w 1‖) := by ring
      _ ≤ (1 + B) * (η / (1 + B)) := by gcongr
      _ = η := by field_simp
  /- **Small energy near the puncture.** The bound `g` of `‖∂ₛv‖²` is integrable near `w₀`, so
  its integral over small discs about `w₀` tends to `0`. -/
  have hgint : IntegrableOn g (ball w₀ R) := by
    have h1 : IntegrableOn (fun w ↦ ρ (L' w)) (ball w₀ R) :=
      ((volume_preserving_equiv_real_prod.integrableOn_comp_preimage
        measurableEquivRealProd.measurableEmbedding).2 hint).mono_set fun w hw ↦
          (mem_ball_iff_norm.2 ((hle₁ w).trans_lt (mem_ball_iff_norm.1 hw)) : L' w ∈ ball z₀ R)
    exact (h1.const_mul Ac).add (integrableOn_const (C := Bc) measure_ball_lt_top.ne)
  have hg0 {b : ℝ} (hb : b ≤ R) : ∀ᵐ w ∂volume.restrict (ball w₀ b), 0 ≤ g w := by
    have hne : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ ({w₀} : Set ℂ)ᶜ :=
      compl_mem_ae_iff.2 (measure_singleton w₀)
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with w hw hw'
    have := hρ0 (hpunct hb ⟨hw, hw'⟩)
    positivity
  -- The energy of `v` over an annulus about `w₀` mapped into the chart is at most `∫ g` over a
  -- disc containing it.
  have henergy {a b' b : ℝ} (hb : b ≤ R) (ha : 0 < a) (hb' : b' < b)
      (hA : ∀ z, a ≤ ‖z - w₀‖ → ‖z - w₀‖ ≤ b' → u (L' z) ∈ S r) :
      ∫ z in {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ b'}, ‖fderiv ℝ v z 1‖ ^ 2 ≤
        ∫ w in ball w₀ b, g w := by
    have hAsub : {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ b'} ⊆ ball w₀ b \ {w₀} :=
      setOf_le_norm_sub_le_subset_ball_sdiff_singleton ha hb'
    have hAm : MeasurableSet {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ b'} :=
      (isCompact_setOf_le_norm_sub_le w₀ a b').isClosed.measurableSet
    calc ∫ z in {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ b'}, ‖fderiv ℝ v z 1‖ ^ 2
        ≤ ∫ z in {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ b'}, g z :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (hgint.mono_set (hAsub.trans (sdiff_subset.trans (ball_subset_ball hb))))
            ((ae_restrict_iff' hAm).2 (Eventually.of_forall fun z hz ↦
              hbound ⟨ball_subset_ball hb (hAsub hz).1, (hAsub hz).2⟩ (hA z hz.1 hz.2)))
      _ ≤ ∫ w in ball w₀ b, g w :=
          setIntegral_mono_set (hgint.mono_set (ball_subset_ball hb)) (hg0 hb)
            (hAsub.trans sdiff_subset).eventuallySubset
  have hgsmall : Tendsto (fun b ↦ ∫ w in ball w₀ b, g w ∂volume.restrict (ball w₀ R)) (𝓝 0)
      (𝓝 0) := MeasureTheory.IntegrableOn.tendsto_setIntegral_ball_nhds_zero hgint w₀
  have hgrestrict {b : ℝ} (hb : b ≤ R) :
      ∫ w in ball w₀ b, g w ∂volume.restrict (ball w₀ R) = ∫ w in ball w₀ b, g w := by
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 (ball_subset_ball hb)]
  /- **Small circles have small image in `M`**, measured through `e`: by
  `IsNondegenerate.tendsto_norm_sub_mul_norm_fderiv_comp_nhdsNE`. -/
  have hmd {w : ℂ} (hw : w ∈ ball w₀ R \ {w₀}) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (L' w) :=
    (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hpunct le_rfl hw))
  have hcirc : Tendsto (fun ρ ↦ diam ((fun w ↦ e (u (L' w))) '' sphere w₀ ρ)) (𝓝[>] 0)
      (𝓝 0) := by
    refine tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto ?_ ?_
    · filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds w₀ hR) {w₀}] with w hw
      exact (mdifferentiableAt_iff_differentiableAt.1 ((he _).comp _ (hmd hw))).comp w
        L'.differentiableAt
    · have h := hω.tendsto_norm_sub_mul_norm_fderiv_comp_nhdsNE J₀ hJ₀ he he_inj hc hJc hR hu
        hhol hint
      rw [← hmap] at h
      have h' := (tendsto_map'_iff.1 h).const_mul (2 * ‖(L' : ℂ →L[ℝ] ℝ × ℝ)‖)
      rw [mul_zero] at h'
      refine squeeze_zero (fun _ ↦ by positivity) (fun w ↦ ?_) h'
      have hfd : fderiv ℝ (fun w ↦ e (u (L' w))) w =
          (fderiv ℝ (e ∘ u) (L' w)).comp (L' : ℂ →L[ℝ] ℝ × ℝ) :=
        L'.comp_right_fderiv (f := e ∘ u)
      rw [hfd]
      calc ‖w - w₀‖ * ‖(fderiv ℝ (e ∘ u) (L' w)).comp (L' : ℂ →L[ℝ] ℝ × ℝ)‖
          ≤ (2 * ‖L' w - z₀‖) * (‖fderiv ℝ (e ∘ u) (L' w)‖ * ‖(L' : ℂ →L[ℝ] ℝ × ℝ)‖) :=
            mul_le_mul (hle₂ w) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
              (by positivity)
        _ = 2 * ‖(L' : ℂ →L[ℝ] ℝ × ℝ)‖ * (‖L' w - z₀‖ * ‖fderiv ℝ (e ∘ u) (L' w)‖) := by ring
  /- **Separation.** Points of `M` close, through `e`, to a point of `S (r / 8)` lie in
  `O (r / 4)`. -/
  obtain ⟨εe, hεe, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset hecont he_inj
    (hScl (ρ := r / 8) (by linarith)) (hOopen (r / 4)) (hSO (by linarith))
  /- **Constants.** An annulus of energy below `εE`, on which the scaled derivative is at most
  `η₀`, has image of diameter at most `r / 4`. -/
  obtain ⟨η₀, hη₀, εE, hεE, hεEδ, hdiam⟩ := exists_pos_neck_bound_le hr hB0 hδ
  -- **The radius.** Below `b₁` the scaled derivative, the circles and the energy are small.
  obtain ⟨b₂, hb₂, hb₂s⟩ := Metric.mem_nhdsWithin_iff.1 (hscaled hη₀)
  obtain ⟨b₃, hb₃, hb₃s⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (hcirc.eventually (gt_mem_nhds hεe))
  obtain ⟨b₄, hb₄, hb₄s⟩ := Metric.eventually_nhds_iff.1 (hgsmall.eventually (gt_mem_nhds hεE))
  set b₁ := min (min R b₂) (min b₃ b₄) / 2
  have hm : 0 < min (min R b₂) (min b₃ b₄) := lt_min (lt_min hR hb₂) (lt_min hb₃ hb₄)
  have hb₁ : 0 < b₁ := half_pos hm
  have hb₁m : b₁ < min (min R b₂) (min b₃ b₄) := half_lt_self hm
  have hb₁R : b₁ < R := hb₁m.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hb₁₂ : b₁ < b₂ := hb₁m.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hb₁₃ : b₁ < b₃ := hb₁m.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb₁₄ : b₁ < b₄ := hb₁m.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hEb₁ : ∫ w in ball w₀ b₁, g w < εE := by
    rw [← hgrestrict hb₁R.le]
    exact hb₄s (by rwa [Real.dist_eq, sub_zero, abs_of_pos hb₁])
  have hpw {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : w ∈ ball w₀ R \ {w₀} :=
    ⟨ball_subset_ball hb₁R.le hw.1, hw.2⟩
  /- **Localization.** Every point of the punctured disc of radius `b₁` is mapped into
  `S (3 r / 8)`: start from a point `w₁` closer to `w₀`, mapped near `q`, whose circle is mapped
  into `O (r / 4)`, and induct on the outer radius of the annulus about `w₀` from it. -/
  have hloc (w : ℂ) (hw : w ∈ ball w₀ b₁ \ {w₀}) : u (L' w) ∈ S (3 * r / 8) := by
    have hwpos : 0 < ‖w - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2)
    have hwb : ‖w - w₀‖ < b₁ := mem_ball_iff_norm.1 hw.1
    have hfreq : ∃ᶠ w' in 𝓝[≠] w₀, u (L' w') ∈ O (r / 8) := by
      have h1 := hq.frequently ((hOopen (r / 8)).mem_nhds
        ⟨mem_extChartAt_source q, mem_ball_self (by positivity)⟩)
      rw [Filter.frequently_map, ← hmap, Filter.frequently_map] at h1
      exact h1
    have hev : ∀ᶠ w' in 𝓝[≠] w₀, w' ∈ ball w₀ ‖w - w₀‖ ∧ w' ≠ w₀ :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w₀ hwpos))
        self_mem_nhdsWithin
    obtain ⟨w₁, hw₁O, hw₁b, hw₁ne⟩ := (hfreq.and_eventually hev).exists
    set a := ‖w₁ - w₀‖
    have ha : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hw₁ne)
    have haw : a < ‖w - w₀‖ := mem_ball_iff_norm.1 hw₁b
    have hann {z : ℂ} (hz₁ : a ≤ ‖z - w₀‖) (hz₂ : ‖z - w₀‖ ≤ ‖w - w₀‖) :
        z ∈ ball w₀ b₁ \ {w₀} :=
      setOf_le_norm_sub_le_subset_ball_sdiff_singleton ha hwb ⟨hz₁, hz₂⟩
    refine mapsTo_setOf_le_norm_sub_le_of_forall_mapsTo (f := u ∘ L') (O := O (r / 2))
      (S := S (3 * r / 8)) ha.le (hOopen _) (hScl (by linarith)) (hSO (by linarith))
      (hu.continuousOn.comp L'.continuous.continuousOn fun z hz ↦
        hpunct le_rfl (hpw (hann hz.1 hz.2))) (fun z hz ↦ ?_) (fun ρ' hρ' hmapsO z hz ↦ ?_)
      ⟨haw.le, le_rfl⟩
    · -- The circle of radius `a` has small image through `e`, so it is mapped into `O (r / 4)`.
      have hsph : sphere w₀ a ⊆ ball w₀ b₁ \ {w₀} := fun z' hz' ↦
        hann (mem_sphere_iff_norm.1 hz').ge ((mem_sphere_iff_norm.1 hz').trans_le haw.le)
      have hcontS : ContinuousOn (fun w ↦ e (u (L' w))) (sphere w₀ a) :=
        hecont.comp_continuousOn (hu.continuousOn.comp L'.continuous.continuousOn
          fun z' hz' ↦ hpunct le_rfl (hpw (hsph hz')))
      refine hOO (by linarith) (hsep _ _ (hOS le_rfl hw₁O) ?_)
      exact (dist_le_diam_of_mem ((isCompact_sphere w₀ a).image_of_continuousOn
        hcontS).isBounded (mem_image_of_mem _ (mem_sphere_iff_norm.2 hz))
        (mem_image_of_mem _ (mem_sphere_iff_norm.2 rfl))).trans_lt
        (hb₃s ⟨ha, (haw.trans hwb).trans hb₁₃⟩)
    · -- An annulus mapped into `O (r / 2)` has image within `r / 4` of `v w₁`.
      have haρ : a ≤ ρ' := hz.1.trans hz.2
      have hA {z' : ℂ} (hz' : z' ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ'}) :
          z' ∈ ball w₀ b₁ \ {w₀} ∧ u (L' z') ∈ S r :=
        ⟨hann hz'.1 (hz'.2.trans hρ'), hOS (by linarith) (hmapsO hz')⟩
      have hE' := (henergy hb₁R.le ha (hρ'.trans_lt hwb) fun z' h1 h2 ↦
        (hA ⟨h1, h2⟩).2).trans_lt hEb₁
      have hd := hneck (u := v) (z₀ := w₀) (a := a) (b := ρ') (c := 1 / 2) (M := B) (η := η₀) ha
        one_half_pos (fun z' hz' ↦ (hvchart (hpw (hA hz').1) (hA hz').2.1).1)
        (fun z' hz' ↦ (hvchart (hpw (hA hz').1) (hA hz').2.1).2)
        (fun z' hz' ↦ htame _ (hA hz').2.2) (fun z' hz' ↦ hB _ (hA hz').2.2)
        (fun z' hz' ↦ (hA hz').2.2) (hE'.trans_le hεEδ)
        (fun z' hz' ↦ hb₂s ⟨ball_subset_ball hb₁₂.le (hA hz').1.1, (hA hz').1.2⟩
          (hpw (hA hz').1) (hA hz').2) z hz w₁ ⟨le_rfl, haρ⟩
      refine ⟨(hmapsO hz).1, ?_⟩
      have h1 := hdiam _ hE'
      have h2 : ‖v w₁ - y₀‖ < r / 8 := mem_ball_iff_norm.1 hw₁O.2
      rw [mem_preimage, Function.comp_apply, mem_closedBall_iff_norm]
      calc ‖v z - y₀‖ ≤ ‖v z - v w₁‖ + ‖v w₁ - y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 3 * r / 8 := by linarith
  /- **Conclusion.** On the punctured disc of radius `b₁`, `v` is a finite-energy
  pseudoholomorphic map into the compact ball `closedBall y₀ r`, so it has a limit at `w₀` by the
  vector-space theorem, and so does `u`. -/
  have hlocS {w : ℂ} (hw : w ∈ ball w₀ b₁ \ {w₀}) : u (L' w) ∈ S r :=
    ⟨(hloc w hw).1, closedBall_subset_closedBall (by linarith) (hloc w hw).2⟩
  have hv3 : ContDiffOn ℝ 3 v (ball w₀ b₁ \ {w₀}) :=
    fun w hw ↦ (hvchart (hpw hw) (hloc w hw).1).1.contDiffWithinAt
  have hvint : IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) (ball w₀ b₁) := by
    have hS' : MeasurableSet (ball w₀ b₁ \ {w₀}) :=
      measurableSet_ball.diff (measurableSet_singleton _)
    refine (integrableOn_of_le_mul_add (A := 1) (B := 0) hS'
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
      ((((hv3.continuousOn_fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
        (by norm_num)).clm_apply continuousOn_const).norm.pow 2).aestronglyMeasurable hS')
      (hgint.mono_set (sdiff_subset.trans (ball_subset_ball hb₁R.le)))
      (fun _ _ ↦ sq_nonneg _) fun w hw ↦ ?_).congr_set_ae
        (sdiff_null_ae_eq_self (measure_singleton _)).symm
    rw [one_mul, add_zero]
    exact hbound (hpw hw) (hlocS hw)
  obtain ⟨q', hq'K, hlim, -⟩ := SymplecticForm.exists_continuousOn_update_of_finite_energy hg
    one_half_pos hb₁ hWo (contDiffOn_chartStructure J₀ q L) (isCompact_closedBall y₀ r) hrsub
    hJWsq hv3 (fun w hw ↦ (hvchart (hpw hw) (hloc w hw).1).2) (fun w hw ↦ (hlocS hw).2)
    (fun w hw ↦ htame _ (hlocS hw).2) hvint
  refine ⟨φ.symm (L.symm q'), ?_⟩
  have hcont : ContinuousAt (fun y ↦ φ.symm (L.symm y)) q' :=
    (continuousAt_extChartAt_symm'' (hrsub hq'K)).comp L.symm.continuous.continuousAt
  rw [← hmap, tendsto_map'_iff]
  refine (hcont.tendsto.comp hlim).congr' ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds w₀ hb₁) {w₀}] with w hw
  simp [v, φ.left_inv (hloc w hw).1]

open Classical in
/-- **Removal of a finite-energy puncture in a closed manifold.** Let `ω` be a nondegenerate
two-form on a compact boundaryless manifold `M` taming a smooth almost complex structure `J₀`,
uniformly tame with respect to an injective differentiable map `e : M → F` with constant `c > 0`.
Let `u` be `C³` and `J₀`-holomorphic on a punctured disc `B_R(z₀) \ {z₀}` of `ℝ × ℝ`, with
integrable energy density `ρ = ω(∂ₛu, ∂ₜu)` on `B_R(z₀)`. Then `u` has a limit `q ∈ M` at `z₀`, and
updating `u` at `z₀` to `q` gives a continuous map on `B_R(z₀)`.

No condition is put on where `u` takes its values. No regularity at `z₀` is concluded beyond
continuity. -/
theorem IsNondegenerate.exists_continuousOn_update_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ ContinuousOn (Function.update u z₀ q) (ball z₀ R) := by
  obtain ⟨q, hq⟩ := hω.exists_tendsto_nhdsNE_of_finite_energy J₀ hJ₀ he he_inj hc hJc hR hu hhol
    hint
  exact ⟨q, hq, continuousOn_update_iff.mpr ⟨hu.continuousOn, fun _ ↦
    hq.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))⟩⟩

end Closed

end TauCeti.SmoothTwoForm
