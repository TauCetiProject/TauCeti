/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed
import TauCeti.Geometry.Symplectic.Floer.Compactness.TameCoordinates
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.RemovableSingularity.Smooth
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Removal of finite-energy punctures of Floer solutions in a closed manifold

Let `ω` be a nondegenerate two-form on a compact Hausdorff manifold `M` without boundary, such as a
closed symplectic manifold, and let `u` be a `C¹` solution of the Floer equation
`(du - X_K)^{0,1} = 0` on a punctured disc `B_R(z₀) \ {z₀}` of `ℝ × ℝ`, for a perturbation
`K = K_s ds + K_t dt` and almost complex structures `J(z, x)` on the tangent spaces of `M` which are
tamed by `ω`. Read in the chart at every point of `M`, the structures `J(z, x)` and the Hamiltonian
vector fields of `K_s` and `K_t` are of class `C^ℓ`, `ℓ ≥ 3`, over the whole disc `B_R(z₀)`. If
the energy density `e(u) = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})` is integrable on the disc, then `u`
extends across the puncture to a `C^ℓ` solution on the disc
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`), with no
condition on where `u` takes its values. For solutions in a symplectic vector space with values in a
compact set this is `TauCeti.Floer.exists_contDiffOn_update_of_finite_energy`.

Pseudoholomorphic maps are the case of zero perturbation and a fixed smooth structure `J₀`, where
the extension is smooth (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_contMDiffOn_update_of_isComplexLinearMap_perturbedMFDeriv_zero_of_finite_energy`):
this is the removal of singularities for pseudoholomorphic curves in a closed manifold.

The proof first finds the limit of `u` at the puncture, and then works in one chart.

* **The limit.** Measure distances in `M` through a Whitney embedding `e`. Two points close to the
  puncture lie on an annulus about it of small outer radius, whose energy is small because the
  energy density is integrable. A long annulus of small energy has small image
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`), with a
  threshold that does not depend on the modulus. So `e ∘ u` is Cauchy at the puncture, and `u` has a
  limit `q`.
* **The extension.** Near the puncture `u` is mapped into the chart at `q`, and there it solves the
  Floer equation in coordinates in which the structure is tamed by a constant form
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tame_coordinates`). The removal of singularities in
  a vector space applies to the coordinate expression, so the filled map is `C²`. It solves the
  Floer equation at the puncture by continuity
  (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_forall_ne`), and is `C^ℓ` by
  elliptic regularity (`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 8.1 (the inhomogeneous Cauchy–Riemann equation, whose
  solutions are pseudoholomorphic sections of the trivial bundle over the domain).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **A finite-energy Floer solution has a limit at a puncture.** The main step of
`IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`, for a `C³` solution and `C²` data. -/
private theorem IsNondegenerate.exists_tendsto_nhdsNE_of_finite_energy [CompactSpace M] [T2Space M]
    (hω : ω.IsNondegenerate) {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ ball z₀ R, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hfl : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) := by
  -- A Whitney embedding `e`, through which `J` is uniformly tame and `X_{K_s}`, `X_{K_t}` are
  -- bounded over the closed disc `D` of radius `R / 2`.
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he1 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  set D := closedBall z₀ (R / 2)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDR : D ⊆ ball z₀ R := closedBall_subset_ball (half_lt_self hR)
  have hDt (α : M) : D ×ˢ (extChartAt I α).target ⊆ ball z₀ R ×ˢ (extChartAt I α).target :=
    prod_mono hDR subset_rfl
  obtain ⟨c, hc, B, hJc, hB⟩ :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hD isCompact_univ
      (fun α _ ↦ (hJ α).continuousOn.mono (hDt α)) (fun α _ ↦ (hXs α).continuousOn.mono (hDt α))
      (fun α _ ↦ (hXt α).continuousOn.mono (hDt α)) (fun z hz x _ ↦ hJt z (hDR hz) x) he1
  -- The domain is read in the complex coordinate `w`, about `w₀`.
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w₀ := L'.symm z₀
  have hmap : map L' (𝓝[≠] w₀) = 𝓝[≠] z₀ := map_equivRealProdCLM_nhdsNE z₀
  -- `e ∘ u` is Cauchy at the puncture: two points near `w₀` lie on an annulus of small energy.
  have hcauchy : Cauchy (map (fun w ↦ e (u (L' w))) (𝓝[≠] w₀)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus_of_sq_lt
      (fun x ↦ he1.mdifferentiableAt one_ne_zero) hemb.injective isOpen_ball hD hDR hJ hXs hXt hJt
      hc (fun z hz x ↦ hJc z hz x (mem_univ x)) (fun z hz x ↦ (hB z hz x (mem_univ x)).1)
      (fun z hz x ↦ (hB z hz x (mem_univ x)).2) hε
    obtain ⟨b, hbE, hb⟩ := ((eventually_forall_norm_setIntegral_annulus_lt hR
      ((integrableOn_comp_equivRealProdCLM_ball hint).mono_set sdiff_subset) hδ).and
      (Ioo_mem_nhdsGT (lt_min (half_pos hR) (lt_min one_pos hδ)))).exists
    obtain ⟨hb0, hbR, hb1, hbδ⟩ :=
      hb.imp_right fun h ↦ (lt_min_iff.1 h).imp_right lt_min_iff.1
    refine ⟨_, image_mem_map (sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ (half_pos hb0)) _), ?_⟩
    rintro _ ⟨w₁, ⟨hw₁, hw₁0⟩, rfl⟩ _ ⟨w₂, ⟨hw₂, hw₂0⟩, rfl⟩
    rw [mem_ball, dist_eq_norm] at hw₁ hw₂
    set a := min ‖w₁ - w₀‖ ‖w₂ - w₀‖
    have ha : 0 < a := lt_min (norm_pos_iff.2 (sub_ne_zero.2 hw₁0))
      (norm_pos_iff.2 (sub_ne_zero.2 hw₂0))
    refine hsmall (Ω := ball z₀ (R / 2) \ {z₀}) (w₀ := w₀) (b := b / 2) ha
      (isOpen_ball.sdiff isClosed_singleton) (sdiff_subset.trans ball_subset_closedBall)
      (hu.mono (sdiff_subset_sdiff_left (ball_subset_ball (half_le_self hR.le))))
      (fun y hy ↦ hfl y ⟨ball_subset_ball (half_le_self hR.le) hy.1, hy.2⟩)
      (fun w hw ↦ mapsTo_equivRealProdCLM_ball_diff_singleton z₀ (R / 2)
        (setOf_le_norm_sub_le_subset_ball_sdiff_singleton (by positivity) (by linarith) hw))
      (by
        rw [mul_div_cancel₀ b two_ne_zero]
        exact (le_abs_self _).trans_lt (hbE _ (by positivity))) (by nlinarith)
      w₁ ⟨(half_le_self ha.le).trans (min_le_left _ _), by linarith⟩
      w₂ ⟨(half_le_self ha.le).trans (min_le_right _ _), by linarith⟩
  -- The limit of `e ∘ u` lies in the closed image of `e`.
  obtain ⟨y, hy⟩ := CompleteSpace.complete hcauchy
  obtain ⟨q, rfl⟩ := hemb.isClosed_range.mem_of_tendsto hy (Eventually.of_forall fun w ↦
    mem_range_self (u (L' w)))
  exact ⟨q, by rw [← hmap, tendsto_map'_iff]; exact hemb.isInducing.tendsto_nhds_iff.2 hy⟩

omit [FiniteDimensional ℝ E] in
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

open Classical in
/-- **The filled map is `C²` at the puncture.** The second step of
`IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`: if a `C³` solution of finite energy on
a punctured disc, for `C²` data, has the limit `q` at the puncture, then the solution updated to `q`
at the puncture is `C²` there. -/
private theorem IsNondegenerate.contMDiffAt_update_of_tendsto (hω : ω.IsNondegenerate)
    {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R) {q : M}
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I q J)
      (ball z₀ R ×ˢ (extChartAt I q).target))
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt q Ks)
      (ball z₀ R ×ˢ (extChartAt I q).target))
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt q Kt)
      (ball z₀ R ×ˢ (extChartAt I q).target))
    (hJt : ∀ z ∈ ball z₀ R, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hfl : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ R))
    (hq : Tendsto u (𝓝[≠] z₀) (𝓝 q)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (Function.update u z₀ q) z₀ := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w₀ := L'.symm z₀
  set φ := extChartAt I q
  have hqt : φ q ∈ φ.target := mem_extChartAt_target q
  -- Coordinates about `(z₀, q)` in which `J` is tamed by a constant form.
  obtain ⟨r, hr, T, ω₀, J₀, J', X', W', A, A', -, -, hg, hW', hJ', hX', hKW, hJsq, htame, hsol⟩ :=
    hω.exists_tame_coordinates q (isOpen_ball.prod (isOpen_extChartAt_target q)) hJ hXs hXt
      (fun p hp ↦ hJt _ hp.1 _) (z₀ := z₀) ⟨mem_ball_self hR, hqt⟩ hqt
  -- A small punctured disc is mapped into the window of these coordinates.
  have hO : φ.source ∩ φ ⁻¹' closedBall (φ q) r ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds q)
    ((continuousAt_extChartAt q).preimage_mem_nhds (closedBall_mem_nhds _ hr))
  have hqw : Tendsto (fun w ↦ u (L' w)) (𝓝[≠] w₀) (𝓝 q) :=
    hq.comp (map_equivRealProdCLM_nhdsNE z₀).le
  obtain ⟨b₀, hb₀, hbO⟩ := Metric.mem_nhdsWithin_iff.1 (hqw hO)
  obtain ⟨b, hb, hbb₀, hbr, hbR⟩ : ∃ b > 0, b ≤ b₀ ∧ b ≤ r ∧ b ≤ R :=
    ⟨min b₀ (min r R), by positivity, by simp, by simp, by simp⟩
  have hwr {w : ℂ} (hw : w ∈ ball w₀ b) : L' w ∈ closedBall z₀ r :=
    ball_subset_closedBall (mapsTo_equivRealProdCLM_ball z₀ r (ball_subset_ball hbr hw))
  have hwR {w : ℂ} (hw : w ∈ ball w₀ b \ {w₀}) : L' w ∈ ball z₀ R \ {z₀} :=
    mapsTo_equivRealProdCLM_ball_diff_singleton z₀ R ⟨ball_subset_ball hbR hw.1, hw.2⟩
  have hwO {w : ℂ} (hw : w ∈ ball w₀ b \ {w₀}) : u (L' w) ∈ φ.source ∩ φ ⁻¹' closedBall (φ q) r :=
    hbO ⟨ball_subset_ball hbb₀ hw.1, hw.2⟩
  -- There the coordinate expression `v` is a `C³` solution of the coordinate Floer equation.
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun w ↦ T (φ (u (L' w)))
  have hv {w : ℂ} (hw : w ∈ ball w₀ b \ {w₀}) :=
    hsol (isOpen_ball.sdiff isClosed_singleton) hu hfl (hwR hw) (hwr hw.1) (hwO hw).1 (hwO hw).2
  have hv3 : ContDiffOn ℝ 3 v (ball w₀ b \ {w₀}) := fun w hw ↦ (hv hw).1.contDiffWithinAt
  have hvK {w : ℂ} (hw : w ∈ ball w₀ b \ {w₀}) : v w ∈ T '' closedBall (φ q) r :=
    mem_image_of_mem T (hwO hw).2
  -- It has finite energy, since `‖∂ₛv‖² ≤ A e(u) + A`.
  have hvint : IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) (ball w₀ b) :=
    integrableOn_sq_norm_fderiv_apply_ball_of_le_mul_add 1 (hv3.of_le (by norm_num))
      ((integrableOn_comp_equivRealProdCLM_ball hint).mono_set (ball_subset_ball hbR))
      fun w hw ↦ (hv hw).2.2.2.1
  -- The removal of singularities in a vector space fills `v` at `w₀`, with value `T (φ q)`.
  obtain ⟨q', -, hlim, -, hvn, -⟩ := Floer.exists_contDiffOn_update_of_finite_energy (ℓ := 2) le_rfl
    hg one_half_pos hb hW' hJ' hX' ((isCompact_closedBall _ _).image T.continuous)
    ((prod_mono (fun _ hw ↦ hwr hw) subset_rfl).trans hKW)
    (fun p hp ↦ hJsq p.1 (hwr hp.1) p.2 hp.2) hv3 (fun w hw ↦ (hv hw).2.1) (fun w hw ↦ hvK hw)
    (fun w hw ↦ htame w (hwr hw.1) _ (hvK hw)) hvint
  obtain rfl : q' = T (φ q) := tendsto_nhds_unique hlim
    ((T.continuous.continuousAt.comp (continuousAt_extChartAt q)).tendsto.comp hqw)
  exact contMDiffAt_update_of_eq_chart q T hb hvn (Function.update_self _ _ _)
    fun w hw ↦ ⟨(hwO hw).1, Function.update_of_ne hw.2 _ _⟩

variable [CompactSpace M] [T2Space M]

open Classical in
/-- **Removal of a finite-energy puncture of a Floer solution in a closed manifold.** Let `ω` be a
nondegenerate two-form on a compact Hausdorff manifold `M` without boundary. Let the structures
`J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point of
`M`, be of class `C^ℓ`, `ℓ ≥ 3`, over the disc `B_R(z₀)` of `ℝ × ℝ`, with `J(z, x)` tamed by `ω`.
Let `u` be `C¹` and solve the Floer equation `(du - X_K)^{0,1} = 0` on the punctured disc
`B_R(z₀) \ {z₀}`, with energy density `ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})` integrable on `B_R(z₀)`.
Then `u` has a limit `q ∈ M` at `z₀`, and updating `u` at `z₀` to `q` gives a map which is `C^ℓ` on
`B_R(z₀)` and solves the Floer equation there, the puncture included. -/
theorem IsNondegenerate.exists_contMDiffOn_update_of_finite_energy (hω : ω.IsNondegenerate)
    {ℓ : ℕ∞} (hℓ : 3 ≤ ℓ) {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hJ : ∀ α, ContDiffOn ℝ ℓ (Floer.almostComplexInChartAt I α J)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Ks)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ ℓ (ω.hamiltonianVectorFieldInChartAt α Kt)
      (ball z₀ R ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ ball z₀ R, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (ball z₀ R \ {z₀}))
    (hfl : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ℓ (Function.update u z₀ q) (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (Function.update u z₀ q z))
        (ω.perturbedMFDeriv Ks Kt (Function.update u z₀ q) z).toLinearMap := by
  have h3 : (3 : WithTop ℕ∞) ≤ ℓ := WithTop.coe_le_coe.2 hℓ
  have h2 : (2 : WithTop ℕ∞) ≤ ℓ := le_trans (by norm_num) h3
  have hSo : IsOpen (ball z₀ R \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  -- Off the puncture `u` is `C³` by elliptic regularity.
  have hSt (α : M) : (ball z₀ R \ {z₀}) ×ˢ (extChartAt I α).target ⊆
      ball z₀ R ×ˢ (extChartAt I α).target := prod_mono sdiff_subset subset_rfl
  have hu3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}) :=
    (ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv hSo (fun α ↦ (hJ α).mono (hSt α))
      (fun α ↦ (hXs α).mono (hSt α)) (fun α ↦ (hXt α).mono (hSt α)) hu hfl).of_le h3
  obtain ⟨q, hq⟩ := hω.exists_tendsto_nhdsNE_of_finite_energy hR (fun α ↦ (hJ α).of_le h2)
    (fun α ↦ (hXs α).of_le h2) (fun α ↦ (hXt α).of_le h2) hJt hu3 hfl hint
  -- The filled map is `C¹`, and solves the equation off the puncture.
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (Function.update u z₀ q) (ball z₀ R) :=
    contMDiffOn_update_of_contMDiffOn_diff_singleton isOpen_ball hu
      ((hω.contMDiffAt_update_of_tendsto hR ((hJ q).of_le h2) ((hXs q).of_le h2)
        ((hXt q).of_le h2) hJt hu3 hfl hint hq).of_le (by norm_num))
  have hoff (z : ℝ × ℝ) (hz : z ∈ ball z₀ R) (hne : z ≠ z₀) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (Function.update u z₀ q z))
        (ω.perturbedMFDeriv Ks Kt (Function.update u z₀ q) z).toLinearMap :=
    ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
      ((hSo.eventually_mem ⟨hz, hne⟩).mono fun _ h ↦ Function.update_of_ne h.2 _ _)
      (hfl z ⟨hz, hne⟩)
  -- So it solves the equation at the puncture by continuity, and is `C^ℓ` by elliptic regularity.
  have hon (z : ℝ × ℝ) (hz : z ∈ ball z₀ R) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (Function.update u z₀ q z))
        (ω.perturbedMFDeriv Ks Kt (Function.update u z₀ q) z).toLinearMap := by
    by_cases hne : z = z₀
    · subst hne
      exact ω.isComplexLinearMap_perturbedMFDeriv_of_forall_ne isOpen_ball (hJ _).continuousOn
        (hXs _).continuousOn (hXt _).continuousOn hv hz hoff
    · exact hoff z hz hne
  exact ⟨q, hq, ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_ball hJ hXs hXt hv hon,
    hon⟩

namespace IsNondegenerate

open Classical in
/-- **Removal of a finite-energy puncture of a pseudoholomorphic map in a closed manifold.** Let
`ω` be a nondegenerate two-form on a compact Hausdorff manifold `M` without boundary taming a smooth
almost complex structure `J₀`. Let `u` be `C¹` and `J₀`-holomorphic on a punctured disc
`B_R(z₀) \ {z₀}` of `ℝ × ℝ`, with integrable energy density `ω(∂ₛu, ∂ₜu)` on `B_R(z₀)`. Then `u` has
a limit `q ∈ M` at `z₀`, and updating `u` at `z₀` to `q` gives a smooth, `J₀`-holomorphic map on
`B_R(z₀)`. -/
theorem exists_contMDiffOn_update_of_isComplexLinearMap_perturbedMFDeriv_zero_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {u : ℝ × ℝ → M}
    {z₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (ball z₀ R \ {z₀}))
    (hhol : ∀ z ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) (ball z₀ R)) :
    ∃ q : M, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (Function.update u z₀ q) (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (Function.update u z₀ q z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (Function.update u z₀ q) z).toLinearMap :=
  hω.exists_contMDiffOn_update_of_finite_energy (J := fun _ ↦ J₀.almostComplexStructureAt) le_top hR
    (fun α ↦ (Floer.contDiffOn_almostComplexInChartAt_const J₀ α).mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) (fun _ _ ↦ hJ₀) hu hhol hint

end IsNondegenerate

end TauCeti.SmoothTwoForm
