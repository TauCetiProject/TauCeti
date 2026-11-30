/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Norm
public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic
public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus

/-!
# Local uniform estimates for weak pseudoholomorphic maps with manifold target

A locally uniform limit of weak pseudoholomorphic maps on exhausting domains satisfies the
limiting weak equation in common source and target coordinates. The theorem
`exists_ball_uniform_estimates_of_tendstoLocallyUniformly_isWeakPseudoholomorphicOn` gives
eventual `W^(ℓ+1,p)` bounds, `C^ℓ` regularity of the limit and locally uniform convergence of
the chart derivatives through order `ℓ`. The common coordinates come from the topological
theorem `exists_common_chart_ball_of_tendstoLocallyUniformly`. These are local estimates for
the derivative-convergence step of pseudoholomorphic compactness.
-/

public section

open Filter Function IsManifold MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal TauCeti.ComplexManifold Topology

noncomputable section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [UniformSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ℓ : ℕ} {p : ℝ≥0∞}

omit [FiniteDimensional ℝ E] in
/-- Pass to a fixed open part of a source chart whose image lies in the given target chart. -/
private theorem weak_equation_and_derivative_on_sourceChart
    {J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
    {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ) J}
    {u : X → M} {du : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u x)}
    {s : Set X} (hs : IsOpen s) (hu : IsWeakPseudoholomorphicOn J ν p u s)
    (hdu : HasWeakMFDerivOn I u du s) (x : X) (y : M) {W : Opens ℂ}
    (hW : (W : Set ℂ) ⊆ (chartAt ℂ x).target) (hDom : MapsTo (chartAt ℂ x).symm W s)
    (hImage : MapsTo (u ∘ (chartAt ℂ x).symm) W (chartAt H y).source) :
    let q := chartAt ℂ x
    let ψ := chartAt H y
    let e := ψ.extendTrans I (Homeomorph.refl E)
    IsWeakCauchyRiemannOn p W (J.chartField q e) (ν.chartTerm q e) (e ∘ u ∘ q.symm) ∧
      HasWeakFDerivOn volume W (e ∘ u ∘ q.symm) (chartTangentHom 𝓘(ℝ, ℂ) I q ψ u du) := by
  dsimp only
  have hsub : (W : Set ℂ) ⊆ (chartAt ℂ x).target ∩
      (chartAt ℂ x).symm ⁻¹' (s ∩ u ⁻¹' (chartAt H y).source) :=
    fun _ hz ↦ ⟨hW hz, hDom hz, hImage hz⟩
  refine ⟨(hu.isWeakCauchyRiemannOn_chart (chart_mem_maximalAtlas x)
    (chart_mem_maximalAtlas y)).mono hsub, ?_⟩
  rw [OpenPartialHomeomorph.coe_extendTrans_refl]
  exact ((hasWeakMFDerivOn_iff_chartAt hs).1 hdu).2 x y
    |>.mono (W.isOpen.subset_interior_iff.2 hsub)

/-- Cutoffs into the chart targets let the planar estimates use globally defined regular
coefficients. The equations on the common chart region stay the same. -/
private theorem local_estimates_after_chartCutoffs
    (hp : 2 < p) (hp' : p ≠ ⊤) (hℓ : 1 ≤ ℓ)
    {S : Set ℂ} (hS : IsOpen S) {T : Set E} (hT : IsOpen T)
    {F : ℕ → ℂ → E → E →L[ℝ] E} {G : ℕ → ℂ → E → E}
    {F₀ : ℂ → E → E →L[ℝ] E} {G₀ : ℂ → E → E}
    (hF : ∀ n, ContDiffOn ℝ ℓ (fun z : ℂ × E ↦ F n z.1 z.2) (S ×ˢ T))
    (hG : ∀ n, ContDiffOn ℝ ℓ (fun z : ℂ × E ↦ G n z.1 z.2) (S ×ˢ T))
    (hF₀ : ContDiffOn ℝ ℓ (fun z : ℂ × E ↦ F₀ z.1 z.2) (S ×ˢ T))
    (hG₀ : ContDiffOn ℝ ℓ (fun z : ℂ × E ↦ G₀ z.1 z.2) (S ×ˢ T))
    (hFt : ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ F n z.1 z.2)
      (iteratedFDeriv ℝ k fun z : ℂ × E ↦ F₀ z.1 z.2) atTop (S ×ˢ T))
    (hGt : ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ G n z.1 z.2)
      (iteratedFDeriv ℝ k fun z : ℂ × E ↦ G₀ z.1 z.2) atTop (S ×ˢ T))
    (hF2 : ∀ n, ∀ z ∈ S, ∀ w ∈ T, F n z w * F n z w = -1)
    {W : Opens ℂ} {K : Set E} (hK : IsCompact K) {u : ℕ → ℂ → E} {v : ℂ → E}
    (hKmaps : ∀ n, MapsTo (u n) W K) (hvK : MapsTo v W K)
    (hu : ∀ n, IsWeakCauchyRiemannOn p W (F n) (G n) (u n))
    (hD : ∃ B : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧
      eLpNorm D p (volume.restrict W) ≤ B)
    (hconv : TendstoLocallyUniformlyOn u v atTop W)
    {c : ℂ → ℂ} (hc : ContDiff ℝ ∞ c) (hcS : MapsTo c univ S) (hcId : EqOn c id W)
    {d : E → E} (hd : ContDiff ℝ ∞ d) (hdT : MapsTo d univ T) (hdId : EqOn d id K) :
    (∀ V : Set ℂ, IsCompact (closure V) → closure V ⊆ W →
      ∃ B : ℝ≥0, ∀ n, eLpNormWkp p V (ℓ + 1) (u n) ≤ B) ∧
    ContDiffOn ℝ ℓ v W ∧ IsWeakCauchyRiemannOn p W F₀ G₀ v ∧
      ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (u n)) (iteratedFDeriv ℝ k v) atTop W := by
  have hcd : ContDiff ℝ ∞ (Prod.map c d) := hc.prodMap hd
  have hcdST : MapsTo (Prod.map c d) univ (S ×ˢ T) :=
    fun z _ ↦ ⟨hcS (mem_univ z.1), hdT (mem_univ z.2)⟩
  obtain ⟨hFc, hFct⟩ :=
    contDiff_tendstoLocallyUniformly_iteratedFDeriv_comp (hS.prod hT) hF hF₀
      (hcd.of_le (by exact_mod_cast le_top)) hcdST hFt
  obtain ⟨hGc, hGct⟩ :=
    contDiff_tendstoLocallyUniformly_iteratedFDeriv_comp (hS.prod hT) hG hG₀
      (hcd.of_le (by exact_mod_cast le_top)) hcdST hGt
  have hu' (n : ℕ) : IsWeakCauchyRiemannOn p W (fun z w ↦ F n (c z) (d w))
      (fun z w ↦ G n (c z) (d w)) (u n) :=
    (isWeakCauchyRiemannOn_comp_eqOn_id_iff hcId fun _ hz ↦ hdId (hKmaps n hz)).2 (hu n)
  have hD' (V : Opens ℂ) (_ : IsCompact (closure (V : Set ℂ)))
      (hVW : closure (V : Set ℂ) ⊆ W) : ∃ B : ℝ≥0,
      ∀ n, ∃ D, HasWeakFDerivOn volume V (u n) D ∧ eLpNorm D p (volume.restrict V) ≤ B := by
    obtain ⟨B, hB⟩ := hD
    have hsub : (V : Set ℂ) ⊆ W := subset_closure.trans hVW
    exact ⟨B, fun n ↦ (hB n).imp fun D hDₙ ↦ ⟨hDₙ.1.mono hsub,
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hDₙ.2⟩⟩
  obtain ⟨hB, hv, hvsol, ht⟩ := uniform_estimates_of_tendstoLocallyUniformlyOn_isWeakCauchyRiemannOn
    hp hp' hℓ (u := u) (v := v)
    (J := fun n z w ↦ F n (c z) (d w)) (η := fun n z w ↦ G n (c z) (d w))
    (J₀ := fun z w ↦ F₀ (c z) (d w)) (η₀ := fun z w ↦ G₀ (c z) (d w))
    hFc hGc hFct hGct
    (fun n ↦ Eventually.of_forall fun z ↦
      hF2 n (c z) (hcS (mem_univ z)) (d (u n z)) (hdT (mem_univ (u n z))))
    hu' (fun _ hQ _ ↦ ⟨K, hK, fun n ↦ (hKmaps n).mono_left hQ⟩) hD' hconv
  exact ⟨hB, hv, (isWeakCauchyRiemannOn_comp_eqOn_id_iff hcId
    fun _ hz ↦ hdId (hvK hz)).1 hvsol, ht⟩

/-- **Local manifold-target uniform estimates.** Suppose maps with a common source complex
structure converge locally uniformly to a continuous map. Each map satisfies the weak equation
on its open domain, and the domains eventually contain every compact subset of the source.
Near any point `x`, work in the preferred source chart and a preferred target chart at `y`
containing the limit value. If the chart data converge in `C^ℓ` and the weak chart differentials
are eventually bounded in `Lᵖ` on patches with compact image in the chart, there is a common
chart ball with eventual uniform `W^(ℓ+1,p)` bounds on relatively compact subsets, convergence
of derivatives through order `ℓ`, and the limiting weak equation.
Here `2 < p < ∞` and `1 ≤ ℓ`. -/
theorem exists_ball_uniform_estimates_of_tendstoLocallyUniformly_isWeakPseudoholomorphicOn
    (hp : 2 < p) (hp' : p ≠ ⊤) (hℓ : 1 ≤ ℓ)
    {J : ℕ → ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
    {ν : ∀ n, InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ)
      (J n)}
    {J₀ : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
    {ν₀ : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ) J₀}
    {u : ℕ → X → M} {v : X → M} (hv : Continuous v)
    (hconv : TendstoLocallyUniformly u v atTop) {U : ℕ → Set X} (hOpen : ∀ n, IsOpen (U n))
    (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hu : ∀ n, IsWeakPseudoholomorphicOn (J n) (ν n) p (u n) (U n))
    {du : ∀ n x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u n x)}
    (hdu : ∀ n, HasWeakMFDerivOn I (u n) (du n) (U n))
    (x : X) (y : M) (hy : v x ∈ (chartAt H y).source)
    (hJt : let q := chartAt ℂ x
           let e := (chartAt H y).extendTrans I (Homeomorph.refl E)
           ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
             (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ (J n).chartField q e z.1 z.2)
             (iteratedFDeriv ℝ k fun z : ℂ × E ↦ J₀.chartField q e z.1 z.2)
             atTop (q.target ×ˢ (extChartAt I y).target))
    (hνt : let q := chartAt ℂ x
           let e := (chartAt H y).extendTrans I (Homeomorph.refl E)
           ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
             (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ (ν n).chartTerm q e z.1 z.2)
             (iteratedFDeriv ℝ k fun z : ℂ × E ↦ ν₀.chartTerm q e z.1 z.2)
             atTop (q.target ×ˢ (extChartAt I y).target))
    (hGrad : let q := chartAt ℂ x
             let ψ := chartAt H y
             let e := ψ.extendTrans I (Homeomorph.refl E)
             ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) →
               closure (W : Set ℂ) ⊆ q.target →
               ∀ K : Set E, IsCompact K → K ⊆ e.target →
               (∀ᶠ n in atTop, MapsTo (u n ∘ q.symm) (closure (W : Set ℂ))
                 (e.source ∩ e ⁻¹' K)) →
               ∃ B : ℝ≥0, ∀ᶠ n in atTop,
                 eLpNorm (chartTangentHom 𝓘(ℝ, ℂ) I q ψ (u n) (du n))
                   p (volume.restrict W) ≤ B) :
    let q := chartAt ℂ x
    let e := (chartAt H y).extendTrans I (Homeomorph.refl E)
    ∃ r > 0, closedBall (q x) r ⊆ q.target ∧
      ∃ K : Set E, IsCompact K ∧ K ⊆ e.target ∧
        MapsTo (v ∘ q.symm) (closedBall (q x) r) (e.source ∩ e ⁻¹' K) ∧
        (∀ᶠ n in atTop, MapsTo (u n ∘ q.symm) (closedBall (q x) r) (e.source ∩ e ⁻¹' K)) ∧
        (∀ V : Set ℂ, IsCompact (closure V) → closure V ⊆ ball (q x) r →
          ∃ B : ℝ≥0, ∀ᶠ n in atTop, eLpNormWkp p V (ℓ + 1) (e ∘ u n ∘ q.symm) ≤ B) ∧
        ContDiffOn ℝ ℓ (e ∘ v ∘ q.symm) (ball (q x) r) ∧
        IsWeakCauchyRiemannOn p (ball (q x) r) (J₀.chartField q e) (ν₀.chartTerm q e)
          (e ∘ v ∘ q.symm) ∧
        ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (e ∘ u n ∘ q.symm))
          (iteratedFDeriv ℝ k (e ∘ v ∘ q.symm)) atTop (ball (q x) r) := by
  let q := chartAt ℂ x
  let ψ := chartAt H y
  let e := ψ.extendTrans I (Homeomorph.refl E)
  have hye : v x ∈ e.source := by simpa only [e, OpenPartialHomeomorph.extendTrans_source] using hy
  have hT : e.target = (extChartAt I y).target :=
    congrArg PartialEquiv.target (ψ.toPartialEquiv_extendTrans_refl I)
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hye)
  obtain ⟨ε, hε, hεq, hvK, hUK, hcv⟩ :=
    exists_common_chart_ball_of_tendstoLocallyUniformly hv hconv (mem_chart_source ℂ x) hye
      (half_pos hρ)
  let K := closedBall (e (v x)) (ρ / 2)
  let W : Opens ℂ := ⟨ball (q x) (ε / 2), isOpen_ball⟩
  let C := closedBall (q x) (ε / 2)
  have hCq : C ⊆ q.target := (closedBall_subset_ball (half_lt_self hε)).trans hεq
  have hKe : K ⊆ e.target := (closedBall_subset_ball (half_lt_self hρ)).trans hρT
  have hWcl : closure (W : Set ℂ) ⊆ C := closure_ball_subset_closedBall
  let Q : Set X := q.symm '' C
  have hQ : IsCompact Q :=
    (isCompact_closedBall _ _).image_of_continuousOn (q.continuousOn_symm.mono hCq)
  obtain ⟨B, hB⟩ := hGrad W ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hWcl)
    (hWcl.trans hCq) K (isCompact_closedBall _ _) hKe
    (hUK.mono fun _ hn ↦ hn.mono_left hWcl)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hU Q hQ).and (hUK.and hB))
  have hTail (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hShift := tendsto_add_atTop_nat N
  obtain ⟨c, hc, hcε, hcId, -⟩ := exists_contDiff_cutoff_self (q x)
    (half_pos hε) (half_lt_self hε)
  obtain ⟨d, hd, hdρ, hdId, -⟩ := exists_contDiff_cutoff_self (e (v x))
    (half_pos hρ) (half_lt_self hρ)
  have hChart (n : ℕ) := weak_equation_and_derivative_on_sourceChart
    (hOpen (n + N)) (hu (n + N)) (hdu (n + N)) x y (W := W)
    (ball_subset_closedBall.trans hCq)
    (fun z hz ↦ (hTail n).1 (mem_image_of_mem q.symm (ball_subset_closedBall hz)))
    (fun _ hz ↦ by simpa only [e, OpenPartialHomeomorph.extendTrans_source]
      using ((hTail n).2.1 (ball_subset_closedBall hz)).1)
  have hJ2 (n : ℕ) (z : ℂ) (_ : z ∈ q.target) (w : E) (hw : w ∈ (extChartAt I y).target) :
      (J (n + N)).chartField q e z w * (J (n + N)).chartField q e z w = -1 := by
    ext a
    exact (J (n + N)).chartField_chartAt_apply_apply x y z hw a
  obtain ⟨hNorm, hreg, hsol, ht⟩ := local_estimates_after_chartCutoffs hp hp' hℓ
    q.open_target (hT ▸ e.open_target)
    (fun n ↦ (J (n + N)).contDiffOn_chartField_chartAt x y)
    (fun n ↦ (ν (n + N)).contDiffOn_chartTerm_chartAt x y)
    (J₀.contDiffOn_chartField_chartAt x y) (ν₀.contDiffOn_chartTerm_chartAt x y)
    (fun k hk ↦ (hJt k hk).comp_tendsto hShift) (fun k hk ↦ (hνt k hk).comp_tendsto hShift)
    hJ2 (isCompact_closedBall _ _)
    (fun n _ hz ↦ ((hTail n).2.1 (ball_subset_closedBall hz)).2)
    (fun _ hz ↦ (hvK (ball_subset_closedBall hz)).2) (fun n ↦ (hChart n).1)
    ⟨B, fun n ↦ ⟨_, (hChart n).2, (hTail n).2.2⟩⟩
    ((hcv.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.comp_tendsto hShift)
    hc (fun z _ ↦ hεq (hcε z)) (fun _ hz ↦ hcId _ (ball_subset_closedBall hz))
    hd (fun w _ ↦ hT ▸ hρT (hdρ w)) hdId
  refine ⟨ε / 2, half_pos hε, hCq, K, isCompact_closedBall _ _, hKe, hvK, hUK, ?_, hreg, hsol, ?_⟩
  · intro V hVc hVW
    obtain ⟨R, hR⟩ := hNorm V hVc hVW
    exact ⟨R, (eventually_ge_atTop N).mono fun n hn ↦ by
      simpa only [e, ψ, Function.comp_def, Nat.sub_add_cancel hn] using hR (n - N)⟩
  · intro k hk
    exact map_add_atTop_eq_nat N ▸ tendstoLocallyUniformlyOn_map_iff.2 (ht k hk)

end TauCeti
