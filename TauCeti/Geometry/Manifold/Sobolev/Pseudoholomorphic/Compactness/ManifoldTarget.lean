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
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Atlas
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus

/-!
# Uniform estimates for weak pseudoholomorphic maps with manifold target

Let weak pseudoholomorphic maps `u n : X → M` on exhausting open domains `U n` converge locally
uniformly to a continuous map `v`. In McDuff–Salamon's proof of their Theorem B.4.2 this is the
situation after a subsequence converging in `C⁰` has been extracted; this file passes from there
to convergence in `C^ℓ` and to the limiting equation.

**The local step.** Fix a preferred source chart at `x`, a point `x₀` of its source and a preferred
target chart at a point `y` whose source contains `v x₀`. Assume that the chart data of the almost
complex structures and inhomogeneous terms converge in `C^ℓ` on the product of the two chart
targets (hypotheses `hJt` and `hνt`) and that the weak chart differentials are eventually bounded
in `Lᵖ` on patches with compact closure in the source chart target (hypothesis `hGrad`). Then
`exists_ball_forall_le_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn` gives a ball of the
source chart about the image of `x₀`, mapped by `v` and the late `u n` into the target chart, with
eventual `W^(ℓ+1,p)` bounds on subsets with compact closure in that ball, `C^ℓ` regularity of the
limit, the limiting weak equation and locally uniform convergence of the chart derivatives
through order `ℓ`.

**The global statements.** If the hypotheses hold at every `x` for the preferred target chart at
`v x`, then `v` is weakly pseudoholomorphic for the limiting data on all of `X`
(`isWeakPseudoholomorphic_of_tendstoLocallyUniformly_of_isWeakPseudoholomorphicOn`), hence of
class `C^ℓ`. If they hold for a pair of preferred charts at `x` and `y`, then the chart derivatives
through order `ℓ` converge locally uniformly on the whole part of the source chart target that `v`
maps into the target chart
(`tendstoLocallyUniformlyOn_iteratedFDeriv_of_isWeakPseudoholomorphicOn`), not only near the
chart centre: this is convergence in `C^ℓ` on compact subsets, read in charts.

The common coordinates come from the topological theorem
`exists_common_chart_ball_of_tendstoLocallyUniformly`, and the planar estimate is
`forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_contDiffOn`. The limiting
equation is checked in one pair of charts near each point by
`isWeakPseudoholomorphicOn_iff_of_subset_maximalAtlas` and glued by
`isWeakPseudoholomorphic_iff_locally`. This is the interior case with manifold target of
McDuff–Salamon, Theorem B.4.2 with Remark B.4.3, in the gradient-bound form of their
Theorem 4.1.1, once the maps converge in `C⁰`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012: Theorem 4.1.1, Theorem B.4.2 and
  Remark B.4.3.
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

/-- **Local manifold-target estimates** (McDuff–Salamon, Theorem B.4.2 and Remark B.4.3, local
manifold-target step). Suppose maps with a common source complex
structure converge locally uniformly to a continuous map. Each map satisfies the weak equation
on its open domain, and the domains eventually contain every compact subset of the source.
Near any point `x₀` of the source of the preferred chart at `x`, work in that source chart and a
preferred target chart at `y` containing the limit value at `x₀`. If the chart data converge in
`C^ℓ` and the weak chart differentials are eventually bounded in `Lᵖ` on patches with compact
image in the chart, there is a common chart ball about the image of `x₀` with eventual uniform
`W^(ℓ+1,p)` bounds on relatively compact subsets, convergence of derivatives through order `ℓ`,
and the limiting weak equation.
Here `2 < p < ∞` and `1 ≤ ℓ`. -/
theorem exists_ball_forall_le_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn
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
    (x : X) {x₀ : X} (hx₀ : x₀ ∈ (chartAt ℂ x).source) (y : M) (hy : v x₀ ∈ (chartAt H y).source)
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
    ∃ r > 0, closedBall (q x₀) r ⊆ q.target ∧
      ∃ K : Set E, IsCompact K ∧ K ⊆ e.target ∧
        MapsTo (v ∘ q.symm) (closedBall (q x₀) r) (e.source ∩ e ⁻¹' K) ∧
        (∀ᶠ n in atTop, MapsTo (u n ∘ q.symm) (closedBall (q x₀) r) (e.source ∩ e ⁻¹' K)) ∧
        (∀ V : Set ℂ, IsCompact (closure V) → closure V ⊆ ball (q x₀) r →
          ∃ B : ℝ≥0, ∀ᶠ n in atTop, eLpNormWkp p V (ℓ + 1) (e ∘ u n ∘ q.symm) ≤ B) ∧
        ContDiffOn ℝ ℓ (e ∘ v ∘ q.symm) (ball (q x₀) r) ∧
        IsWeakCauchyRiemannOn p (ball (q x₀) r) (J₀.chartField q e) (ν₀.chartTerm q e)
          (e ∘ v ∘ q.symm) ∧
        ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (e ∘ u n ∘ q.symm))
          (iteratedFDeriv ℝ k (e ∘ v ∘ q.symm)) atTop (ball (q x₀) r) := by
  let q := chartAt ℂ x
  let ψ := chartAt H y
  let e := ψ.extendTrans I (Homeomorph.refl E)
  -- Choose a target ball of radius `ρ` in the chart target, then a source ball of radius `ε`
  -- whose closed half-ball the limit and all late maps send into the target half-ball `K`.
  have hye : v x₀ ∈ e.source := by simpa only [e, OpenPartialHomeomorph.extendTrans_source] using hy
  have hT : e.target = (extChartAt I y).target :=
    congrArg PartialEquiv.target (ψ.toPartialEquiv_extendTrans_refl I)
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hye)
  obtain ⟨ε, hε, hεq, hvK, hUK, hcv⟩ :=
    exists_common_chart_ball_of_tendstoLocallyUniformly hv hconv hx₀ hye
      (half_pos hρ)
  let K := closedBall (e (v x₀)) (ρ / 2)
  let W : Opens ℂ := ⟨ball (q x₀) (ε / 2), isOpen_ball⟩
  let C := closedBall (q x₀) (ε / 2)
  have hCq : C ⊆ q.target := (closedBall_subset_ball (half_lt_self hε)).trans hεq
  have hKe : K ⊆ e.target := (closedBall_subset_ball (half_lt_self hρ)).trans hρT
  have hWcl : closure (W : Set ℂ) ⊆ C := closure_ball_subset_closedBall
  let Q : Set X := q.symm '' C
  have hQ : IsCompact Q :=
    (isCompact_closedBall _ _).image_of_continuousOn (q.continuousOn_symm.mono hCq)
  -- The gradient bound on the half-ball `W`, and a tail index `N` after which the domains
  -- contain the compact patch `Q`, the maps land in `K` and the gradient bound holds.
  obtain ⟨B, hB⟩ := hGrad W ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hWcl)
    (hWcl.trans hCq) K (isCompact_closedBall _ _) hKe
    (hUK.mono fun _ hn ↦ hn.mono_left hWcl)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hU Q hQ).and (hUK.and hB))
  have hTail (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hShift := tendsto_add_atTop_nat N
  -- Cutoffs into the two chart targets that are the identity on `W` and on `K`.
  obtain ⟨c, hc, hcε, hcId, -⟩ := exists_contDiff_cutoff_self (q x₀)
    (half_pos hε) (half_lt_self hε)
  obtain ⟨d, hd, hdρ, hdId, -⟩ := exists_contDiff_cutoff_self (e (v x₀))
    (half_pos hρ) (half_lt_self hρ)
  -- The tail maps satisfy the planar weak equation on `W`, with complex-structure data.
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
  -- The planar estimate for the tail `n + N`.
  obtain ⟨hNorm, hreg, hsol, ht⟩ :=
    forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_contDiffOn hp hp' hℓ
    q.open_target (hT ▸ e.open_target)
    (fun n ↦ (J (n + N)).contDiffOn_chartField_chartAt x y)
    (fun n ↦ (ν (n + N)).contDiffOn_chartTerm_chartAt x y)
    (J₀.contDiffOn_chartField_chartAt x y) (ν₀.contDiffOn_chartTerm_chartAt x y)
    (fun k hk ↦ (hJt k hk).comp_tendsto hShift) (fun k hk ↦ (hνt k hk).comp_tendsto hShift)
    (isCompact_closedBall _ _)
    (fun n ↦ (ae_restrict_mem W.isOpen.measurableSet).mono fun z hz ↦
      hJ2 n z (hCq (ball_subset_closedBall hz)) _
        (hT ▸ hKe ((hTail n).2.1 (ball_subset_closedBall hz)).2))
    (fun n _ hz ↦ ((hTail n).2.1 (ball_subset_closedBall hz)).2)
    (fun n ↦ (hChart n).1)
    (fun _ _ hW'W ↦ ⟨B, fun n ↦
      ⟨_, (hChart n).2.mono (subset_closure.trans hW'W), (eLpNorm_mono_measure _
        (Measure.restrict_mono (subset_closure.trans hW'W) le_rfl)).trans (hTail n).2.2⟩⟩)
    ((hcv.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.comp_tendsto hShift)
    (hc.of_le (by exact_mod_cast le_top)) (fun z _ ↦ hεq (hcε z))
    (fun _ hz ↦ hcId _ (ball_subset_closedBall hz))
    (hd.of_le (by exact_mod_cast le_top)) (fun w _ ↦ hT ▸ hρT (hdρ w)) hdId
  -- Transport the tail statements back to the original sequence along `n ↦ n + N`.
  refine ⟨ε / 2, half_pos hε, hCq, K, isCompact_closedBall _ _, hKe, hvK, hUK, ?_, hreg, hsol, ?_⟩
  · intro V hVc hVW
    obtain ⟨R, hR⟩ := hNorm V hVc hVW
    refine ⟨R, ?_⟩
    rw [← map_add_atTop_eq_nat N, eventually_map]
    exact .of_forall hR
  · intro k hk
    exact map_add_atTop_eq_nat N ▸ tendstoLocallyUniformlyOn_map_iff.2 (ht k hk)

/-- **The limit is weakly pseudoholomorphic** (McDuff–Salamon, Theorem B.4.2 and Remark B.4.3,
interior case with manifold target, given convergence in `C⁰`). Let weak pseudoholomorphic maps
`u n : X → M` for `(J n, ν n)` on exhausting open domains converge locally uniformly to a
continuous map `v`. Suppose that for every `x`, in the preferred charts at `x` and at `v x`, the
chart data converge in `C^ℓ` to those of `(J₀, ν₀)` and the weak chart differentials are
eventually bounded in `Lᵖ` on patches with compact image in the target chart. Then `v` is weakly
pseudoholomorphic for `(J₀, ν₀)` on all of `X`, so of class `C^ℓ` by
`TauCeti.IsWeakPseudoholomorphic.contMDiff`.
Here `2 < p < ∞` and `1 ≤ ℓ`. -/
theorem isWeakPseudoholomorphic_of_tendstoLocallyUniformly_of_isWeakPseudoholomorphicOn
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
    (hJt : ∀ x : X,
           let q := chartAt ℂ x
           let e := (chartAt H (v x)).extendTrans I (Homeomorph.refl E)
           ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
             (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ (J n).chartField q e z.1 z.2)
             (iteratedFDeriv ℝ k fun z : ℂ × E ↦ J₀.chartField q e z.1 z.2)
             atTop (q.target ×ˢ (extChartAt I (v x)).target))
    (hνt : ∀ x : X,
           let q := chartAt ℂ x
           let e := (chartAt H (v x)).extendTrans I (Homeomorph.refl E)
           ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
             (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ (ν n).chartTerm q e z.1 z.2)
             (iteratedFDeriv ℝ k fun z : ℂ × E ↦ ν₀.chartTerm q e z.1 z.2)
             atTop (q.target ×ˢ (extChartAt I (v x)).target))
    (hGrad : ∀ x : X,
             let q := chartAt ℂ x
             let ψ := chartAt H (v x)
             let e := ψ.extendTrans I (Homeomorph.refl E)
             ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) →
               closure (W : Set ℂ) ⊆ q.target →
               ∀ K : Set E, IsCompact K → K ⊆ e.target →
               (∀ᶠ n in atTop, MapsTo (u n ∘ q.symm) (closure (W : Set ℂ))
                 (e.source ∩ e ⁻¹' K)) →
               ∃ B : ℝ≥0, ∀ᶠ n in atTop,
                 eLpNorm (chartTangentHom 𝓘(ℝ, ℂ) I q ψ (u n) (du n))
                   p (volume.restrict W) ≤ B) :
    IsWeakPseudoholomorphic J₀ ν₀ p v := by
  refine isWeakPseudoholomorphic_iff_locally.2 fun x ↦ ?_
  let q := chartAt ℂ x
  let ψ := chartAt H (v x)
  obtain ⟨r, hr, -, K, -, -, hvK, -, -, -, hsol, -⟩ :=
    exists_ball_forall_le_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn hp hp' hℓ hv
      hconv hOpen hU hu hdu x (mem_chart_source ℂ x) (v x) (mem_chart_source H (v x))
      (hJt x) (hνt x) (hGrad x)
  -- The weak equation on the chart ball, read in the single pair of charts `q` and `ψ`.
  let t : Set X := q.source ∩ q ⁻¹' ball (q x) r
  have hvt : ∀ x' ∈ t, v x' ∈ ψ.source := fun x' hx' ↦ by
    have h := (hvK (ball_subset_closedBall hx'.2)).1
    rwa [comp_apply, (chartAt ℂ x).left_inv hx'.1, OpenPartialHomeomorph.extendTrans_source] at h
  refine ⟨t, q.continuousAt (mem_chart_source ℂ x) |>.preimage_mem_nhds (ball_mem_nhds _ hr)
    |> inter_mem (chart_source_mem_nhds ℂ x), ?_⟩
  refine (isWeakPseudoholomorphicOn_iff_of_subset_maximalAtlas (s := t) (A := {q}) (B := {ψ})
    (singleton_subset_iff.2 (chart_mem_maximalAtlas x)) (fun x' hx' ↦ ⟨q, rfl, hx'.1⟩)
    (singleton_subset_iff.2 (chart_mem_maximalAtlas (v x))) fun x' hx' ↦ ⟨ψ, rfl, hvt x' hx'⟩).2
    ⟨hv.continuousOn, ?_⟩
  rintro _ rfl _ rfl
  refine hsol.mono fun w hw ↦ ?_
  simpa only [mem_preimage, q.right_inv hw.1] using hw.2.1.2

/-- **Convergence in `C^ℓ` in every pair of charts** (McDuff–Salamon, Theorem B.4.2 and
Remark B.4.3, interior case with manifold target, given convergence in `C⁰`). Let weak
pseudoholomorphic maps `u n : X → M` for `(J n, ν n)` on exhausting open domains converge locally
uniformly to a continuous map `v`. Fix a preferred chart `q` of `X` at `x` and a preferred chart
`ψ` of `M` at `y`, read in `E` as `e`, and suppose that the chart data converge in `C^ℓ` to those
of `(J₀, ν₀)` and that the weak chart differentials are eventually bounded in `Lᵖ` on patches
with compact image in `e`. Then the chart expressions `e ∘ u n ∘ q⁻¹` converge to `e ∘ v ∘ q⁻¹`
together with their derivatives of every order `k ≤ ℓ`, locally uniformly on the whole part of the
chart target of `q` that `v` maps into the source of `ψ`. Here `2 < p < ∞` and `1 ≤ ℓ`. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_isWeakPseudoholomorphicOn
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
    (hdu : ∀ n, HasWeakMFDerivOn I (u n) (du n) (U n)) (x : X) (y : M)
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
    ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (e ∘ u n ∘ q.symm))
      (iteratedFDeriv ℝ k (e ∘ v ∘ q.symm)) atTop
      (q.target ∩ q.symm ⁻¹' (v ⁻¹' (chartAt H y).source)) := by
  intro q e k hk
  -- Around each point of the domain, the local step at the corresponding point of `X` gives a
  -- ball of the chart target on which the derivatives converge.
  have hloc (w : ↥(q.target ∩ q.symm ⁻¹' (v ⁻¹' (chartAt H y).source))) :=
    exists_ball_forall_le_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn hp hp' hℓ hv
      hconv hOpen hU hu hdu x (q.map_target w.property.1) y w.property.2 hJt hνt hGrad
  choose r hr _ _ _ _ _ _ _ _ _ hconvk using hloc
  have hball (w : ↥(q.target ∩ q.symm ⁻¹' (v ⁻¹' (chartAt H y).source))) :
      ball (q (q.symm w)) (r w) = ball (w : ℂ) (r w) := by
    rw [q.right_inv w.property.1]
  refine (tendstoLocallyUniformlyOn_iUnion (fun w ↦ isOpen_ball) fun w ↦
    (hball w ▸ hconvk w k hk)).mono fun w hw ↦ mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hr _)⟩

end TauCeti
