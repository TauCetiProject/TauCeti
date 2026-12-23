/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Coordinate.Compactness
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.PointwiseConvergence
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Curvature convergence of metrics on a common coordinate domain

On an open subset of a finite-dimensional normed space, convergence of the metric
coefficients and of their first two derivatives implies convergence of the full
curvature norm at each point. The proof uses the native curvature formula for the
second coordinate jet and the chart metric's computation in the inherited charts.

Uniform bounds on every compact set for the metric derivatives, together with a
positive lower bound there, give a subsequence with this curvature convergence.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Use the canonical operator norms without redoing instance search for each derivative.
private local instance : SeminormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

variable {U : Opens E}
  {g g₀ : E → E →L[ℝ] E →L[ℝ] ℝ}
  {A : Type*} {l : Filter A} {G : A → E → E →L[ℝ] E →L[ℝ] ℝ}

private theorem chartMetric_apply_eventuallyEq
    (q : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    {f : E → E →L[ℝ] E →L[ℝ] ℝ} (h : ∀ y : U, q.inner y = f y) (x : U) (u v : E) :
    (fun z ↦ q.toNondegenerateMetric.chartMetric x z u v)
      =ᶠ[𝓝 (x : E)] fun z ↦ f z u v := by
  have hx : ∀ᶠ z : E in 𝓝 (x : E), z ∈ U := U.isOpen.mem_nhds x.property
  exact hx.mono fun z hz ↦
    congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B u v)
      ((q.chartMetric_opens_model_space x hz).trans (h ⟨z, hz⟩))

private theorem chartMetric_secondDerivative
    (q : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (x : U) (u v a b : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ q.toNondegenerateMetric.chartMetric x y u v) z b)
        (x : E) a =
      iteratedFDeriv ℝ 2 (fun z ↦ q.toNondegenerateMetric.chartMetric x z u v) (x : E) ![a, b] := by
  have hc := q.toNondegenerateMetric.contDiffOn_chartMetric x
  rw [Opens.extChartAt_opens_target] at hc
  have h := ((hc.contDiffAt (U.isOpen.mem_nhds x.property)).clm_apply
    (contDiffAt_const (c := u))).clm_apply (contDiffAt_const (c := v))
  have h₂ : ContDiffAt ℝ (1 + 1 : ℕ)
      (fun z ↦ q.toNondegenerateMetric.chartMetric x z u v) (x : E) :=
    h.of_le (by simp)
  have hsnoc : Fin.snoc ![a] b = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, hsnoc] using
    h₂.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc
      (k := 1) b ![a]

variable [FiniteDimensional ℝ E]

/-- Convergence of the first two coefficient derivatives at a point of a common coordinate
domain implies convergence of the full curvature norm of the corresponding metrics. -/
theorem tendsto_riemannCurvatureNorm_of_tendsto_coordinateDerivatives
    (r : A → ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (r₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (hr : ∀ a (y : U), (r a).inner y = G a y)
    (hr₀ : ∀ y : U, r₀.inner y = g₀ y)
    (x : U)
    (hlim : ∀ m : ℕ, m ≤ 2 → Tendsto (fun a ↦ iteratedFDeriv ℝ m (G a) x) l
      (𝓝 (iteratedFDeriv ℝ m g₀ x))) :
    Tendsto (fun a ↦ (r a).riemannCurvatureNorm x) l (𝓝 (r₀.riemannCurvatureNorm x)) := by
  let b := Module.finBasis ℝ E
  have hcoord (m : ℕ) (hm : m ≤ 2) (u v : E) (w : Fin m → E) :
      Tendsto (fun a ↦ iteratedFDeriv ℝ m
        (fun z ↦ (r a).toNondegenerateMetric.chartMetric x z u v) (x : E) w) l
        (𝓝 (iteratedFDeriv ℝ m
          (fun z ↦ r₀.toNondegenerateMetric.chartMetric x z u v) (x : E) w)) := by
    simp_rw [((chartMetric_apply_eventuallyEq (r _) (hr _) x u v).iteratedFDeriv (𝕜 := ℝ) m)
      |>.eq_of_nhds, ((chartMetric_apply_eventuallyEq r₀ hr₀ x u v).iteratedFDeriv (𝕜 := ℝ) m)
      |>.eq_of_nhds]
    have hx := U.isOpen.mem_nhds x.property
    exact (hlim m hm).iteratedFDeriv_bilinear_apply
      (fun a ↦ (((r a).contDiffOn_of_inner_eq (hr a)).contDiffAt hx).of_le (by simp))
      (((r₀.contDiffOn_of_inner_eq hr₀).contDiffAt hx).of_le (by simp)) u v w
  apply TauCeti.Manifold.tendsto_riemannCurvatureNorm_of_tendsto_chartMetric b r r₀
    (a := x) (x := fun _ ↦ x) (mem_extChartAt_source x)
    (by simp) (Eventually.of_forall fun _ ↦ mem_extChartAt_source x)
    (Eventually.of_forall fun _ ↦ by simp)
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa only [Opens.extChartAt_opens_apply, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toBilinForm_apply, iteratedFDeriv_zero_apply] using
      hcoord 0 (by decide) (b i) (b j) ![]
  · refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun i ↦
      tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa only [Opens.extChartAt_opens_apply, iteratedFDeriv_one_apply,
      Matrix.cons_val_zero] using hcoord 1 (by decide) (b i) (b j) ![b k]
  · refine tendsto_pi_nhds.mpr fun m ↦ tendsto_pi_nhds.mpr fun k ↦
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp_rw [Opens.extChartAt_opens_apply, chartMetric_secondDerivative (r _),
      chartMetric_secondDerivative r₀]
    exact hcoord 2 (by decide) (b i) (b j) ![b m, b k]

/-- A sequence of smooth metrics on a common open coordinate domain has a smooth
subsequential limit when its coefficient derivatives are locally bounded and its
coefficients are locally uniformly positive. The derivatives converge uniformly
on every compact subset and the full curvature norms converge at every point. -/
theorem exists_strictMono_tendsto_riemannCurvatureNorm_of_coordinateDerivatives
    {g : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (r : ℕ → ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (hr : ∀ i (x : U), (r i).inner x = g i x)
    (hbound :
      letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
      ∀ K : Set E, IsCompact K → K ⊆ U →
        ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i : ℕ in atTop,
          ∀ x ∈ K, ‖iteratedFDeriv ℝ m (g i) x‖ ≤ C)
    (hpos : ∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ x ∈ K, ∀ v,
        c * ‖v‖ ^ 2 ≤ g i x v v) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g₀ : E → E →L[ℝ] E →L[ℝ] ℝ,
      ∃ r₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _),
      ContDiffOn ℝ ∞ g₀ (U : Set E) ∧ (∀ x : U, r₀.inner x = g₀ x) ∧
      (∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
        (fun i ↦ iteratedFDeriv ℝ m (g (σ i))) (iteratedFDeriv ℝ m g₀) atTop K) ∧
      (∀ x : U, Tendsto (fun i ↦ (r (σ i)).riemannCurvatureNorm x) atTop
        (𝓝 (r₀.riemannCurvatureNorm x))) := by
  have hsymm (i : ℕ) (x : E) (hx : x ∈ U) (u v : E) : g i x u v = g i x v u := by
    have h := (r i).symm ⟨x, hx⟩ u v
    rw [hr i ⟨x, hx⟩] at h
    exact h
  obtain ⟨σ, hσ, g₀, r₀, hg₀, hpair, _, hlim⟩ :=
    exists_strictMono_tendstoUniformlyOn_iteratedFDeriv_of_bilinear
      (fun i ↦ (r i).contDiffOn_of_inner_eq (hr i)) hsymm hbound hpos
  refine ⟨σ, hσ, g₀, r₀, hg₀, hpair, hlim, fun x ↦ ?_⟩
  refine tendsto_riemannCurvatureNorm_of_tendsto_coordinateDerivatives (r ∘ σ) r₀
    (fun i ↦ hr (σ i)) hpair x fun m _ ↦ ?_
  exact (hlim m {(x : E)} isCompact_singleton (singleton_subset_iff.mpr x.property)).tendsto_at
    (mem_singleton _)

end Bundle.ContMDiffRiemannianMetric
