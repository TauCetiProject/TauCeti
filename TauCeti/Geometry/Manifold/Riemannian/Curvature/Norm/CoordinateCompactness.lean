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
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Curvature convergence of metrics on a common coordinate domain

On an open subset of a finite-dimensional normed space, convergence of the metric
coefficients and of their first two derivatives implies convergence of the full
curvature norm. Locally uniform convergence of these derivatives gives locally
uniform curvature norm convergence.

On every compact subset of the coordinate domain, eventual uniform bounds on the
metric coefficients and all their derivatives, together with an eventual uniform
positive lower bound on the metric, give a subsequence with this curvature convergence.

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
    {f : E → E →L[ℝ] E →L[ℝ] ℝ} (h : ∀ y : U, q.inner y = f y) (p x : U) (u v : E) :
    (fun z ↦ q.toNondegenerateMetric.chartMetric p z u v)
      =ᶠ[𝓝 (x : E)] fun z ↦ f z u v := by
  have hx : ∀ᶠ z : E in 𝓝 (x : E), z ∈ U := U.isOpen.mem_nhds x.property
  exact hx.mono fun z hz ↦
    congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B u v)
      ((q.chartMetric_opens_model_space p hz).trans (h ⟨z, hz⟩))

private theorem chartMetric_secondDerivative
    (q : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (p x : U) (u v a b : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ q.toNondegenerateMetric.chartMetric p y u v) z b)
        (x : E) a =
      iteratedFDeriv ℝ 2 (fun z ↦ q.toNondegenerateMetric.chartMetric p z u v) (x : E) ![a, b] := by
  have hc := q.toNondegenerateMetric.contDiffOn_chartMetric p
  rw [Opens.extChartAt_opens_target] at hc
  have h := ((hc.contDiffAt (U.isOpen.mem_nhds x.property)).clm_apply
    (contDiffAt_const (c := u))).clm_apply (contDiffAt_const (c := v))
  have h₂ : ContDiffAt ℝ (1 + 1 : ℕ)
      (fun z ↦ q.toNondegenerateMetric.chartMetric p z u v) (x : E) :=
    h.of_le (by simp)
  have hsnoc : Fin.snoc ![a] b = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, hsnoc] using
    h₂.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc
      (k := 1) b ![a]

variable [FiniteDimensional ℝ E]

/-- Convergence of the metric coefficients and their first two derivatives at varying
points of a common coordinate domain to the coefficients and derivatives of a limit
metric at `x` implies convergence of the full curvature norms at those points. -/
theorem tendsto_riemannCurvatureNorm_of_tendsto_coordinateDerivatives
    (r : A → ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (r₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (hr : ∀ a (y : U), (r a).inner y = G a y)
    (hr₀ : ∀ y : U, r₀.inner y = g₀ y)
    {x : U} (y : A → U)
    (hlim : ∀ m : ℕ, m ≤ 2 → Tendsto (fun a ↦ iteratedFDeriv ℝ m (G a) (y a)) l
      (𝓝 (iteratedFDeriv ℝ m g₀ x))) :
    Tendsto (fun a ↦ (r a).riemannCurvatureNorm (y a)) l (𝓝 (r₀.riemannCurvatureNorm x)) := by
  let b := Module.finBasis ℝ E
  have hcoord (m : ℕ) (hm : m ≤ 2) (u v : E) (w : Fin m → E) :
      Tendsto (fun a ↦ iteratedFDeriv ℝ m
        (fun z ↦ (r a).toNondegenerateMetric.chartMetric x z u v) (y a : E) w) l
        (𝓝 (iteratedFDeriv ℝ m
          (fun z ↦ r₀.toNondegenerateMetric.chartMetric x z u v) (x : E) w)) := by
    simp_rw [((chartMetric_apply_eventuallyEq (r _) (hr _) x (y _) u v).iteratedFDeriv (𝕜 := ℝ) m)
      |>.eq_of_nhds, ((chartMetric_apply_eventuallyEq r₀ hr₀ x x u v).iteratedFDeriv (𝕜 := ℝ) m)
      |>.eq_of_nhds]
    have hx := U.isOpen.mem_nhds x.property
    exact (hlim m hm).iteratedFDeriv_bilinear_apply
      (fun a ↦ ((r a).contDiffOn_of_inner_eq (hr a)).contDiffAt
        (U.isOpen.mem_nhds (y a).property) |>.of_le (by simp))
      (((r₀.contDiffOn_of_inner_eq hr₀).contDiffAt hx).of_le (by simp)) u v w
  -- The charts inherited from the model space have the same coordinate map on `U`.
  have hy (a : A) : y a ∈ (extChartAt 𝓘(ℝ, E) x).source := by
    rw [extChartAt_source, Opens.chartAt_opens_model_space_eq x (y a)]
    exact mem_chart_source E (y a)
  apply TauCeti.Manifold.tendsto_riemannCurvatureNorm_of_tendsto_chartMetric b r r₀
    (a := x) (x := y) (mem_extChartAt_source x)
    (by simp) (Eventually.of_forall hy) (Eventually.of_forall fun _ ↦ by simp)
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa only [Opens.extChartAt_opens_apply, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toBilinForm_apply, iteratedFDeriv_zero_apply] using
      hcoord 0 (by decide) (b i) (b j) ![]
  · refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun i ↦
      tendsto_pi_nhds.mpr fun j ↦ ?_
    simpa only [Opens.extChartAt_opens_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero] using
      hcoord 1 (by decide) (b i) (b j) ![b k]
  · refine tendsto_pi_nhds.mpr fun m ↦ tendsto_pi_nhds.mpr fun k ↦
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp_rw [Opens.extChartAt_opens_apply, chartMetric_secondDerivative (r _),
      chartMetric_secondDerivative r₀]
    exact hcoord 2 (by decide) (b i) (b j) ![b m, b k]

/-- Locally uniform convergence through order two of the coefficient derivatives on an open
coordinate domain implies locally uniform convergence of the full curvature norms. -/
theorem tendstoLocallyUniformly_riemannCurvatureNorm_of_coordinateDerivatives
    (r : A → ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (r₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (hr : ∀ a (y : U), (r a).inner y = G a y)
    (hr₀ : ∀ y : U, r₀.inner y = g₀ y)
    (hlim : ∀ m : ℕ, m ≤ 2 → TendstoLocallyUniformlyOn (fun a ↦ iteratedFDeriv ℝ m (G a))
      (iteratedFDeriv ℝ m g₀) l U) :
    TendstoLocallyUniformly (fun a ↦ (r a).riemannCurvatureNorm) r₀.riemannCurvatureNorm l := by
  apply tendstoLocallyUniformlyOn_univ.1
  rw [isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
    r₀.continuous_riemannCurvatureNorm.continuousOn]
  intro x _
  refine tendsto_riemannCurvatureNorm_of_tendsto_coordinateDerivatives (r ∘ Prod.fst) r₀
    (fun p ↦ hr p.1) hr₀ Prod.snd fun m hm ↦ ?_
  have hc := ContinuousOn.continuousOn_iteratedFDeriv (r₀.contDiffOn_of_inner_eq hr₀)
    U.isOpen (by simp : (m : ℕ∞ω) ≤ ∞)
  have h := (U.isOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hc).1
    (hlim m hm) x x.property
  exact h.comp (tendsto_fst.prodMk (continuous_subtypeVal.continuousAt.tendsto.comp tendsto_snd))

/-- On every compact subset of a common open coordinate domain, assume the metric
coefficients and their derivatives of every order are eventually uniformly bounded,
and the metrics eventually dominate a positive multiple of the squared norm. Then
a subsequence converges smoothly on compact subsets, and its full curvature norms
converge locally uniformly. -/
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
      TendstoLocallyUniformly (fun i ↦ (r (σ i)).riemannCurvatureNorm)
        r₀.riemannCurvatureNorm atTop := by
  have hsymm (i : ℕ) (x : E) (hx : x ∈ U) (u v : E) : g i x u v = g i x v u := by
    have h := (r i).symm ⟨x, hx⟩ u v
    rw [hr i ⟨x, hx⟩] at h
    exact h
  obtain ⟨σ, hσ, g₀, r₀, hg₀, hpair, _, hlim⟩ :=
    exists_strictMono_tendstoUniformlyOn_iteratedFDeriv_of_bilinear
      (fun i ↦ (r i).contDiffOn_of_inner_eq (hr i)) hsymm hbound hpos
  refine ⟨σ, hσ, g₀, r₀, hg₀, hpair, hlim, ?_⟩
  refine tendstoLocallyUniformly_riemannCurvatureNorm_of_coordinateDerivatives (r ∘ σ) r₀
    (fun i ↦ hr (σ i)) hpair fun m _ ↦ ?_
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen).2
    fun K hKU hK ↦ hlim m K hK hKU

end Bundle.ContMDiffRiemannianMetric
