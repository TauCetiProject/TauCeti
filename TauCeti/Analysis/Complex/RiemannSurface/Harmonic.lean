/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.Conformal.Laplacian
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Harmonic maps on Riemann surfaces

The planar Laplacian scales by the squared norm of the derivative under a holomorphic
coordinate change. Thus harmonicity, defined in the preferred chart, holds in every
holomorphic chart. Harmonic maps to finite-dimensional real Euclidean spaces are
coordinatewise harmonic and smooth on the underlying real manifold.
-/

public noncomputable section

open Complex Filter Function IsManifold Laplacian Set Topology
open scoped ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-! ### Harmonic maps on a Riemann surface -/

section Harmonic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `u : X → F` into a real normed space is **harmonic at `p`** if its representative in the
preferred holomorphic chart at `p` is harmonic at `chartAt ℂ p p`. Because the planar Laplacian is
conformally covariant under holomorphic coordinate changes, any chart of the maximal holomorphic
atlas gives the same condition (`TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`). -/
def HarmonicAt (u : X → F) (p : X) : Prop :=
  InnerProductSpace.HarmonicAt (u ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)

theorem harmonicAt_def (u : X → F) (p : X) :
    HarmonicAt u p ↔ InnerProductSpace.HarmonicAt (u ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
  Iff.rfl

private theorem harmonicAt_comp_analyticAt {f : ℂ → F} {ψ : ℂ → ℂ} {z : ℂ}
    (hf : InnerProductSpace.HarmonicAt f (ψ z)) (hψ : AnalyticAt ℂ ψ z) :
    InnerProductSpace.HarmonicAt (f ∘ ψ) z := by
  refine ⟨hf.1.comp z (hψ.contDiffAt.restrict_scalars ℝ), ?_⟩
  filter_upwards [hψ.eventually_analyticAt,
    hψ.continuousAt.eventually hf.eventually] with w hψw hfw
  have hfw0 : Δ f (ψ w) = 0 := hfw.2.self_of_nhds
  simp [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul hfw.1 hψw.contDiffAt, hfw0]

/-- Postcomposing a harmonic map with a continuous real-linear map preserves harmonicity. -/
theorem HarmonicAt.comp_CLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : X → F} {p : X} (hu : HarmonicAt u p) (L : F →L[ℝ] G) :
    HarmonicAt (L ∘ u) p :=
  InnerProductSpace.HarmonicAt.comp_CLM hu L

section IsManifold

variable [IsManifold 𝓘(ℂ) 1 X]

omit [IsManifold 𝓘(ℂ) 1 X] in
private theorem harmonicAt_chart_change {u : X → F} {p : X} {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hp : p ∈ e.source) (hp' : p ∈ e'.source)
    (hu : InnerProductSpace.HarmonicAt (u ∘ e.symm) (e p)) :
    InnerProductSpace.HarmonicAt (u ∘ e'.symm) (e' p) := by
  have hψ : AnalyticAt ℂ (e ∘ e'.symm) (e' p) := TauCeti.analyticAt_symm_trans he' he hp' hp
  have hpt : (e ∘ e'.symm) (e' p) = e p := by simp [e'.left_inv hp']
  have heq : (u ∘ e.symm) ∘ (e ∘ e'.symm) =ᶠ[𝓝 (e' p)] u ∘ e'.symm := by
    have hsrc : e'.symm (e' p) ∈ e.source := by rwa [e'.left_inv hp']
    filter_upwards [e'.open_target.mem_nhds (e'.map_source hp'),
      (e'.continuousAt_symm (e'.map_source hp')).preimage_mem_nhds
        (e.open_source.mem_nhds hsrc)] with w _ hw'
    simp [e.left_inv hw']
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).1
    (harmonicAt_comp_analyticAt (hpt.symm ▸ hu) hψ)

/-- **Chart independence of harmonicity.** A map `u : X → F` is harmonic at `p` if and only if its
representative in any chart `e` of the maximal holomorphic atlas at `p` is harmonic at `e p`. -/
theorem harmonicAt_iff_of_mem_maximalAtlas {u : X → F} {p : X} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hp : p ∈ e.source) :
    HarmonicAt u p ↔ InnerProductSpace.HarmonicAt (u ∘ e.symm) (e p) :=
  ⟨harmonicAt_chart_change (chart_mem_maximalAtlas p) he (mem_chart_source ℂ p) hp,
    harmonicAt_chart_change he (chart_mem_maximalAtlas p) hp (mem_chart_source ℂ p)⟩

/-- **Harmonicity in chart coordinates.** For `e` in the maximal holomorphic atlas and
`z ∈ e.target`, `u` is harmonic at `e.symm z` if and only if `u ∘ e.symm` is harmonic at `z`. -/
theorem harmonicAt_symm_iff_of_mem_maximalAtlas {u : X → F} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {z : ℂ} (hz : z ∈ e.target) :
    HarmonicAt u (e.symm z) ↔ InnerProductSpace.HarmonicAt (u ∘ e.symm) z := by
  rw [harmonicAt_iff_of_mem_maximalAtlas he (e.map_target hz), e.right_inv hz]

/-- A map harmonic at `p` is harmonic at every point near `p`. -/
theorem HarmonicAt.eventually {u : X → F} {p : X} (hu : HarmonicAt u p) :
    ∀ᶠ q in 𝓝 p, HarmonicAt u q := by
  filter_upwards [(chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p),
    ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).eventually
      ((harmonicAt_def u p).1 hu).eventually] with q hqs hq
  exact (harmonicAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hqs).2 hq

/-- A map harmonic at `p` is `C²` at `p` on the underlying real manifold. -/
theorem HarmonicAt.contMDiffAt_two {u : X → F} {p : X} (hu : HarmonicAt u p) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) 2 u p := by
  have : IsManifold 𝓘(ℝ, ℂ) 2 X := IsManifold.restrictScalars_of_ne_zero 2 one_ne_zero ‹_›
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (u ∘ (chartAt ℂ p).symm ∘ chartAt ℂ p) p :=
      hu.1.continuousAt.comp ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p))
    refine hcont.congr ?_
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with q hq
    simp [(chartAt ℂ p).left_inv hq]
  · simpa [TauCeti.extChartAt_model_symm_eq_chartAt_symm,
      TauCeti.extChartAt_model_apply_eq_chartAt_apply] using hu.1.contDiffWithinAt

/-- A real-valued function harmonic at `p` is smooth (indeed real-analytic) at `p`. -/
theorem HarmonicAt.contMDiffAt {u : X → ℝ} {p : X} {n : WithTop ℕ∞} (hu : HarmonicAt u p) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) n u p := by
  rw [contMDiffAt_iff]
  refine ⟨hu.contMDiffAt_two.continuousAt, ?_⟩
  simpa [TauCeti.extChartAt_model_symm_eq_chartAt_symm,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using
    ((_root_.HarmonicAt.analyticAt ((harmonicAt_def u p).1 hu)).contDiffAt
      (n := n)).contDiffWithinAt

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A map into `EuclideanSpace ℝ ι` (for finite `ι`) is harmonic at `p` if and only if each of its
coordinates is harmonic at `p`. -/
theorem harmonicAt_euclideanSpace_iff {ι : Type*} [Fintype ι] {F : X → EuclideanSpace ℝ ι}
    {p : X} :
    HarmonicAt F p ↔ ∀ i : ι, HarmonicAt (fun q ↦ F q i) p := by
  classical
  refine ⟨fun h i ↦ h.comp_CLM (EuclideanSpace.proj i), fun h ↦ ?_⟩
  have hfin : ∀ s : Finset ι,
      InnerProductSpace.HarmonicAt
        (fun z ↦ ∑ i ∈ s, F ((chartAt ℂ p).symm z) i • EuclideanSpace.single i (1 : ℝ))
        (chartAt ℂ p p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hjs ih =>
      have hj : InnerProductSpace.HarmonicAt
          (fun z ↦ F ((chartAt ℂ p).symm z) j • EuclideanSpace.single j (1 : ℝ))
          (chartAt ℂ p p) :=
        ((harmonicAt_def _ p).1 (h j)).comp_CLM
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ)))
      simpa only [Finset.sum_insert hjs, Pi.add_def] using hj.add ih
  have hsum : (F ∘ (chartAt ℂ p).symm) =
      fun z ↦ ∑ i : ι, F ((chartAt ℂ p).symm z) i • EuclideanSpace.single i (1 : ℝ) := by
    ext z i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [HarmonicAt, hsum]
  exact hfin Finset.univ

/-- A harmonic map into `EuclideanSpace ℝ ι` is `C^n` at `p` for every `n`. -/
theorem HarmonicAt.contMDiffAt_euclideanSpace {ι : Type*} [Fintype ι]
    {F : X → EuclideanSpace ℝ ι} {p : X} {n : WithTop ℕ∞} (hF : HarmonicAt F p) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ ι) n F p := by
  have heq : F = fun q ↦ (EuclideanSpace.equiv ι ℝ).symm (fun i ↦ F q i) := by
    ext q i
    rfl
  rw [heq]
  exact (EuclideanSpace.equiv ι ℝ).symm.contDiff.contMDiff.contMDiffAt.comp p
    (contMDiffAt_pi_module_iff.2 fun i ↦ (harmonicAt_euclideanSpace_iff.1 hF i).contMDiffAt)

end IsManifold

end Harmonic

end TauCeti.RiemannSurface
