/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.Compactness
public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Compactness.ManifoldTarget
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import TauCeti.Geometry.Manifold.MFDeriv.Norm
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Regularity
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Compactness of pseudoholomorphic maps into a manifold under gradient bounds

Let `u n : X → M` be weakly pseudoholomorphic maps from a second-countable Riemann surface into a
manifold `M` with a continuous Riemannian metric, for almost complex structures `J n` and
inhomogeneous terms `ν n` converging in `C^ℓ` in every pair of preferred charts. Suppose that the
domains `U n` exhaust `X`, that on each compact set the images eventually stay in a compact subset
of `M`, and that the Riemannian norms of the weak differentials, read in the source charts, are
eventually bounded in `Lᵖ` on patches with compact closure in a chart, for some `2 < p < ∞`. Then
a subsequence converges locally uniformly to a map `v` of class `C^ℓ` which is weakly
pseudoholomorphic for the limiting data, and in every pair of preferred charts the derivatives of
order at most `ℓ` converge locally uniformly on the part of the source chart that `v` maps into
the target chart
(`exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn_of_eLpNorm_le`).

This assembles the two steps of McDuff–Salamon's proof of their Theorem B.4.2 with Remark B.4.3
for manifold targets: the `C⁰` step
`exists_subseq_tendstoLocallyUniformly_of_hasWeakMFDerivOnGroupoid`, and the passage from `C⁰`
to `C^ℓ` convergence in
`isWeakPseudoholomorphic_of_tendstoLocallyUniformly_of_isWeakPseudoholomorphicOn` and
`tendstoLocallyUniformlyOn_iteratedFDeriv_of_isWeakPseudoholomorphicOn`. The second step
bounds the differentials read in a target chart; on a compact part of the chart these are
controlled by the Riemannian norms (`IsCompact.exists_forall_eLpNorm_chartTangentHom_le`), which
turns the `Lᵖ` bounds of the first step into those of the second
(`exists_eventually_eLpNorm_chartTangentHom_le`).

When the differentials are bounded pointwise rather than in `Lᵖ`, as in McDuff–Salamon's
Theorem 4.1.1, the same conclusion holds
(`exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn_of_norm_mfderiv_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012: Theorem 4.1.1, Theorem B.4.2 and
  Remark B.4.3.
-/

public section

open Bundle Filter Function IsManifold MeasureTheory Set TopologicalSpace Topology Uniformity
open scoped ContDiff ENNReal Manifold NNReal TauCeti.ComplexManifold Topology

noncomputable section

namespace TauCeti

section ChartNorm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace F X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]

/-- **From Riemannian norms to a target chart.** Let `K` be a compact subset of the target of the
extended chart at `y`. There is a constant `C`, the same for all exponents `p`, such that the
following holds for every source chart `q`, every tangent-space homomorphism `du` along a map `u`
and every measure `μ`. If `du` read in `q` and in the chart at `y` is a.e. strongly measurable for
`μ`, and `u ∘ q.symm` takes almost all points into the part of the chart at `y` over `K`, then the
`Lᵖ(μ)` norm of this reading is at most `C` times that of the Riemannian norm of `du` read in `q`.

Measurability is needed because `eLpNorm` is `∞` on functions that are not a.e. strongly
measurable. -/
theorem _root_.IsCompact.exists_forall_eLpNorm_chartTangentHom_le {K : Set E} (hK : IsCompact K)
    (y : M) (hKe : K ⊆ (extChartAt I y).target) :
    ∃ C : ℝ≥0, ∀ (p : ℝ≥0∞) (q : OpenPartialHomeomorph X F) (u : X → M)
      (du : ∀ x, TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace I (u x)) (μ : Measure F),
      AEStronglyMeasurable (chartTangentHom 𝓘(ℝ, F) I q (chartAt H y) u du) μ →
      (∀ᵐ z ∂μ, u (q.symm z) ∈ (extChartAt I y).source ∩ extChartAt I y ⁻¹' K) →
      eLpNorm (chartTangentHom 𝓘(ℝ, F) I q (chartAt H y) u du) p μ ≤
        C * eLpNorm (fun z ↦ ‖q.sourceChartTangentHom u du z‖) p μ := by
  obtain ⟨C, hC0, hC⟩ := hK.exists_pos_forall_norm_mvfderiv_extChartAt_le y hKe
  refine ⟨C.toNNReal, fun p q u du μ hmeas hμ ↦ ?_⟩
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (hμ.mono fun z hz ↦ ?_) p
  rw [chartTangentHom_eq_mvfderiv_comp_sourceChartTangentHom, ← extChartAt]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC _ hz) (Real.le_norm_self _) (norm_nonneg _) hC0.le)

end ChartNorm

section ChartBounds

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
  {p : ℝ≥0∞}

/-- **Bounds on the differentials in a pair of charts.** Let the open sets `U n` eventually contain
each compact subset of `X`, and let `du n` be a weak differential of `u n` on `U n`. Suppose that
the Riemannian norms of `du n`, read in the preferred chart `q` at `x`, are bounded in `Lᵖ(W)` for
all large `n`, on every open `W` with compact closure in the target of `q`. Then the differentials
read in `q` and in the preferred chart at `y` are bounded in `Lᵖ(W)` for all large `n`, on every
such `W` whose closure the maps `u n ∘ q.symm` eventually send into the part of the chart at `y`
over a compact subset of its target. This is the gradient hypothesis of
`tendstoLocallyUniformlyOn_iteratedFDeriv_of_isWeakPseudoholomorphicOn`. -/
theorem exists_eventually_eLpNorm_chartTangentHom_le {u : ℕ → X → M}
    {du : ∀ n x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u n x)} {U : ℕ → Set X}
    (hOpen : ∀ n, IsOpen (U n)) (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hdu : ∀ n, HasWeakMFDerivOn I (u n) (du n) (U n)) (x : X) (y : M)
    (hGrad : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ (chartAt ℂ x).target → ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (fun z ↦ ‖(chartAt ℂ x).sourceChartTangentHom (u n) (du n) z‖)
          p (volume.restrict W) ≤ B) :
    let q := chartAt ℂ x
    let ψ := chartAt H y
    let e := ψ.extendTrans I (Homeomorph.refl E)
    ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ q.target →
      ∀ K : Set E, IsCompact K → K ⊆ e.target →
      (∀ᶠ n in atTop, MapsTo (u n ∘ q.symm) (closure (W : Set ℂ)) (e.source ∩ e ⁻¹' K)) →
      ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (chartTangentHom 𝓘(ℝ, ℂ) I q ψ (u n) (du n)) p (volume.restrict W) ≤ B := by
  intro q ψ e W hWc hWq K hK hKe hmaps
  have he : e.toPartialEquiv = extChartAt I y := by
    rw [extChartAt, ← OpenPartialHomeomorph.toPartialEquiv_extendTrans_refl]
  have hKe' : K ⊆ (extChartAt I y).target := he ▸ hKe
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨C, hC⟩ := hK.exists_forall_eLpNorm_chartTangentHom_le (F := ℂ) (X := X) y hKe'
  obtain ⟨B, hB⟩ := hGrad W hWc hWq
  have hQ : IsCompact (q.symm '' closure (W : Set ℂ)) :=
    hWc.image_of_continuousOn (q.continuousOn_symm.mono hWq)
  refine ⟨C * B, ?_⟩
  filter_upwards [hmaps, hB, hU _ hQ] with n hn hBn hQn
  have hmem (z : ℂ) (hz : z ∈ (W : Set ℂ)) :
      u n (q.symm z) ∈ (extChartAt I y).source ∩ extChartAt I y ⁻¹' K := by
    rw [← he]
    exact hn (subset_closure hz)
  -- The weak differential read in the two charts is locally integrable on a set containing `W`.
  have hmeas : AEStronglyMeasurable (chartTangentHom 𝓘(ℝ, ℂ) I q ψ (u n) (du n))
      (volume.restrict W) := by
    obtain ⟨hc, h⟩ := (hasWeakMFDerivOn_iff (hOpen n)).1 (hdu n)
    refine ((h q (IsManifold.chart_mem_maximalAtlas x) ψ
      (IsManifold.chart_mem_maximalAtlas y)).locallyIntegrableOn_deriv.aestronglyMeasurable
        ).mono_measure (Measure.restrict_mono (fun z hz ↦ ?_) le_rfl)
    exact ⟨hWq (subset_closure hz), hQn ⟨z, subset_closure hz, rfl⟩,
      extChartAt_source I y ▸ (hmem z hz).1⟩
  calc _ ≤ C * eLpNorm (fun z ↦ ‖q.sourceChartTangentHom (u n) (du n) z‖)
        p (volume.restrict W) :=
        hC p q _ _ _ hmeas (ae_restrict_of_forall_mem W.isOpen.measurableSet hmem)
    _ ≤ C * B := by gcongr
    _ = ((C * B : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul]

end ChartBounds

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [UniformSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
  {ℓ : ℕ} {p : ℝ≥0∞}

/-- **Compactness of weak pseudoholomorphic maps into a manifold** (McDuff–Salamon, Theorem B.4.2
with Remark B.4.3, interior case with manifold target, for data converging in `C^ℓ` and a fixed
complex structure on the domain). Let `X` be a second-countable Riemann surface and `M` a
manifold whose tangent spaces carry a continuous Riemannian metric, and let `2 < p < ∞` and
`1 ≤ ℓ`. Let every compact subset of `X` lie in the open set `U n` for all large `n`, and let
`u n` be weakly pseudoholomorphic for `(J n, ν n)` on `U n`, with weak differential `du n`.
Suppose that
* in every pair of preferred charts, at `x` in `X` and at `y` in `M`, every derivative of order
  `k ≤ ℓ` of the chart data of `J n` and of `ν n` converges locally uniformly to that of `J₀` and
  of `ν₀` (`hJt`, `hνt`);
* for every compact `Q ⊆ X` the images `u n (Q)` lie in one compact subset of `M` for all large
  `n` (`hImage`);
* on every open `W` with compact closure in the target of a preferred chart of `X`, the Riemannian
  norms of `du n` read in that chart are bounded in `Lᵖ(W)` for all large `n` (`hGrad`).

Then a subsequence `u (φ n)` converges locally uniformly on `X` to a map `v` of class `C^ℓ` that
is weakly pseudoholomorphic for `(J₀, ν₀)`. In every pair of preferred charts the chart expressions
converge together with their derivatives of every order `k ≤ ℓ`, locally uniformly on the part of
the source chart target that `v` maps into the target chart.

The bound on images is needed: the constant maps `u n = n` from `ℂ` to `ℂ`, for `J = i`, satisfy
every other hypothesis and have no convergent subsequence. -/
theorem exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn_of_eLpNorm_le
    [SecondCountableTopology X] [T2Space M] [(𝓤 M).IsCountablyGenerated]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hℓ : 1 ≤ ℓ)
    {J : ℕ → ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
    {ν : ∀ n, InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ)
      (J n)}
    {J₀ : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
    {ν₀ : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ) J₀}
    {u : ℕ → X → M} {U : ℕ → Set X} (hOpen : ∀ n, IsOpen (U n))
    (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hu : ∀ n, IsWeakPseudoholomorphicOn (J n) (ν n) p (u n) (U n))
    {du : ∀ n x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u n x)}
    (hdu : ∀ n, HasWeakMFDerivOn I (u n) (du n) (U n))
    (hJt : ∀ (x : X) (y : M),
           let q := chartAt ℂ x
           let e := (chartAt H y).extendTrans I (Homeomorph.refl E)
           ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
             (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ (J n).chartField q e z.1 z.2)
             (iteratedFDeriv ℝ k fun z : ℂ × E ↦ J₀.chartField q e z.1 z.2)
             atTop (q.target ×ˢ (extChartAt I y).target))
    (hνt : ∀ (x : X) (y : M),
           let q := chartAt ℂ x
           let e := (chartAt H y).extendTrans I (Homeomorph.refl E)
           ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
             (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ (ν n).chartTerm q e z.1 z.2)
             (iteratedFDeriv ℝ k fun z : ℂ × E ↦ ν₀.chartTerm q e z.1 z.2)
             atTop (q.target ×ˢ (extChartAt I y).target))
    (hImage : ∀ Q : Set X, IsCompact Q →
      ∃ K : Set M, IsCompact K ∧ ∀ᶠ n in atTop, MapsTo (u n) Q K)
    (hGrad : ∀ (x : X) (W : Opens ℂ), IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ (chartAt ℂ x).target → ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (fun z ↦ ‖(chartAt ℂ x).sourceChartTangentHom (u n) (du n) z‖)
          p (volume.restrict W) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → M, IsWeakPseudoholomorphic J₀ ν₀ p v ∧
      ContMDiff 𝓘(ℝ, ℂ) I ℓ v ∧ TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop ∧
      ∀ (x : X) (y : M) (k : ℕ), (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt I y ∘ u (φ n) ∘ (chartAt ℂ x).symm))
        (iteratedFDeriv ℝ k (extChartAt I y ∘ v ∘ (chartAt ℂ x).symm)) atTop
        ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (v ⁻¹' (chartAt H y).source)) := by
  -- The `C⁰` step.
  obtain ⟨φ, hφ, v, hv, hconv⟩ :=
    exists_subseq_tendstoLocallyUniformly_of_hasWeakMFDerivOnGroupoid hOpen hdu hU hImage hp hGrad
  have hφt := hφ.tendsto_atTop
  -- The bounds on the differentials read in a pair of charts, along the subsequence.
  have hU' (Q : Set X) (hQ : IsCompact Q) : ∀ᶠ n in atTop, Q ⊆ U (φ n) :=
    hφt.eventually (hU Q hQ)
  have hGrad' (x : X) (y : M) := exists_eventually_eLpNorm_chartTangentHom_le
    (u := fun n ↦ u (φ n)) (fun n ↦ hOpen (φ n)) hU' (fun n ↦ hdu (φ n)) x y
    fun W hWc hWq ↦ (hGrad x W hWc hWq).imp fun _ hB ↦ hφt.eventually hB
  -- The passage from `C⁰` to `C^ℓ` along the subsequence.
  have hJt' (x : X) (y : M) (k : ℕ) (hk : (k : ℕ∞) ≤ ℓ) := (hJt x y k hk).comp_tendsto hφt
  have hνt' (x : X) (y : M) (k : ℕ) (hk : (k : ℕ∞) ≤ ℓ) := (hνt x y k hk).comp_tendsto hφt
  have hvJ : IsWeakPseudoholomorphic J₀ ν₀ p v :=
    isWeakPseudoholomorphic_of_tendstoLocallyUniformly_of_isWeakPseudoholomorphicOn
      (J := fun n ↦ J (φ n)) (ν := fun n ↦ ν (φ n)) hp hp' hℓ hv hconv (fun n ↦ hOpen (φ n)) hU'
      (fun n ↦ hu (φ n)) (fun n ↦ hdu (φ n)) (fun x ↦ hJt' x (v x)) (fun x ↦ hνt' x (v x))
      fun x ↦ hGrad' x (v x)
  refine ⟨φ, hφ, v, hvJ, hvJ.contMDiff hp, hconv, fun x y k hk ↦ ?_⟩
  have h := tendstoLocallyUniformlyOn_iteratedFDeriv_of_isWeakPseudoholomorphicOn
    (J := fun n ↦ J (φ n)) (ν := fun n ↦ ν (φ n)) hp hp' hℓ hv hconv (fun n ↦ hOpen (φ n)) hU'
    (fun n ↦ hu (φ n)) (fun n ↦ hdu (φ n)) x y (hJt' x y) (hνt' x y) (hGrad' x y) k hk
  simpa only [OpenPartialHomeomorph.coe_extendTrans_refl, extChartAt] using h

/-- **Compactness under pointwise gradient bounds** (McDuff–Salamon, Theorem 4.1.1, for maps into
a manifold whose images on compact sets stay in compact sets, and data converging in `C^ℓ`).
This is
`exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn_of_eLpNorm_le`
with its `Lᵖ` bound replaced by a pointwise one: in every preferred chart of `X`, the operator
norms of the differentials of the chart expressions `u n ∘ (chartAt ℂ x).symm`, for the flat metric
of `ℂ` and the Riemannian metric of `M`, are bounded on each compact subset of the chart target
for all large `n` (`hBound`). The maps are then of class `C^ℓ` on `U n`, and their differentials
serve as weak differentials. -/
theorem
    exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn_of_norm_mfderiv_le
    [SecondCountableTopology X] [T2Space M] [(𝓤 M).IsCountablyGenerated]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hℓ : 1 ≤ ℓ)
    {J : ℕ → ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
    {ν : ∀ n, InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ)
      (J n)}
    {J₀ : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
    {ν₀ : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ) J₀}
    {u : ℕ → X → M} {U : ℕ → Set X} (hOpen : ∀ n, IsOpen (U n))
    (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hu : ∀ n, IsWeakPseudoholomorphicOn (J n) (ν n) p (u n) (U n))
    (hJt : ∀ (x : X) (y : M),
           let q := chartAt ℂ x
           let e := (chartAt H y).extendTrans I (Homeomorph.refl E)
           ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
             (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ (J n).chartField q e z.1 z.2)
             (iteratedFDeriv ℝ k fun z : ℂ × E ↦ J₀.chartField q e z.1 z.2)
             atTop (q.target ×ˢ (extChartAt I y).target))
    (hνt : ∀ (x : X) (y : M),
           let q := chartAt ℂ x
           let e := (chartAt H y).extendTrans I (Homeomorph.refl E)
           ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
             (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × E ↦ (ν n).chartTerm q e z.1 z.2)
             (iteratedFDeriv ℝ k fun z : ℂ × E ↦ ν₀.chartTerm q e z.1 z.2)
             atTop (q.target ×ˢ (extChartAt I y).target))
    (hImage : ∀ Q : Set X, IsCompact Q →
      ∃ K : Set M, IsCompact K ∧ ∀ᶠ n in atTop, MapsTo (u n) Q K)
    (hBound : ∀ (x : X) (Q : Set ℂ), IsCompact Q → Q ⊆ (chartAt ℂ x).target →
      ∃ c : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Q, ‖mfderiv 𝓘(ℝ, ℂ) I (u n ∘ (chartAt ℂ x).symm) z‖ ≤ c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → M, IsWeakPseudoholomorphic J₀ ν₀ p v ∧
      ContMDiff 𝓘(ℝ, ℂ) I ℓ v ∧ TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop ∧
      ∀ (x : X) (y : M) (k : ℕ), (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt I y ∘ u (φ n) ∘ (chartAt ℂ x).symm))
        (iteratedFDeriv ℝ k (extChartAt I y ∘ v ∘ (chartAt ℂ x).symm)) atTop
        ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (v ⁻¹' (chartAt H y).source)) := by
  have hreg (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) I ℓ (u n) (U n) := (hu n).contMDiffOn (hOpen n) hp
  have hℓ' : (1 : ℕ∞ω) ≤ (ℓ : ℕ∞ω) := by exact_mod_cast hℓ
  refine exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakPseudoholomorphicOn_of_eLpNorm_le
    hp hp' hℓ hOpen hU hu (fun n ↦ (hreg n).hasWeakMFDerivOn hℓ' (hOpen n)) hJt hνt hImage ?_
  intro x W hWc hWq
  let q := chartAt ℂ x
  have : IsContinuousRiemannianBundle ℂ (fun z : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ω)
  obtain ⟨c, hc⟩ := hBound x _ hWc hWq
  have hQ : IsCompact (q.symm '' closure (W : Set ℂ)) :=
    hWc.image_of_continuousOn (q.continuousOn_symm.mono hWq)
  obtain ⟨B, hB⟩ := exists_eLpNorm_le_of_ae_norm_le (μ := volume) (F := ℝ) (p := p)
    (s := (W : Set ℂ)) ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne c
  refine ⟨B, ?_⟩
  filter_upwards [hc, hU _ hQ] with n hn hQn
  -- On `closure W`, the source-chart reading of the differential has the norm of the differential
  -- of the chart expression, which is continuous there.
  have hun (z : ℂ) (hz : z ∈ closure (W : Set ℂ)) : ContMDiffAt 𝓘(ℝ, ℂ) I 1 (u n) (q.symm z) :=
    ((hreg n).contMDiffAt ((hOpen n).mem_nhds (hQn ⟨z, hz, rfl⟩))).of_le (by exact_mod_cast hℓ)
  have hq (z : ℂ) (hz : z ∈ closure (W : Set ℂ)) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 q.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (q.open_target.mem_nhds (hWq hz))
  have heq (z : ℂ) (hz : z ∈ closure (W : Set ℂ)) :
      ‖q.sourceChartTangentHom (u n) (fun x ↦ mfderiv 𝓘(ℝ, ℂ) I (u n) x) z‖ =
        ‖mfderiv 𝓘(ℝ, ℂ) I (u n ∘ q.symm) z‖ := by
    rw [q.sourceChartTangentHom_mfderiv ((hun z hz).mdifferentiableAt one_ne_zero)
      ((hq z hz).mdifferentiableAt one_ne_zero)]
    -- For the flat metric on `ℂ`, reading a tangent space of `ℂ` as `ℂ` is an isometry.
    have h : ((fromTangentSpaceₗᵢ z).symm : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z) =
        (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap :=
      ContinuousLinearMap.ext (fromTangentSpaceₗᵢ_symm_apply z)
    rw [← h]
    exact (mfderiv 𝓘(ℝ, ℂ) I (u n ∘ q.symm) z).opNorm_comp_linearIsometryEquiv _
  have hmeas : AEStronglyMeasurable
      (fun z ↦ ‖q.sourceChartTangentHom (u n) (fun x ↦ mfderiv 𝓘(ℝ, ℂ) I (u n) x) z‖)
      (volume.restrict W) := by
    refine (ContinuousOn.aestronglyMeasurable (fun z hz ↦ ?_) W.isOpen.measurableSet).congr
      ((ae_restrict_mem W.isOpen.measurableSet).mono fun z hz ↦ (heq z (subset_closure hz)).symm)
    exact ((hun z (subset_closure hz)).comp z
      (hq z (subset_closure hz))).continuousAt_norm_mfderiv.continuousWithinAt
  exact hB _ hmeas (ae_restrict_of_forall_mem W.isOpen.measurableSet fun z hz ↦
    (Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)).trans_le
      ((heq z (subset_closure hz)).trans_le (hn z (subset_closure hz))))

end TauCeti
