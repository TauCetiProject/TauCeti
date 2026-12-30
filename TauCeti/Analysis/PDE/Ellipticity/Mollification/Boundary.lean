/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PDE.Ellipticity.SobolevCoefficients
import TauCeti.Analysis.Sobolev.LipschitzDomain.SegmentCondition
import TauCeti.Analysis.Sobolev.Wkp.Mollification.Seminorm
import TauCeti.Topology.Instances.Matrix

/-!
# Smoothing elliptic coefficients of Sobolev class up to a Lipschitz boundary

Let `a` be a coefficient field on an open set `Ω ⊆ ℝⁿ`, uniformly elliptic with constants `λ ≤ Λ`,
with entries in `W^{m+1,∞}(Ω)`. Near a boundary point `x₀` at which `Ω` is the region above a
Lipschitz graph, `a` is a limit of fields that are smooth up to the boundary, uniformly in all the
quantities which the regularity theory uses
(`TauCeti.PDE.exists_opens_forall_exists_seq_contDiffOn_tendsto_ae`): there are an open
neighbourhood `N` of `x₀`, depending only on `Ω`, and fields `a'ₖ` on `Ω` which

* are uniformly elliptic on `Ω` with the same constants `λ`, `Λ`,
* have entries of class `C^∞` on `N`, whose derivatives of order `l ≤ m + 1` are bounded on `Ω ∩ N`
  by the seminorms of order `l` of the entries of `a`, and
* converge to `a` almost everywhere on `Ω`.

Elements of `W^{m+1,∞}(Ω)` are not limits of smooth functions in the norm, so almost everywhere
convergence with uniform bounds is the natural substitute. It suffices to pass from estimates for
smooth coefficients to estimates for coefficients of Sobolev class.

## The argument

Let `n` be the upward normal of the chart at `x₀`. On `N`, the entries of `a'ₖ` are mollifications
of the entries of `a` at a radius `rₖ → 0`, evaluated at `x + sₖ n`, where `sₖ = (L + 1) rₖ` and `L`
is the Lipschitz constant of the graph; off `N`, `a'ₖ = a`. By the segment condition
(`Set.IsLipschitzChart.mem_of_dist_add_smul_le`) the ball of radius `rₖ` around `x + sₖ n` lies in
`Ω` for `x ∈ Ω ∩ N`, so the mollification at `x + sₖ n` is a mean of values of `a` on `Ω`. The
operators of the elliptic matrices with constants `λ`, `Λ` form a closed convex set, so the mean is
elliptic with these constants, and its derivatives are means of the weak derivatives of `a`. No
cutoff is needed at `∂N`, since ellipticity is a pointwise condition and only the restriction of
`a'ₖ` to `N` has to be smooth.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.3.3, Theorem 3 (the shifted
  mollification near a boundary point).
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 3.22.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- The entrywise mollification of a coefficient field that is almost everywhere elliptic on `Ω` is
elliptic with the same constants at every point whose bump ball lies in `Ω`. -/
private theorem toEuclideanCLM_smoothField_mem_ellipticCLMSet [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (f : ι → ι → Lp ℝ ∞ (mu.restrict Omega))
    (hf : ∀ i j, f i j =ᵐ[mu.restrict Omega] fun x => a x i j)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ ι)) {x : EuclideanSpace ℝ ι}
    (hx : ball x φ.rOut ⊆ Omega) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j => Wkp.smoothField φ (f i j) x) ∈
      ellipticCLMSet lam Lam := by
  have hO := Omega.isOpen.measurableSet
  -- Work with the entries as a function into `ι → ι → ℝ`, a normed space; `T` is the operator of
  -- the matrix with given entries.
  let T : (ι → ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)).toAlgEquiv.toLinearMap ∘ₗ
      (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hT (M : ι → ι → ℝ) : T M = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of M) := by simp [T]
  set g : EuclideanSpace ℝ ι → ι → ι → ℝ := fun y i j =>
    (Omega : Set (EuclideanSpace ℝ ι)).indicator (f i j) y
  have hgm : MemLp g ∞ mu := memLp_pi_iff.2 fun i => memLp_pi_iff.2 fun j =>
    (memLp_indicator_iff_restrict hO.nullMeasurableSet).2 (Lp.memLp (f i j))
  have hg : LocallyIntegrable g mu := hgm.locallyIntegrable le_top
  have hconv : (φ.normed mu ⋆[lsmul ℝ ℝ, mu] g) x = fun i j => Wkp.smoothField φ (f i j) x := by
    funext i j
    rw [Wkp.smoothField_def]
    exact (ContinuousLinearMap.convolution_lsmul_comp_comm
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i))
      (φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed hg x)).symm
  have hmem := φ.normed_convolution_mem_of_convex_of_forall_mem_ball (μ := mu) (x := x)
    ((convex_ellipticCLMSet lam Lam).linear_preimage T)
    ((isClosed_ellipticCLMSet lam Lam).preimage T.continuous_of_finiteDimensional) hg (by
      filter_upwards [(ae_restrict_iff' hO).1 (eventually_all.2 fun i => eventually_all.2 (hf i))]
        with y hy hyb
      have hyO := hx hyb
      have hga : Matrix.of (g y) = a y := by
        ext i j
        simp only [Matrix.of_apply, g, indicator_of_mem hyO, hy hyO i j]
      rw [mem_preimage, hT, hga]
      exact (toEuclideanCLM_mem_ellipticCLMSet_iff _).2 ((uniformlyEllipticOn_iff.1 ha).2.2 hyO))
  rwa [mem_preimage, hT, hconv] at hmem

/-- **Smoothing elliptic coefficients of Sobolev class up to a Lipschitz boundary.** Let `x₀` lie in
the cylinder of a chart in which `Ω` is the region above a Lipschitz graph. There is an open
neighbourhood `N` of `x₀`, depending only on `Ω`, the chart and `x₀`, with the following property.
Let `a` be uniformly elliptic on `Ω` with constants `λ`, `Λ`, with entries the values of
`Aⁱʲ ∈ W^{m+1,∞}(Ω)`. Then there are measurable coefficient fields `a' k`, uniformly elliptic on `Ω`
with the same constants `λ`, `Λ`, which converge to `a` almost everywhere on `Ω`, whose entries are
of class `C^∞` on `N` and satisfy

`‖Dˡ (a' k)ⁱʲ x‖ ≤ |Aⁱʲ|_{l,∞}` for `x ∈ Ω ∩ N` and `l ≤ m + 1`.

Off `N` the fields `a' k` agree with `a`, and no smoothness is claimed there. -/
theorem exists_opens_forall_exists_seq_contDiffOn_tendsto_ae [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {γ : E → ℝ} {L : ℝ≥0} {h r : ℝ}
    (hc : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzChart e γ L h r) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : e x₀ ∈ normalCylinder h r) :
    ∃ N : Opens (EuclideanSpace ℝ ι), x₀ ∈ N ∧
      ∀ {m : ℕ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
        (A : ι → ι → Wkp mu Omega ∞ (m + 1)),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        (∀ i j, (Wkp.value (m + 1) (A i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
          fun x => a x i j) →
        ∃ a' : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ,
          (∀ k, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a' k) lam Lam) ∧
          (∀ k, AEStronglyMeasurable (a' k) (mu.restrict Omega)) ∧
          (∀ k i j, ContDiffOn ℝ ∞ (fun x => a' k x i j) N) ∧
          (∀ k i j l (hl : l ≤ m + 1), ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ N,
            ‖iteratedFDeriv ℝ l (fun y => a' k y i j) x‖ ≤ Wkp.seminorm (m + 1) l hl (A i j)) ∧
          ∀ᵐ x ∂mu.restrict Omega, Tendsto (fun k => a' k x) atTop (𝓝 (a x)) := by
  classical
  obtain ⟨N, φ, v, hN, hφ, hv, hball⟩ := hc.exists_opens_exists_seq_closedBall_add_subset hx₀
  refine ⟨N, hN, fun {m a lam Lam} A ha hA => ?_⟩
  set f : ι → ι → Lp ℝ ∞ (mu.restrict Omega) := fun i j => Wkp.value (m + 1) (A i j)
  set b : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun k x =>
    Matrix.of fun i j => Wkp.smoothField (φ k) (f i j) (x + v k)
  have hb_apply : ∀ k x i j, b k x i j = Wkp.smoothField (φ k) (f i j) (x + v k) :=
    fun _ _ _ _ => Matrix.of_apply ..
  have hb : ∀ k i j, ContDiff ℝ ∞ fun x => b k x i j := fun k i j => by
    simp only [hb_apply]
    exact (Wkp.contDiff_smoothField (φ k) (f i j)).comp (contDiff_id.add contDiff_const)
  set a' : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun k => (N : Set _).piecewise (b k) a
  have ha'N : ∀ k, ∀ x ∈ N, a' k x = b k x := fun k x hx => piecewise_eq_of_mem _ _ _ hx
  have ha'N' : ∀ k, ∀ x ∉ N, a' k x = a x := fun k x hx => piecewise_eq_of_notMem _ _ _ hx
  refine ⟨a', fun k => ?_, fun k => ?_, fun k i j => ?_, fun k i j l hl x hx => ?_, ?_⟩
  · refine uniformlyEllipticOn_of_forall_toEuclideanCLM_mem ha.pos ha.le fun x hx => ?_
    by_cases hxN : x ∈ N
    · rw [ha'N k x hxN]
      exact toEuclideanCLM_smoothField_mem_ellipticCLMSet ha f hA (φ k)
        (ball_subset_closedBall.trans (hball k x ⟨hx, hxN⟩))
    · rw [ha'N' k x hxN]
      exact (toEuclideanCLM_mem_ellipticCLMSet_iff _).2 ((uniformlyEllipticOn_iff.1 ha).2.2 hx)
  · exact AEStronglyMeasurable.piecewise N.isOpen.measurableSet.nullMeasurableSet
      (continuous_matrix fun i j => (hb k i j).continuous).aestronglyMeasurable
      (aestronglyMeasurable_of_wkp_top A hA).restrict
  · exact (hb k i j).contDiffOn.congr fun x hx => by rw [ha'N k x hx]
  · have heq : (fun y => a' k y i j) =ᶠ[𝓝 x] fun y => Wkp.smoothField (φ k) (f i j) (y + v k) :=
      eventually_of_mem (N.isOpen.mem_nhds hx.2) fun y hy => by
        simp only [ha'N k y hy, hb_apply]
    rw [(heq.iteratedFDeriv ℝ l).eq_of_nhds, iteratedFDeriv_comp_add_right]
    exact Wkp.norm_iteratedFDeriv_smoothField_value_top_le hl (A i j) (φ k) (hball k x hx)
  · -- The mollifications converge wherever `a` agrees with its continuous representative `g`.
    obtain ⟨g, hgL, hga, hAg, -⟩ := exists_locallyLipschitzOn_ae_eq_of_wkp_top A hA
    filter_upwards [hga, ae_restrict_mem Omega.isOpen.measurableSet] with x hxa hx
    by_cases hxN : x ∈ N
    · refine Tendsto.congr (fun k => (ha'N k x hxN).symm)
        (Matrix.tendsto_iff_tendsto_apply.2 fun i j => ?_)
      simp only [← hxa, hb_apply]
      exact Wkp.tendsto_smoothField_of_continuousAt (hAg i j) hx
        ((hgL i j).continuousOn.continuousAt (Omega.isOpen.mem_nhds hx)) hφ
        (by simpa using hv.const_add x)
    · exact tendsto_const_nhds.congr fun k => (ha'N' k x hxN).symm

end TauCeti.PDE
