/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Decay
public import TauCeti.Topology.Sets.KuratowskiLimit
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Current.Mass.FormCurrent
import TauCeti.Geometry.Manifold.Current.Mass.SequentialCompactness
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.BishopGromov.Complete
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.MetricSpace.Closeds

/-!
# The support of the weak limits of the curvature currents of large-parameter solutions

On a closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure `j`, take
solutions `(χ n, θ n)` of the Seiberg–Witten equations perturbed by `r n • ω`, with bounded forcing
(`TauCeti.SeibergWitten.IsLargeParameterSolution`), at parameters `r n → ∞`. Their components on the
canonical line are sections `α n` of a Hermitian line `(L, J_L, ∇^L)`
(`TauCeti.SeibergWitten.IsCanonicalLineInclusion`), on which the solutions define the connections
`∇^L + θ n ⊗ J_L`. Let `F_a` be the curvature of such a connection.

Suppose that the zero sets of the `α n` converge to a set `Z₀` in the sense of Kuratowski
(`TauCeti.IsKuratowskiLimit`), which holds along a subsequence. This file proves that `Z₀` is the
limit of the solutions in two further ways.

* On compact sets disjoint from `Z₀` the solutions converge to the vacuum at the rate `C / r n`, in
  the sense of `TauCeti.SeibergWitten.IsNearVacuumAt`. In particular the sets `{|α n|² ≤ σ}` with
  `σ < 1` have the same limit `Z₀` as the zero sets.
* Every weak limit of the curvature currents `ζ ↦ ∫ (i F_a / 2π) ∧ ζ` has distributional support
  exactly `Z₀`.

So the closed positive current which Taubes's compactness theorem extracts from the solutions
(`TauCeti.SeibergWitten.exists_forall_isPositive_of_mapClusterPt_formCurrent_lineCurvatureForm`)
is supported on the limit of the zeros of the solutions.

## The argument

1. A compact set disjoint from `Z₀` eventually has a positive distance `δ` to the zeros of `α n`. By
   the exponential decay away from the zeros
   (`TauCeti.SeibergWitten.exists_forall_isNearVacuumAt_of_forall_le_dist`) the fields differ from
   the vacuum by `C (1 / r + exp (-c √r δ))`, and the exponential is at most `1 / r` for large `r`.
2. The curvature current has the same weak limits as Taubes's cutoff current, which vanishes where
   `|α n|² > 1 / 2`. So the weak limits vanish off `Z₀`.
3. Let `x ∈ Z₀` and let `σ` be small. For large `n` there is a zero of `α n` within `σ` of `x`, so
   the defect energy of the ball of radius `2 σ` about `x` is at least `a σ²`. The defect density is
   at most `⟪ω, i F_a⟫` up to a constant, so the pairing of `i F_a` with `f ω`, for a cutoff `f`
   supported in the ball of radius `3 σ`, is at least `a σ² - b σ⁴`. This is positive for small `σ`,
   and the bound passes to the limit.

## Main results

* `TauCeti.SeibergWitten.exists_forall_eventually_isNearVacuumAt_of_isKuratowskiLimit`: convergence
  to the vacuum away from the limit of the zeros, with the rate `C / r`.
* `TauCeti.SeibergWitten.tendstoUniformlyOn_norm_sq_of_isLargeParameterSolution`: `|α n|² → 1`
  uniformly on compact sets disjoint from `Z₀`.
* `TauCeti.SeibergWitten.isKuratowskiLimit_setOf_norm_sq_le_of_isLargeParameterSolution`: the sets
  `{|α n|² ≤ σ}` converge to `Z₀`.
* `TauCeti.SeibergWitten.dsupport_eq_of_mapClusterPt_formCurrent_lineCurvatureForm`: the support of
  the weak limits is `Z₀`.
* `TauCeti.SeibergWitten.`
  `exists_strictMono_isKuratowskiLimit_dsupport_of_isLargeParameterSolution`: extraction of a
  subsequence along which the currents converge and the zero sets converge to the support of the
  limit.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter Module MeasureTheory Metric TauCeti.Manifold CovariantDerivative
  Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

/-! ### Arithmetic -/

/-- `exp (-(a √r)) ≤ 1 / r` for large `r`, when `a > 0`. -/
private theorem eventually_exp_neg_mul_sqrt_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in atTop, Real.exp (-(a * √r)) ≤ 1 / r := by
  filter_upwards [((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_sqrt_atTop.const_mul_atTop ha)).eventually_le_const (sq_pos_of_pos ha),
    eventually_gt_atTop 0] with r h hr
  have h₁ : a ^ 2 * (r * Real.exp (-(a * √r))) ≤ a ^ 2 * 1 := by
    simpa [mul_pow, Real.sq_sqrt hr.le, mul_assoc] using h
  exact (le_div_iff₀' hr).2 (le_of_mul_le_mul_left h₁ (by positivity))

/-! ### The pairing of the curvature with cutoffs of the symplectic form -/

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}
  (hjo : j.IsCompatibleOrientation oM)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The current of a two-form `F` on the test form `f ω`, for the symplectic form `ω`, is
`∫ f ⟪ω, F⟫`. -/
private theorem formCurrent_smulLeftCLM_kahlerTwoForm (F : SmoothForm I M ℝ 2)
    (f : C^∞⟮I, M; ℝ⟯) :
    oM.formCurrent (j := 2) (l := 2) F.val (BundleTest.smulLeftCLM f
      (TestForm.ofSmoothForm (j.kahlerTwoForm hjo.inner_apply_apply)
        (isClosed_tsupport _).isCompact)) =
      ∫ x, f x * alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (F.val x) ∂riemannianVolume I M := by
  rw [Manifold.Orientation.formCurrent_apply_eq_integral_inner oM
    (F.isSmoothForm.of_le (by simp))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have : Fact (finrank ℝ (TangentSpace I x) = 4) := oM.fact_finrank_tangentSpace x
  have hω := congrArg (fun G : SmoothForm I M ℝ 2 ↦ G.val x) hjo.hodgeStar_kahlerTwoForm
  have hη := congrArg (alternatingFormEquiv (TangentSpace I x) 2).symm hω
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply,
    Orientation.alternatingFormEquiv_symm_formHodgeStar] at hη
  have hf := TestForm.formEquiv_smulLeftCLM f (TestForm.ofSmoothForm
    (j.kahlerTwoForm hjo.inner_apply_apply) (isClosed_tsupport _).isCompact)
  have hfx := congrArg (fun s ↦ s x) hf
  simp only [BundleTest.smulLeftCLM_apply, TestForm.coe_formEquiv_ofSmoothForm] at hfx
  simp only [hfx, RoughForm.hodgeStar_apply]
  rw [Orientation.alternatingFormEquiv_symm_formHodgeStar, map_smul, real_inner_smul_left,
    alternatingFormInner_apply]
  exact congrArg (f x * ·)
    (Orientation.inner_hodgeStar_right_of_hodgeStar_eq_self _ even_two _ hη _)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The current of a continuous form `F` vanishes on the test forms on whose support `F` does. -/
private theorem formCurrent_apply_eq_zero {F : RoughForm I M ℝ 2} (hF : IsSmoothForm I 0 F)
    {s : TestForm I M 2} (h : ∀ x ∈ closure {x | s x ≠ 0}, F x = 0) :
    oM.formCurrent (j := 2) (l := 2) F s = 0 := by
  have hw : F.wedge ⇑(TestForm.formEquiv s) = 0 := by
    ext1 x
    refine ContinuousAlternatingMap.ext fun v ↦ (RoughForm.wedge_apply _ _ x v).trans ?_
    by_cases hx : x ∈ closure {x | s x ≠ 0}
    · simp [h x hx]
    · simp [TestForm.formEquiv_eq_zero_of_notMem_tsupport hx]
  rw [oM.formCurrent_apply ((isSmoothForm_def 0 _).1 hF).continuous, hw, integralTopForm_zero]

/-- **The pairing with a cutoff of the symplectic form dominates the defect energy.** -/
private theorem toReal_le_formCurrent_add {F : SmoothForm I M ℝ 2} {δ : M → ℝ} {κ A K : ℝ}
    (h : IsCurvatureDensity hjo.inner_apply_apply F δ κ A K) (hK : 0 ≤ K) {f : C^∞⟮I, M; ℝ⟯}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) {S S' : Set M} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hfS : EqOn f 1 S) (hfS' : EqOn f 0 S'ᶜ) :
    ∫ x in S, δ x ∂riemannianVolume I M ≤
      oM.formCurrent (j := 2) (l := 2) F.val (BundleTest.smulLeftCLM f
        (TestForm.ofSmoothForm (j.kahlerTwoForm hjo.inner_apply_apply)
          (isClosed_tsupport _).isCompact)) + K * (riemannianVolume I M).real S' := by
  rw [formCurrent_smulLeftCLM_kahlerTwoForm hjo]
  have hfc : Continuous f := f.contMDiff.continuous
  have hin : Continuous fun x ↦ alternatingFormInner (TangentSpace I x) 2
      ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (F.val x) :=
    ((j.kahlerTwoForm hjo.inner_apply_apply).isSmoothForm.contMDiff_alternatingFormInner
      F.isSmoothForm).continuous
  have hi {g : M → ℝ} (hg : Continuous g) : Integrable g (riemannianVolume I M) :=
    hg.integrable_of_compactSpace
  have h₁ : ∫ x in S, δ x ∂riemannianVolume I M ≤ ∫ x, f x * δ x ∂riemannianVolume I M := by
    rw [← integral_indicator hS]
    refine integral_mono ((hi h.continuous).indicator hS) (hi (hfc.mul h.continuous)) fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp [indicator_of_mem hx, hfS hx]
    · simpa [indicator_of_notMem hx] using mul_nonneg (hf x).1 (h.nonneg x)
  have h₂ : ∫ x, f x ∂riemannianVolume I M ≤ (riemannianVolume I M).real S' := by
    rw [← integral_indicator_one hS']
    refine integral_mono (hi hfc) ((integrable_const (1 : ℝ)).indicator hS') fun x ↦ ?_
    by_cases hx : x ∈ S'
    · simpa [indicator_of_mem hx] using (hf x).2
    · simp [indicator_of_notMem hx, hfS' hx]
  calc _ ≤ _ := h₁
    _ ≤ ∫ x, (f x * alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (F.val x) + K * f x)
          ∂riemannianVolume I M := by
      refine integral_mono (hi (hfc.mul h.continuous))
        (hi ((hfc.mul hin).add (continuous_const.mul hfc))) fun x ↦ ?_
      have := mul_le_mul_of_nonneg_left (h.le_inner_add x) (hf x).1
      simp only
      linarith
    _ = (∫ x, f x * alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (F.val x) ∂riemannianVolume I M) +
          K * ∫ x, f x ∂riemannianVolume I M := by
      rw [← integral_const_mul]
      exact integral_add (hi (hfc.mul hin)) (hi (continuous_const.mul hfc))
    _ ≤ _ := by gcongr

end Pairing

attribute [local instance] finiteDimensional_of_finrank_four

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]
  [IsContMDiffRiemannianBundle I ∞ F' L]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {JL : Π x : M, L x →L[ℝ] L x} {ν : Π x : M, L x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V} {covL : _root_.CovariantDerivative I F' L}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}

/-! ### The vacuum away from the limit of the zeros -/

variable [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M]
  [ContMDiffCovariantDerivative cov ∞]
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The projection to the canonical line.
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, read in the frames.
  (hjo : j.IsCompatibleOrientation oM) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
  {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)
  -- The Hermitian line whose tensor product with the canonical line is `P V`.
  (hL : covL.IsHermitianLine JL) (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ hL hν

variable [ContMDiffCovariantDerivative covL ∞]


/-- **Solutions converge to the vacuum away from the limit of the zeros.** On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there is a constant `C` with the following
property. Let `(χ n, θ n)` be solutions with forcing bounded by `Λ`, at parameters `r n → ∞` along a
filter, and let the zero sets of their canonical components `α n` converge to `Z₀` in the sense of
Kuratowski. Then on every compact set disjoint from `Z₀` the estimates of
`TauCeti.SeibergWitten.IsNearVacuumAt` eventually hold with `ε = C / r n`. The constant `C` does not
depend on the compact set. -/
theorem exists_forall_eventually_isNearVacuumAt_of_isKuratowskiLimit {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∀ {ι : Type*} {l : Filter ι} {r : ι → ℝ}, Tendsto r l atTop →
      ∀ {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y},
      (∀ n, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n)) →
      ∀ {α : ι → Π y : M, L y}, (∀ n, CMDiff ∞ (T% (α n))) →
      (∀ n y, ν y (α n y) = P y (χ n y)) →
      haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
      ∀ {Z₀ : Set M}, IsKuratowskiLimit l (fun n ↦ {x | α n x = 0}) Z₀ →
      ∀ {K : Set M}, IsCompact K → Disjoint K Z₀ → ∀ᶠ n in l, ∀ x ∈ K,
        IsNearVacuumAt (cov.addOneForm (smulRightOneForm (θ n) J))
          (covL.addOneForm (smulRightOneForm (θ n) JL)) P JL j (χ n) (α n) (r n) (C / r n) x := by
  obtain ⟨C, hC, c', hc', r₀, hr₀, hdec⟩ := exists_forall_isNearVacuumAt_of_forall_le_dist o hQ hρ
    h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  refine ⟨2 * C, by positivity, fun {ι l r} hr {θ η χ} h {α} hα hαχ {Z₀} hZ {K} hK hKZ ↦ ?_⟩
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  obtain ⟨δ, hδ, hsep⟩ := hK.exists_pos_eventually_le_dist_of_isKuratowskiLimit hZ hKZ
  filter_upwards [hsep, hr.eventually_ge_atTop r₀,
    hr.eventually (eventually_exp_neg_mul_sqrt_le (by positivity : 0 < c' * δ))]
    with n hn hrn h₁ x hx
  have hr0 : 0 < r n := by linarith
  refine (hdec (r n) hrn (h n) (hα n) (hαχ n) x δ fun y hy ↦ hn x hx y hy).mono hr0.le ?_
  rw [mul_right_comm c' δ] at h₁
  calc _ ≤ C * (1 / r n + 1 / r n) := by gcongr
    _ = _ := by ring

/-- **The length of the canonical component converges to one**, uniformly on compact sets away from
the limit of the zeros. -/
theorem tendstoUniformlyOn_norm_sq_of_isLargeParameterSolution
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {ι : Type*}
    {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop) {θ : ι → SmoothForm I M ℝ 1}
    {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z₀ : Set M}
    (hZ : IsKuratowskiLimit l (fun n ↦ {x | α n x = 0}) Z₀) {K : Set M} (hK : IsCompact K)
    (hKZ : Disjoint K Z₀) : TendstoUniformlyOn (fun n x ↦ ‖α n x‖ ^ 2) (fun _ ↦ 1) l K := by
  obtain ⟨C, -, hvac⟩ := exists_forall_eventually_isNearVacuumAt_of_isKuratowskiLimit o hQ hρ
    h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hvac hr h hα hαχ hZ hK hKZ, (hr.const_div_atTop C).eventually_lt_const hε]
    with n hn hrn x hx
  rw [Real.dist_eq]
  exact (hn x hx).abs_one_sub_norm_sq_le.trans_lt hrn

/-- **The sets where the canonical component is small have the same limit as its zero sets.** For
solutions with bounded forcing at parameters `r n → ∞`, if the zero sets of the canonical components
`α n` converge to `Z₀` in the sense of Kuratowski, then so do the sets `{|α n|² ≤ σ}`, for every
`0 ≤ σ < 1`. -/
theorem isKuratowskiLimit_setOf_norm_sq_le_of_isLargeParameterSolution {Λ σ : ℝ} (hΛ : 0 ≤ Λ)
    (hσ₀ : 0 ≤ σ) (hσ : σ < 1) {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z₀ : Set M}
    (hZ : IsKuratowskiLimit l (fun n ↦ {x | α n x = 0}) Z₀) :
    IsKuratowskiLimit l (fun n ↦ {x | ‖α n x‖ ^ 2 ≤ σ}) Z₀ where
  eventually_inter_nonempty x hx S hS := (hZ.eventually_inter_nonempty x hx S hS).mono fun n hn ↦
    hn.mono (inter_subset_inter_left S fun y hy ↦ by
      have hy : α n y = 0 := hy
      simpa [hy] using hσ₀)
  exists_mem_nhds_eventually_disjoint x hx := by
    rcases l.eq_or_neBot with rfl | _
    · exact ⟨univ, univ_mem, by simp⟩
    obtain ⟨K, hKx, hKZ, hK⟩ := local_compact_nhds (hZ.isClosed.isOpen_compl.mem_nhds hx)
    have hlim := tendstoUniformlyOn_norm_sq_of_isLargeParameterSolution o hQ hρ
      h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hr h hα hαχ hZ
      hK (subset_compl_iff_disjoint_right.1 hKZ)
    refine ⟨K, hKx, (Metric.tendstoUniformlyOn_iff.1 hlim (1 - σ) (by linarith)).mono
      fun n hn ↦ Set.disjoint_right.2 fun y hy (hyσ : ‖α n y‖ ^ 2 ≤ σ) ↦ ?_⟩
    have := hn y hy
    rw [Real.dist_eq] at this
    linarith [le_abs_self (1 - ‖α n y‖ ^ 2)]

/-! ### The support of the limit current -/

/-- A weak limit of the curvature currents vanishes off the limit of the zero sets, since it is also
a weak limit of the cutoff currents. -/
private theorem dsupport_subset_of_mapClusterPt {Λ : ℝ}
    (hΛ : 0 ≤ Λ) {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z₀ : Set M}
    (hZ : IsKuratowskiLimit l (fun n ↦ {x | α n x = 0}) Z₀) {T : Current I M 2} :
    haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
    MapClusterPt (⇑T) l (fun n ↦ ⇑((2 * π)⁻¹ • oM.formCurrent
      (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL))) →
    BundleTest.dsupport T ⊆ Z₀ := by
  intro hT
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  -- A cutoff which is one above `1 / 2`.
  set ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition (4 * s - 1)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ₀ : ψ =ᶠ[𝓝 0] 0 := (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)).mono fun s hs ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψm : Monotone ψ := Real.smoothTransition.monotone.comp fun s t hst ↦ by linarith
  have hψ₁ : EqOn ψ 1 (Ioi (1 / 2)) := fun s hs ↦
    Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hs])
  borelize M
  have hT' := (mapClusterPt_formCurrent_cutoffCurrent_iff_of_isLargeParameterSolution o hQ hρ h₂
    hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm
    (fun s ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (hψ₁ (by norm_num)) hψ₀ hΛ hr h hα hαχ).2 hT
  have : l.NeBot := (NeBot.mono hT inf_le_right).of_map
  have hvan : BundleTest.IsVanishingOn (⇑T) Z₀ᶜ := BundleTest.isVanishingOn_iff.2 fun s hs ↦ by
    have hlim := tendstoUniformlyOn_norm_sq_of_isLargeParameterSolution o hQ hρ
      h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hr h hα hαχ hZ
      isClosed_closure.isCompact (subset_compl_iff_disjoint_right.1 hs)
    -- The cutoff currents eventually vanish on the support of the test form.
    have h₀ : ∀ᶠ n in l, ((2 * π)⁻¹ • oM.formCurrent
        ((covL.addOneForm (smulRightOneForm (θ n) JL)).cutoffCurrent JL ψ (α n))) s = 0 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim (1 / 2) (by norm_num)] with n hn
      have hLθ := hL.addOneForm_smulRightOneForm (θ n)
      have hsm := (hLθ.isSmoothForm_cutoffCurrent (hα n) hψ hψ₀).of_le (m := 0) (by simp)
      rw [_root_.smul_apply, formCurrent_apply_eq_zero hsm fun x hx ↦ ?_, smul_zero]
      have hxn := hn x hx
      rw [Real.dist_eq] at hxn
      have hx' : 1 / 2 < ‖α n x‖ ^ 2 := by linarith [le_abs_self (1 - ‖α n x‖ ^ 2)]
      exact hLθ.cutoffCurrent_eq_zero (hα n) (fun h ↦ by norm_num [h] at hx')
        (eventuallyEq_of_mem (Ioi_mem_nhds hx') hψ₁)
    exact (isClosed_eq (continuous_apply s) continuous_const).mem_of_mapClusterPt hT' h₀
  exact (hvan.disjoint_dsupport hZ.isClosed.isOpen_compl).symm.subset_compl_right.trans
    (compl_compl Z₀).subset

/-- **The curvature current charges a neighbourhood of every zero.** The pairing of the curvature
form with a cutoff of the symplectic form, which is `1` on the ball of radius `2 σ` and vanishes off
the ball of radius `3 σ`, is at least `a σ² - b σ⁴` if there is a zero within `σ` of the centre. -/
private theorem exists_forall_mul_sq_le_formCurrent_add {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ c₀ : ℝ, ∃ a > 0, ∃ b : ℝ, ∃ σ₀ > 0, ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1}
      {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∀ (x z : M) (σ : ℝ), α z = 0 →
        dist z x ≤ σ → c₀ / √r ≤ σ → 0 < σ → σ ≤ σ₀ → ∀ {f : C^∞⟮I, M; ℝ⟯},
        (∀ y, f y ∈ Icc (0 : ℝ) 1) → EqOn f 1 (closedBall x (2 * σ)) →
        EqOn f 0 (closedBall x (3 * σ))ᶜ →
        a * σ ^ 2 ≤ oM.formCurrent (j := 2) (l := 2)
          (-(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL)
          (BundleTest.smulLeftCLM f (TestForm.ofSmoothForm (j.kahlerTwoForm hjo.inner_apply_apply)
            (isClosed_tsupport _).isCompact)) + b * σ ^ 4 := by
  borelize M
  obtain ⟨K, hK, r₁, hr₁, hcoarse⟩ := exists_forall_isCoarselyBounded_lineCurvatureForm o hQ hρ h₂
    hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨c₀, -, a, ha, σ₀, hσ₀, r₂, -, hlow⟩ :=
    exists_forall_ofReal_mul_sq_le_defectMeasure_closedBall_of_isLargeParameterSolution o hQ
      hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ one_pos
  obtain ⟨C, hC⟩ := Manifold.exists_forall_riemannianVolume_closedBall_le (I := I) (M := M)
  have hdim (x : M) : finrank ℝ E = 4 := (oM.fact_finrank_tangentSpace x).out
  refine ⟨c₀, a, ha, K * (K + 4) * (C * 81), σ₀, hσ₀, max r₁ r₂,
    fun r hr θ η χ h α hαχ x z σ hz hzx hσr hσ hσσ₀ f hf hf₁ hf₀ ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  have hr1 : 1 ≤ r := hr₁.trans hr₁'
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  obtain ⟨Φ, hΦ, hcb, -⟩ := hcoarse r hr₁' h hαχ
  have hαn (y : M) : ‖α y‖ = ‖P y (χ y)‖ := by rw [← hαχ, hν.norm_apply]
  have hdens := hcb.isCurvatureDensity hr1 hK.le
  have h₁ := toReal_le_formCurrent_add hjo hdens (by positivity) hf
    isClosed_closedBall.measurableSet isClosed_closedBall.measurableSet hf₁ hf₀
  simp only [norm_norm] at h₁
  rw [show Φ.val = -(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL from
    funext hΦ] at h₁
  -- The ball of radius `σ` about the zero `z` carries defect energy at least `a σ²`.
  have h₂ : a * σ ^ 2 ≤ ∫ y in closedBall x (2 * σ), r / 4 * |1 - ‖α y‖ ^ 2 - ‖χ y - P y (χ y)‖ ^ 2|
      ∂riemannianVolume I M := by
    have h₃ := (hlow r hr₂' h z (by simp [← hαχ, hz]) σ hσr hσσ₀).trans
      (measure_mono (closedBall_subset_closedBall' (by linarith : σ + dist z x ≤ 2 * σ)))
    rw [defectMeasure_apply, ← ofReal_integral_eq_lintegral_ofReal] at h₃
    · simpa only [hαn, norm_norm] using (ENNReal.ofReal_le_ofReal_iff
        (integral_nonneg fun y ↦ by positivity)).1 h₃
    · simpa only [hαn, norm_norm] using
        (hdens.continuous.integrable_of_compactSpace (μ := riemannianVolume I M)).restrict
    · exact ae_of_all _ fun y ↦ by positivity
  have h₄ : (riemannianVolume I M).real (closedBall x (3 * σ)) ≤ C * 81 * σ ^ 4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hC x (3 * σ) (by positivity)).trans ?_)
    rw [hdim x, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    norm_cast
    push_cast
    ring
  have h₅ : 0 ≤ K * (K + 4) := by positivity
  linarith [mul_le_mul_of_nonneg_left h₄ h₅]

/-- Every limit of the zeros lies in the support of the weak limits of the curvature currents. -/
private theorem subset_dsupport_of_mapClusterPt {Λ : ℝ} (hΛ : 0 ≤ Λ) {ι : Type*} {l : Filter ι}
    {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z₀ : Set M}
    (hZ : IsKuratowskiLimit l (fun n ↦ {x | α n x = 0}) Z₀) {T : Current I M 2} :
    haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
    MapClusterPt (⇑T) l (fun n ↦ ⇑((2 * π)⁻¹ • oM.formCurrent
      (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL))) →
    Z₀ ⊆ BundleTest.dsupport T := by
  intro hT x hx
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  by_contra hxT
  obtain ⟨U, hU, hxU, hTU⟩ := BundleTest.notMem_dsupport_iff.1 hxT
  obtain ⟨c₀, a, ha, b, σ₀, hσ₀, r₀, hpair⟩ := exists_forall_mul_sq_le_formCurrent_add o hQ hρ
    h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hxU)
  -- Choose the radius `σ` with `3 σ ≤ ε` and `b σ² ≤ a / 2`.
  obtain ⟨σ, hσ, hσσ₀, hσε, hσb⟩ : ∃ σ > 0, σ ≤ σ₀ ∧ 3 * σ ≤ ε ∧ b * σ ^ 2 ≤ a / 2 := by
    have h₁ : ∀ᶠ σ in 𝓝[>] (0 : ℝ), b * σ ^ 2 < a / 2 := nhdsWithin_le_nhds <|
      (by fun_prop : Continuous fun σ : ℝ ↦ b * σ ^ 2).continuousAt.eventually_lt_const
        (by simpa using ha)
    obtain ⟨σ, h₁, h₂, h₃⟩ := (h₁.and ((eventually_mem_set.2 (Ioc_mem_nhdsGT hσ₀)).and
      (Ioc_mem_nhdsGT (by positivity : 0 < ε / 3)))).exists
    exact ⟨σ, h₂.1, h₂.2, by linarith [h₃.2], h₁.le⟩
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed I
    (s := (ball x (3 * σ))ᶜ) (t := closedBall x (2 * σ)) isOpen_ball.isClosed_compl
    isClosed_closedBall (disjoint_compl_left_iff_subset.2 (closedBall_subset_ball (by linarith)))
  set ζ := BundleTest.smulLeftCLM f (TestForm.ofSmoothForm
    (j.kahlerTwoForm hjo.inner_apply_apply) (isClosed_tsupport _).isCompact)
  have hζU : closure {y | ζ y ≠ 0} ⊆ U := by
    refine (BundleTest.tsupport_smulLeftCLM_subset f _).trans (inter_subset_left.trans
      ((closure_minimal (fun y hy ↦ ?_) isClosed_closedBall).trans hεU))
    by_contra hy'
    exact hy (hf₀ fun hy'' ↦ hy' (closedBall_subset_closedBall hσε (ball_subset_closedBall hy'')))
  have hpos : ∀ᶠ n in l, (2 * π)⁻¹ * (a * σ ^ 2 / 2) ≤ ((2 * π)⁻¹ • oM.formCurrent
      (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL)) ζ := by
    filter_upwards [hZ.eventually_inter_nonempty x hx _ (ball_mem_nhds x hσ),
      hr.eventually_ge_atTop r₀, ((Real.tendsto_div_sqrt_atTop c₀).comp hr).eventually_lt_const hσ]
      with n ⟨z, hz, hzx⟩ hrn hσn
    rw [_root_.smul_apply, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ := hpair (r n) hrn (h n) (hαχ n) x z σ hz (mem_ball.1 hzx).le hσn.le hσ hσσ₀ hf hf₁
      (hf₀.mono (compl_subset_compl.2 ball_subset_closedBall))
    nlinarith [mul_le_mul_of_nonneg_right hσb (sq_nonneg σ)]
  have hle := (isClosed_le continuous_const (continuous_apply ζ)).mem_of_mapClusterPt hT hpos
  have : 0 < (2 * π)⁻¹ * (a * σ ^ 2 / 2) := by positivity
  exact (this.trans_le hle).ne' (BundleTest.isVanishingOn_iff.1 hTU ζ hζU)

/-- **The support of the limit current is the limit of the zero sets.** On a closed symplectic
four-manifold with a compatible metric, let `(χ n, θ n)` be solutions with forcing bounded by `Λ`,
at parameters `r n → ∞`, and let the zero sets of their canonical components `α n` converge to `Z₀`
in the sense of Kuratowski. Then every weak limit `T` of the curvature currents
`ζ ↦ ∫ (i F_a / 2π) ∧ ζ` has distributional support exactly `Z₀`.

The current vanishes off `Z₀` because the canonical components converge to the vacuum there. It does
not vanish near a point of `Z₀`, by the lower density bound at the zeros of `α n`. -/
theorem dsupport_eq_of_mapClusterPt_formCurrent_lineCurvatureForm {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z₀ : Set M}
    (hZ : IsKuratowskiLimit l (fun n ↦ {x | α n x = 0}) Z₀) {T : Current I M 2} :
    haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
    MapClusterPt (⇑T) l (fun n ↦ ⇑((2 * π)⁻¹ • oM.formCurrent
      (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL))) →
    BundleTest.dsupport T = Z₀ := fun hT ↦
  (dsupport_subset_of_mapClusterPt o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ
    hjo hω hΩω hPκ hL hν hΛ hr h hα hαχ hZ hT).antisymm
  (subset_dsupport_of_mapClusterPt o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ
    hjo hω hΩω hPκ hL hν hΛ hr h hαχ hZ hT)

/-- **Extraction of a limit current supported on the limit of the zeros.** On a closed symplectic
four-manifold with a compatible metric, let `(χ n, θ n)` be a sequence of solutions with forcing
bounded by `Λ`, at parameters `r n → ∞`, with canonical components `α n`. Then there are a
subsequence `φ` and a closed positive current `T` such that the curvature currents
`ζ ↦ ∫ (i F_a / 2π) ∧ ζ` converge weakly to `T` along `φ`, and for every `0 ≤ σ < 1` the sets
`{|α (φ n)|² ≤ σ}` converge to the support of `T` in the sense of Kuratowski. For `σ = 0` these are
the zero sets. -/
theorem exists_strictMono_isKuratowskiLimit_dsupport_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θ : ℕ → SmoothForm I M ℝ 1} {η : ℕ → SmoothForm I M ℝ 2} {χ : ℕ → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ℕ → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) :
    haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
    ∃ (φ : ℕ → ℕ) (T : Current I M 2), StrictMono φ ∧
      (∀ ζ, Tendsto (fun n ↦ ((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm (θ (φ n)) JL)).lineCurvatureForm JL)) ζ)
          atTop (𝓝 (T ζ))) ∧
      Current.boundaryCLM T = 0 ∧ Current.IsPositive j T ∧
      ∀ σ, 0 ≤ σ → σ < 1 →
        IsKuratowskiLimit atTop (fun n ↦ {x | ‖α (φ n) x‖ ^ 2 ≤ σ}) (BundleTest.dsupport T) := by
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  borelize M
  obtain ⟨C, r₀, -, hC⟩ :=
    exists_forall_mass_formCurrent_lineCurvatureForm_le_of_isLargeParameterSolution o hQ hρ h₂ hcov
      hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hΛ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually_ge_atTop r₀)
  -- Extract the limits of the currents and of the zero sets one after the other.
  obtain ⟨T, φ₁, -, hφ₁, hlimT⟩ := Current.exists_strictMono_tendsto_of_mass_le
    (T := fun n ↦ (2 * π)⁻¹ • oM.formCurrent (j := 2) (l := 2)
      (-(covL.addOneForm (smulRightOneForm (θ (n + N)) JL)).lineCurvatureForm JL))
    fun n ↦ hC _ (hN _ (Nat.le_add_left N n)) (h (n + N))
  have : SecondCountableTopology M := inferInstance
  obtain ⟨φ₂, hφ₂, Z₀, hZ⟩ := exists_strictMono_isKuratowskiLimit
    fun n ↦ {x | α (φ₁ n + N) x = 0}
  set φ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ n) + N
  have hφ : StrictMono φ := fun m n hmn ↦ Nat.add_lt_add_right (hφ₁ (hφ₂ hmn)) N
  have hlim (ζ : TestForm I M 2) := (hlimT ζ).comp hφ₂.tendsto_atTop
  have hrφ := hr.comp hφ.tendsto_atTop
  have hT := (tendsto_pi_nhds.2 hlim).mapClusterPt
  obtain ⟨_, hpos⟩ := exists_forall_isPositive_of_mapClusterPt_formCurrent_lineCurvatureForm o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν
  obtain ⟨hT₀, hT₁, -⟩ := hpos hΛ hrφ (fun n ↦ h (φ n)) hT
  refine ⟨φ, T, hφ, hlim, hT₀, hT₁, fun σ hσ₀ hσ ↦ ?_⟩
  rw [dsupport_eq_of_mapClusterPt_formCurrent_lineCurvatureForm o hQ hρ h₂ hcov hcomp hcd hJs hJp
    hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hrφ (fun n ↦ h (φ n)) (fun n ↦ hα (φ n))
    (fun n ↦ hαχ (φ n)) hZ hT]
  exact isKuratowskiLimit_setOf_norm_sq_le_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hσ₀ hσ hrφ (fun n ↦ h (φ n))
    (fun n ↦ hα (φ n)) (fun n ↦ hαχ (φ n)) hZ

end TauCeti.SeibergWitten
