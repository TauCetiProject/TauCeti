/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Gibbs.Potential.Coding.Basic
public import TauCeti.Probability.Moments.Covariance.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.CentralLimitTheorem.UniformlyBounded

/-!
# The conditional central limit theorem on a coding set

Let `Φ` be an admissible nearest-neighbour potential (`TauCeti.Potential.IsNearestNeighbour`) for
a graph `G` on the sites, with an a priori measure `ρ` on the spin space, and let `μ` be a Gibbs
probability measure of its specification (`TauCeti.Potential.gibbsSpecificationWith`). On finite
independent sets `Λ_n` of `G` (*coding sets*), take for each site `i` a bounded measurable vector
function `Y i` of the spin at `i` and of the spins at its neighbours, centred under the single-site
laws. Given the configuration `ω` off `Λ_n`, the `Y i`, `i ∈ Λ_n`, are independent, and the
covariance matrix of their sum is the sum `V_n(ω)` of the covariance matrices of `y ↦ Y_i(y ω_{-i})`
under the single-site laws. If the least eigenvalue of `V_n` tends to infinity in probability, then
`∑_{i ∈ Λ_n} Y i`, normalised by a measurable function of `V_n`, converges in law to a centred
Gaussian vector under every such `μ`; no uniqueness of the Gibbs measure and no ergodicity is
needed. This is the limit theorem behind the asymptotic normality of Besag's coding estimator,
where the `Y i` are the scores of the coding sites and `V_n` is their conditional information.

The matrix `V_n` depends only on the spins off `Λ_n`, so it is constant under the kernel of `Λ_n`
with a given boundary condition. The central limit theorem for bounded summands, in a form uniform
over all arrays (`TauCeti.exists_forall_norm_integral_toEuclideanLin_sum_sub_le`), then controls the
conditional law of the normalised sum uniformly over the boundary conditions at which `V_n` is
large, and the DLR equations integrate this against `μ`.

## Main statements

* `TauCeti.Potential.exists_forall_norm_integral_gibbsKernelWith_sub_le`: the central limit theorem
  under the kernels of coding sets, uniform in the coding set, the observables and the boundary
  condition.
* `TauCeti.Potential.tendstoInDistribution_codingSum_of_normalizer`: the central limit theorem
  under a Gibbs measure, along any filter, for any measurable normaliser `N` that turns every
  positive definite `V` into a fixed matrix `N V * V * (N V)ᵀ = S`; the limit is `N(0, S)`.
* `TauCeti.Potential.tendstoInDistribution_codingSum`: the form for the sites of one coding set `C`
  in windows `D_n`, when almost surely `V_n` eventually exceeds a positive multiple of
  `#(C ∩ D_n)`, normalised by `(R_nᵀ)⁻¹` for a square root `R_nᵀ R_n = V_n`; the limit is
  `N(0, 1)`.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), §5.4.3,
  pp. 198–199.
* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §6.1, pp. 211–212.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped ENNReal Finset Matrix BoundedContinuousFunction

namespace TauCeti.Potential

variable {I E 𝕜 κ κ' : Type*} [MeasurableSpace E] [DecidableEq I] [Countable I]
  {Φ : Potential I E} (ρ : Measure E) [SigmaFinite ρ] [NeZero ρ] {G : SimpleGraph I}
  [RCLike 𝕜] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- **The central limit theorem on a coding set, uniformly in the boundary condition.** Let `Φ` be
an admissible nearest-neighbour potential, `S` a matrix, `M` a bound and `f` a bounded continuous
function. For every `ε > 0` there is `s > 0` such that the following holds for every finite
independent set `Λ`, all measurable functions `Y i`, `i ∈ Λ`, of the spin at `i` and its neighbours,
bounded by `M`, and every boundary condition `ω` under whose single-site laws the `Y i` are centred.
If the sum `V` of the covariance matrices of the `Y i` under these laws satisfies `s • 1 ≤ V` in the
Loewner order, and `A * V * Aᵀ = S`, then the integral of `f (A (∑_{i ∈ Λ} Y i))` against the kernel
`γ_Λ(· | ω)` differs from that of `f` against `N(0, S)` by at most `ε`. -/
theorem exists_forall_norm_integral_gibbsKernelWith_sub_le (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (S : Matrix κ' κ' ℝ) (M : ℝ)
    (f : EuclideanSpace ℝ κ' →ᵇ 𝕜) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > (0 : ℝ), ∀ {Λ : Finset I} {Y : I → (I → E) → EuclideanSpace ℝ κ}
      {ω : (⊤ : Subshift Γ I E)} {A : Matrix κ' κ ℝ}, G.IsIndepSet (Λ : Set I) →
      (∀ i ∈ Λ, Measurable (Y i)) →
      (∀ i ∈ Λ, DependsOn (Y i) (insert i (G.neighborSet i))) → (∀ i ∈ Λ, ∀ x, ‖Y i x‖ ≤ M) →
      (∀ i ∈ Λ, ∫ y, Y i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0) →
      (∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)) -
        s • (1 : Matrix κ κ ℝ)).PosSemidef →
      A * (∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y))) *
        Aᵀ = S →
      ‖∫ x, f (A.toEuclideanLin (∑ i ∈ Λ, Y i x.val)) ∂gibbsKernelWith Γ hΦ Λ ω -
        ∫ x, f x ∂multivariateGaussian 0 S‖ ≤ ε := by
  obtain ⟨s, hs, h⟩ := exists_forall_norm_integral_toEuclideanLin_sum_sub_le (κ := κ) S M f hε
  refine ⟨s, hs, fun {Λ Y ω A} hΛ hmeas hloc hbdd hmean hV hA ↦ ?_⟩
  have (i : Λ) : IsProbabilityMeasure (Φ.singleSiteLaw ρ i ω.val) :=
    Φ.isProbabilityMeasure_singleSiteLaw ρ (hΦ.partitionFunctionWith_ne_zero _ _)
      (hΦ.partitionFunctionWith_ne_top _ _)
  -- given `ω`, the function `Y i` is `g i` of the spin at `i`
  let g (i : Λ) (y : E) : EuclideanSpace ℝ κ := Y i (update ω.val i y)
  have hg (i : Λ) : Measurable (g i) := (hmeas i i.property).comp (measurable_update ω.val)
  have hlaw (i : Λ) : (Measure.pi fun j : Λ ↦ Φ.singleSiteLaw ρ j ω.val).map (fun ζ ↦ g i (ζ i)) =
      (Φ.singleSiteLaw ρ i ω.val).map (g i) := by
    rw [← (measurePreserving_eval (fun j : Λ ↦ Φ.singleSiteLaw ρ j ω.val) i).map_eq,
      Measure.map_map (hg i) (measurable_pi_apply i), Function.comp_def]
  have hF : Measurable fun x : (⊤ : Subshift Γ I E) ↦
      f (A.toEuclideanLin (∑ i ∈ Λ, Y i x.val)) :=
    f.continuous.measurable.comp
      (measurable_const.toEuclideanLin_apply
        ((Finset.measurable_sum _ hmeas).comp measurable_subtypeVal))
  rw [gibbsKernelWith_eq_map_pi_of_isIndepSet ρ Γ hΦ hnn hΛ,
    integral_map measurable_updateFinset.subtype_mk.aemeasurable hF.aestronglyMeasurable]
  simp_rw [← Finset.sum_coe_sort Λ,
    fun (ζ : Λ → E) (i : Λ) ↦ (hloc i i.property).apply_updateFinset_of_isIndepSet hΛ
      i.property ω.val ζ]
  rw [← Finset.sum_coe_sort Λ] at hV hA
  refine h _ (fun (i : Λ) (ζ : Λ → E) ↦ g i (ζ i)) A
    (fun i ↦ ((hg i).comp (measurable_pi_apply i)).aemeasurable)
    (iIndepFun_pi fun i ↦ (hg i).aemeasurable) (fun i ↦ ?_)
    (fun i ↦ ae_of_all _ fun ζ ↦ hbdd i i.property _) ?_ ?_
  · exact (integral_comp_eval (hg i).aestronglyMeasurable).trans (hmean i i.property)
  · simpa only [hlaw] using hV
  · simpa only [hlaw] using hA

omit [SigmaFinite ρ] [NeZero ρ] in
/-- On at least one site, the a priori measure of an admissible potential is σ-finite. -/
private theorem sigmaFinite_of_isAdmissible (hΦ : Φ.IsAdmissible ρ) (i : I) : SigmaFinite ρ := by
  rcases isEmpty_or_nonempty E with hE | hE
  · rw [Measure.eq_zero_of_isEmpty ρ]
    infer_instance
  let x : I → E := fun _ ↦ hE.some
  have hZ := hΦ.partitionFunctionWith_ne_top {i} x
  rw [partitionFunctionWith_singleton] at hZ
  exact Measure.sigmaFinite_of_integrable_exp
    ⟨((hΦ.measurable_hamiltonian {i}).neg.exp.comp (measurable_update x)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).2
        (lt_top_iff_ne_top.2 hZ)⟩

omit [SigmaFinite ρ] [NeZero ρ] in
/-- The average of a measurable function over the spin at `i` under the single-site law is
measurable in the boundary condition. -/
private theorem measurable_integral_singleSiteLaw_update (hΦ : Φ.IsAdmissible ρ) (i : I)
    {h : (I → E) → ℝ} (hh : Measurable h) :
    Measurable fun x : I → E ↦ ∫ y, h (update x i y) ∂Φ.singleSiteLaw ρ i x := by
  have := sigmaFinite_of_isAdmissible ρ hΦ i
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · simp [singleSiteLaw_def]
  suffices Measurable fun ω : (⊤ : Subshift Unit I E) ↦
      ∫ y, h (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val from
    this.comp (measurable_id.subtype_mk (h := fun x ↦ Subshift.mem_top x))
  have heq (ω : (⊤ : Subshift Unit I E)) : ∫ y, h (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val =
      ∫ x, h x.val ∂(gibbsSpecificationWith Unit hΦ).kernel {i} ω := by
    rw [(gibbsSpecificationWith Unit hΦ).integral_kernel_singleton_eq_integral_update i ω
        (h := fun x ↦ h x.val) (hh.comp measurable_subtypeVal), gibbsSpecificationWith_kernel,
      ← (map_gibbsKernelWith_singleton Unit hΦ i ω).1]
    exact integral_map ((measurable_pi_apply i).comp measurable_subtypeVal).aemeasurable
      (hh.comp (measurable_update _)).aestronglyMeasurable
  simp_rw [heq]
  exact ((hh.comp measurable_subtypeVal).stronglyMeasurable.integral_kernel
    (κ := (gibbsSpecificationWith Unit hΦ).kernel {i})).measurable.mono
      ((⊤ : Subshift Unit I E).exterior_le _) le_rfl

omit [SigmaFinite ρ] [NeZero ρ] [Fintype κ] [DecidableEq κ] in
/-- The conditional covariance sum of measurable observables over a finite set is measurable in
the boundary condition. -/
private theorem measurable_sum_covMatrix [Finite κ] (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I}
    {Y : I → (I → E) → EuclideanSpace ℝ κ} (hmeas : ∀ i ∈ Λ, Measurable (Y i)) :
    Measurable fun ω : (⊤ : Subshift Γ I E) ↦ ∑ i ∈ Λ,
      covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)) := by
  have := Fintype.ofFinite κ
  refine Matrix.measurable_iff.2 fun a b ↦ ?_
  simp only [Matrix.sum_apply]
  refine Finset.measurable_sum _ fun i hi ↦ ?_
  have hY (c : κ) : Measurable fun x ↦ Y i x c := by have := hmeas i hi; fun_prop
  -- the mean of the coordinate `c`, as a function of the configuration that ignores the spin at `i`
  let m (c : κ) (x : I → E) : ℝ := ∫ y, Y i (update x i y) c ∂Φ.singleSiteLaw ρ i x
  have hm (c : κ) : Measurable (m c) := measurable_integral_singleSiteLaw_update ρ hΦ i (hY c)
  convert (measurable_integral_singleSiteLaw_update ρ hΦ i
    (((hY a).sub (hm a)).mul ((hY b).sub (hm b)))).comp
      (measurable_subtypeVal (p := (· ∈ (⊤ : Subshift Γ I E)))) using 1
  funext ω
  rw [covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop)
    (Z := fun y ↦ Y i (update ω.val i y)) ((hmeas i hi).comp (measurable_update _)).aemeasurable]
  simp [covariance, m]

omit [NeZero ρ] [Fintype κ] [DecidableEq κ] in
/-- Under the kernel of a coding set the conditional covariance sum keeps its value at the boundary
condition. -/
private theorem ae_sum_covMatrix_eq [Finite κ] (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) {Λ : Finset I} (hΛ : G.IsIndepSet (Λ : Set I))
    {Y : I → (I → E) → EuclideanSpace ℝ κ}
    (hmeas : ∀ i ∈ Λ, Measurable (Y i))
    (hloc : ∀ i ∈ Λ, DependsOn (Y i) (insert i (G.neighborSet i)))
    (ω : (⊤ : Subshift Γ I E)) :
    ∀ᵐ x ∂gibbsKernelWith Γ hΦ Λ ω,
      ∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i x.val).map fun y ↦ Y i (update x.val i y)) =
        ∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)) := by
  classical
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · simp [singleSiteLaw_def]
  have hset := measurable_sum_covMatrix ρ Γ hΦ hmeas (measurableSet_singleton
    (∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y))))
  simp only [preimage, mem_singleton_iff] at hset
  rw [gibbsKernelWith_eq_map_pi_of_isIndepSet ρ Γ hΦ hnn hΛ,
    ae_map_iff measurable_updateFinset.subtype_mk.aemeasurable hset]
  refine ae_of_all _ fun ζ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp only
  rw [singleSiteLaw_updateFinset_of_isIndepSet ρ hnn hΛ hi]
  congr 2
  funext y
  refine hloc i hi fun j hj ↦ ?_
  rcases mem_insert_iff.1 hj with rfl | hj
  · rw [update_self, update_self]
  · rw [SimpleGraph.mem_neighborSet] at hj
    rw [update_of_ne hj.ne', update_of_ne hj.ne',
      updateFinset_apply_of_notMem fun hjΛ ↦ hΛ hi hjΛ hj.ne hj]

omit [SigmaFinite ρ] [NeZero ρ] [Fintype κ] in
/-- The boundary conditions whose conditional covariance sum is not bounded below by `s` in the
Loewner order form a measurable set. -/
private theorem measurableSet_not_posSemidef_sum_covMatrix_sub [Finite κ]
    (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I} {Y : I → (I → E) → EuclideanSpace ℝ κ}
    (hmeas : ∀ i ∈ Λ, Measurable (Y i)) (s : ℝ) :
    MeasurableSet {ω : (⊤ : Subshift Γ I E) | ¬ (∑ i ∈ Λ, covMatrix
      ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)) -
        s • (1 : Matrix κ κ ℝ)).PosSemidef} :=
  ((continuous_id.sub continuous_const).measurable.comp
    (measurable_sum_covMatrix ρ Γ hΦ hmeas) isClosed_setOfPred_posSemidef.measurableSet).compl

omit [SigmaFinite ρ] [NeZero ρ] [Fintype κ'] [DecidableEq κ'] in
/-- The normalised sum over a finite set is measurable in the configuration. -/
private theorem measurable_normalizer_sum (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I}
    {Y : I → (I → E) → EuclideanSpace ℝ κ} (hmeas : ∀ i ∈ Λ, Measurable (Y i))
    {N : Matrix κ κ ℝ → Matrix κ' κ ℝ} (hNm : Measurable N) :
    Measurable fun ω : (⊤ : Subshift Γ I E) ↦ (N (∑ i ∈ Λ, covMatrix
      ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)))).toEuclideanLin
        (∑ i ∈ Λ, Y i ω.val) :=
  (hNm.comp (measurable_sum_covMatrix ρ Γ hΦ hmeas)).toEuclideanLin_apply
    ((Finset.measurable_sum _ hmeas).comp measurable_subtypeVal)

/-- The conditional central limit theorem integrated against a Gibbs measure: the error is the
conditional one, plus a multiple of the probability of the boundary conditions at which the
conditional covariance sum is not large. -/
private theorem exists_forall_norm_integral_normalizer_sub_le (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) {N : Matrix κ κ ℝ → Matrix κ' κ ℝ} (hNm : Measurable N)
    {S : Matrix κ' κ' ℝ} (hN : ∀ V : Matrix κ κ ℝ, V.PosDef → N V * V * (N V)ᵀ = S) (M : ℝ)
    (f : EuclideanSpace ℝ κ' →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, ∀ {Λ : Finset I} {Y : I → (I → E) → EuclideanSpace ℝ κ}
      {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ], G.IsIndepSet (Λ : Set I) →
      (∀ i ∈ Λ, Measurable (Y i)) → (∀ i ∈ Λ, DependsOn (Y i) (insert i (G.neighborSet i))) →
      (∀ i ∈ Λ, ∀ x, ‖Y i x‖ ≤ M) → (gibbsSpecificationWith Γ hΦ).IsGibbs μ →
      (∀ i ∈ Λ, ∀ᵐ ω ∂μ, ∫ y, Y i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0) →
      ‖∫ ω, f ((N (∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦
          Y i (update ω.val i y)))).toEuclideanLin (∑ i ∈ Λ, Y i ω.val)) ∂μ -
        ∫ x, f x ∂multivariateGaussian 0 S‖ ≤
      2 * ‖f‖ * μ.real {ω | ¬ (∑ i ∈ Λ, covMatrix ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦
        Y i (update ω.val i y)) - s • (1 : Matrix κ κ ℝ)).PosSemidef} + ε := by
  obtain ⟨s, hs, h⟩ := exists_forall_norm_integral_gibbsKernelWith_sub_le (κ := κ) ρ Γ hΦ hnn S
    M f hε
  refine ⟨s, fun {Λ Y μ} _ hΛ hmeas hloc hbdd hμ hmean ↦ ?_⟩
  set c := ∫ x, f x ∂multivariateGaussian 0 S
  let V (ω : (⊤ : Subshift Γ I E)) : Matrix κ κ ℝ := ∑ i ∈ Λ, covMatrix
    ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y))
  let F (ω : (⊤ : Subshift Γ I E)) : ℝ := f ((N (V ω)).toEuclideanLin (∑ i ∈ Λ, Y i ω.val))
  let φ (ω : (⊤ : Subshift Γ I E)) : ℝ := ∫ x, F x ∂gibbsKernelWith Γ hΦ Λ ω
  set B : Set (⊤ : Subshift Γ I E) := {ω | ¬ (V ω - s • (1 : Matrix κ κ ℝ)).PosSemidef}
  have hB : MeasurableSet B := measurableSet_not_posSemidef_sum_covMatrix_sub ρ Γ hΦ hmeas s
  have hF : Integrable F μ := .of_bound (f.continuous.measurable.comp
    (measurable_normalizer_sum ρ Γ hΦ hmeas hNm)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
  have hφ : Integrable φ μ := by
    simpa only [gibbsSpecificationWith_kernel] using hμ.integrable_integral_kernel Λ hF
  have hφμ : ∫ ω, φ ω ∂μ = ∫ ω, F ω ∂μ := by
    simpa only [gibbsSpecificationWith_kernel] using hμ.integral_integral_kernel Λ hF
  have hbad (ω) : ‖φ ω - c‖ ≤ 2 * ‖f‖ := by
    have hφω : ‖φ ω‖ ≤ ‖f‖ := by
      simpa [φ] using norm_integral_le_of_norm_le_const (μ := gibbsKernelWith Γ hΦ Λ ω)
        (ae_of_all _ fun x ↦ f.norm_coe_le_norm _)
    have hc : ‖c‖ ≤ ‖f‖ := by
      simpa using norm_integral_le_of_norm_le_const (μ := multivariateGaussian 0 S)
        (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
    linarith [norm_sub_le (φ ω) c]
  have hgood : ∀ᵐ ω ∂μ, ω ∈ Bᶜ → ‖φ ω - c‖ ≤ ε := by
    filter_upwards [(ae_ball_iff Λ.countable_toSet).2 hmean] with ω hω hωB
    have hVω : (V ω - s • (1 : Matrix κ κ ℝ)).PosSemidef := not_not.1 hωB
    have hpos : (V ω).PosDef := by simpa using (Matrix.PosDef.one.smul hs).add_posSemidef hVω
    -- under the kernel, the normalising matrix is constant
    have hφω : φ ω = ∫ x, f ((N (V ω)).toEuclideanLin (∑ i ∈ Λ, Y i x.val))
        ∂gibbsKernelWith Γ hΦ Λ ω := by
      refine integral_congr_ae ?_
      filter_upwards [ae_sum_covMatrix_eq ρ Γ hΦ hnn hΛ hmeas hloc ω] with x hx
      simp only [F, V, hx]
    rw [hφω]
    exact h hΛ hmeas hloc hbdd hω hVω (hN _ hpos)
  calc ‖∫ ω, F ω ∂μ - c‖ = ‖∫ ω in B, (φ ω - c) ∂μ + ∫ ω in Bᶜ, (φ ω - c) ∂μ‖ := by
        rw [integral_add_compl (f := fun ω ↦ φ ω - c) hB (hφ.sub (integrable_const c)),
          integral_sub hφ (integrable_const c), hφμ, integral_const, probReal_univ, one_smul]
    _ ≤ 2 * ‖f‖ * μ.real B + ε * μ.real Bᶜ := (norm_add_le _ _).trans <| add_le_add
        (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ ↦ hbad ω)
        (norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _) hgood)
    _ ≤ 2 * ‖f‖ * μ.real B + ε := by
        gcongr
        exact mul_le_of_le_one_right hε.le measureReal_le_one

/-- **The conditional central limit theorem on coding sets.** Let `Φ` be an admissible
nearest-neighbour potential and `μ` a Gibbs probability measure of `Φ`. Let `Λ_n` be finite
independent sets of the graph, and for their sites `i` let `Y i` be measurable vector functions of
the spin at `i` and its neighbours, bounded by `M` and centred under the single-site laws with
`μ`-almost every boundary condition. Let `V_n(ω)` be the sum over `i ∈ Λ_n` of the covariance
matrices of the `Y i` under the single-site laws with boundary condition `ω`, and suppose that for
every `s` the probability that `s • 1 ≤ V_n` fails in the Loewner order tends to `0`. If `N` is a
measurable matrix function with `N V * V * (N V)ᵀ = S` for every positive definite `V`, then
`N(V_n) (∑_{i ∈ Λ_n} Y i)` converges in law under `μ` to `N(0, S)`. -/
theorem tendstoInDistribution_codingSum_of_normalizer (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) {ι : Type*} {l : Filter ι} {Λ : ι → Finset I}
    (hΛ : ∀ n, G.IsIndepSet (Λ n : Set I)) {Y : I → (I → E) → EuclideanSpace ℝ κ}
    (hmeas : ∀ n, ∀ i ∈ Λ n, Measurable (Y i))
    (hloc : ∀ n, ∀ i ∈ Λ n, DependsOn (Y i) (insert i (G.neighborSet i)))
    {M : ℝ} (hbdd : ∀ n, ∀ i ∈ Λ n, ∀ x, ‖Y i x‖ ≤ M)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (hmean : ∀ n, ∀ i ∈ Λ n, ∀ᵐ ω ∂μ,
      ∫ y, Y i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0)
    {N : Matrix κ κ ℝ → Matrix κ' κ ℝ} (hNm : Measurable N) {S : Matrix κ' κ' ℝ}
    (hN : ∀ V : Matrix κ κ ℝ, V.PosDef → N V * V * (N V)ᵀ = S)
    (hV : ∀ s : ℝ, Tendsto (fun n ↦ μ {ω | ¬ (∑ i ∈ Λ n, covMatrix
      ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)) -
        s • (1 : Matrix κ κ ℝ)).PosSemidef}) l (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ κ'} (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    TendstoInDistribution
      (fun n (ω : (⊤ : Subshift Γ I E)) ↦ (N (∑ i ∈ Λ n, covMatrix
        ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)))).toEuclideanLin
          (∑ i ∈ Λ n, Y i ω.val)) l Z (fun _ ↦ μ) P := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun n ↦
    (measurable_normalizer_sum ρ Γ hΦ (hmeas n) hNm).aemeasurable) hZ.aemeasurable).2
      fun f ↦ ?_
  have hZf : ∫ ω, f (Z ω) ∂P = ∫ x, f x ∂multivariateGaussian 0 S :=
    hZ.integral_comp f.continuous.aestronglyMeasurable
  rw [hZf, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, h⟩ := exists_forall_norm_integral_normalizer_sub_le ρ Γ hΦ hnn hNm hN M f
    (half_pos hε)
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hV s)).const_mul (2 * ‖f‖)
  rw [ENNReal.toReal_zero, mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (half_pos hε)] with n hn
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  refine (h (hΛ n) (hmeas n) (hloc n) (hbdd n) hμ (hmean n)).trans_lt ?_
  simp only [Function.comp_apply, ← measureReal_def] at hn
  linarith

/-- **The conditional central limit theorem for a coding set in growing windows.** Let `Φ` be an
admissible nearest-neighbour potential, `μ` a Gibbs probability measure of `Φ`, `C` an independent
set of the graph and `D_n` finite windows with `#(C ∩ D_n) → ∞`. For `i ∈ C` let `Y i` be measurable
vector functions of the spin at `i` and its neighbours, bounded by `M` and centred under the
single-site laws with `μ`-almost every boundary condition. Let `V_n(ω)` be the sum over
`i ∈ C ∩ D_n` of the covariance matrices of the `Y i` under the single-site laws with boundary
condition `ω`, and suppose that for `μ`-almost every `ω` there is `δ > 0` with
`δ #(C ∩ D_n) • 1 ≤ V_n(ω)` in the Loewner order for all large `n`. If `sq` is a measurable matrix
function with `(sq V)ᵀ * sq V = V` for every positive definite `V`, then
`((sq V_n)ᵀ)⁻¹ (∑_{i ∈ C ∩ D_n} Y i)` converges in law under `μ` to a standard Gaussian vector. -/
theorem tendstoInDistribution_codingSum (hΦ : Φ.IsAdmissible ρ) (hnn : Φ.IsNearestNeighbour G)
    {C : Set I} [DecidablePred (· ∈ C)] (hC : G.IsIndepSet C) {D : ℕ → Finset I}
    (hcard : Tendsto (fun n ↦ #{i ∈ D n | i ∈ C}) atTop atTop)
    {Y : I → (I → E) → EuclideanSpace ℝ κ} (hmeas : ∀ i ∈ C, Measurable (Y i))
    (hloc : ∀ i ∈ C, DependsOn (Y i) (insert i (G.neighborSet i)))
    {M : ℝ} (hbdd : ∀ i ∈ C, ∀ x, ‖Y i x‖ ≤ M)
    {μ : Measure (⊤ : Subshift Γ I E)} [IsProbabilityMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (hmean : ∀ i ∈ C, ∀ᵐ ω ∂μ, ∫ y, Y i (update ω.val i y) ∂Φ.singleSiteLaw ρ i ω.val = 0)
    {sq : Matrix κ κ ℝ → Matrix κ κ ℝ} (hsqm : Measurable sq)
    (hsq : ∀ V : Matrix κ κ ℝ, V.PosDef → (sq V)ᵀ * sq V = V)
    (hV : ∀ᵐ ω ∂μ, ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, (∑ i ∈ D n with i ∈ C, covMatrix
      ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y)) -
        (δ * #{i ∈ D n | i ∈ C}) • (1 : Matrix κ κ ℝ)).PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ κ} (hZ : HasLaw Z (multivariateGaussian 0 1) P) :
    TendstoInDistribution
      (fun n (ω : (⊤ : Subshift Γ I E)) ↦ ((sq (∑ i ∈ D n with i ∈ C, covMatrix
        ((Φ.singleSiteLaw ρ i ω.val).map fun y ↦ Y i (update ω.val i y))))ᵀ⁻¹).toEuclideanLin
          (∑ i ∈ D n with i ∈ C, Y i ω.val)) atTop Z (fun _ ↦ μ) P := by
  have hmem {n : ℕ} {i : I} (hi : i ∈ ({i ∈ D n | i ∈ C} : Finset I)) : i ∈ C :=
    (Finset.mem_filter.1 hi).2
  refine tendstoInDistribution_codingSum_of_normalizer ρ Γ hΦ hnn (N := fun V ↦ (sq V)ᵀ⁻¹)
    (fun n ↦ hC.mono fun _ hi ↦ hmem hi) (fun _ i hi ↦ hmeas i (hmem hi))
    (fun _ i hi ↦ hloc i (hmem hi)) (fun _ i hi ↦ hbdd i (hmem hi)) hμ
    (fun _ i hi ↦ hmean i (hmem hi)) ?_ (fun V hV ↦ ?_) (fun s ↦ ?_) hZ
  · exact measurable_matrix_inv.comp (Matrix.measurable_iff.2 fun i j ↦ hsqm.eval_matrix)
  · have hdet : IsUnit (sq V).det := by
      refine isUnit_iff_ne_zero.2 fun h ↦ hV.det_pos.ne' ?_
      rw [← hsq V hV, Matrix.det_mul, h, mul_zero]
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
    nth_rw 2 [← hsq V hV]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (by rwa [Matrix.det_transpose]),
      Matrix.mul_nonsing_inv _ hdet]
  · have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      MeasurableSet.empty (fun n ↦ measurableSet_not_posSemidef_sum_covMatrix_sub ρ Γ hΦ
        (fun i hi ↦ hmeas i (hmem (n := n) hi)) s) ?_
    · simpa only [measure_empty] using hlim
    filter_upwards [hV] with ω ⟨δ, hδ, hω⟩
    filter_upwards [hω, ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hcard).const_mul_atTop hδ
      |>.eventually_ge_atTop s] with n hn hs
    simp only [mem_empty_iff_false, iff_false, not_not]
    -- `V_n - s = (V_n - δ #(C ∩ D_n)) + (δ #(C ∩ D_n) - s)`
    rw [Function.comp_apply] at hs
    have := hn.add (Matrix.PosSemidef.one.smul (sub_nonneg.2 hs))
    rwa [sub_smul, sub_add_sub_cancel] at this

end TauCeti.Potential
