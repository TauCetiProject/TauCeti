/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Approximation
public import TauCeti.Analysis.Sobolev.Wkp.Mollification
public import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Local smooth approximation in higher-order Sobolev spaces

On an open subdomain with compact closure inside `Ω`, restrictions of test functions on `Ω`
approximate every `W^{k,p}(Ω)` function in the full Sobolev norm, for `1 ≤ p < ∞`.
No regularity of the boundary is needed. The approximants control every weak derivative through
order `k`, and are smooth on the entire larger domain. This is the local approximation step
in the Meyers–Serrin theorem; it does not assert global density on an arbitrary open domain.

The construction mollifies zero extensions at radii smaller than the distance to the boundary,
then multiplies the smooth representative by a fixed test function equal to one near the
smaller domain. Interior derivative identities identify all its derivatives with mollified
weak derivative fields.

The mollified fields `TauCeti.Wkp.smoothField` converge in `Lᵖ(Ω)` as the bump radii tend to
zero (`TauCeti.Wkp.tendsto_eLpNorm_smoothField_sub`), so along a subsequence the gradients of the
mollifications of a `W^{1,p}(Ω)` function converge to its weak gradient almost everywhere
(`TauCeti.Wkp.exists_strictMono_ae_tendsto_gradient_smoothField`). For a `W^{2,p}(Ω)` function
with a continuous representative `ū`, a single mollification is then a smooth function close to
`ū` uniformly on a given compact subset `K` of `Ω` and with Hessian close to the weak Hessian in
`Lᵖ(K)`
(`TauCeti.Wkp.exists_contDiff_abs_sub_le_and_eLpNorm_fderiv_gradient_sub_le`). This is how
estimates for classical solutions of second-order equations pass to strong solutions. For
restrictions of test functions from a larger open set, `TauCeti.Wkp.restrictTestFunctionClosure`
packages their Sobolev-norm closure as a submodule and
`TauCeti.Wkp.range_restrictL_ofTestFunctionₗ_top` identifies the range of restricted whole-space
test functions with smooth compactly supported representatives.

## References

L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.3.1. The proof uses the
interior convolution identities and the local `Lᵖ` approximate identity already in Tau Ceti.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open Filter MeasureTheory Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega U : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

local instance : (mu.restrict (univ : Set E)).IsAddHaarMeasure := by
  rw [Measure.restrict_univ]
  infer_instance

/-- A localized smooth representative, with compact support in the original domain. -/
private def localTest (chi : 𝓓(Omega, ℝ)) (phi : ContDiffBump (0 : E))
    (k : ℕ) (u : Wkp mu Omega p k) : 𝓓(Omega, ℝ) :=
  ⟨fun x => chi x * smoothField phi (value k u) x,
    chi.contDiff.mul (contDiff_smoothField phi _),
    chi.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans chi.tsupport_subset⟩

private theorem localTest_lowerOrder (chi : 𝓓(Omega, ℝ)) (phi : ContDiffBump (0 : E))
    (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    localTest chi phi k (lowerOrder k u) = localTest chi phi (k + 1) u := by
  ext x
  simp only [localTest, value_succ]

private theorem localTest_eventuallyEq (chi : 𝓓(Omega, ℝ))
    (hchi : ∀ x ∈ U, chi x = 1) (phi : ContDiffBump (0 : E))
    (k : ℕ) (u : Wkp mu Omega p k) (x : E) (hx : x ∈ U) :
    (localTest chi phi k u : E → ℝ) =ᶠ[𝓝 x] smoothField phi (value k u) := by
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  simp [localTest, hchi y hy]

private theorem iteratedGradient_localTest (chi : 𝓓(Omega, ℝ))
    (hchi : ∀ x ∈ U, chi x = 1) (phi : ContDiffBump (0 : E))
    (hphi : ∀ x ∈ U, Metric.closedBall x phi.rOut ⊆ Omega) :
    ∀ (k : ℕ) (u : Wkp mu Omega p (k + 1)) (x : E), x ∈ U →
      iteratedGradientTestFunction (localTest chi phi (k + 1) u) k x =
        smoothField phi (iteratedGradient k u) x := by
  intro k u x hx
  -- Near `x ∈ U` the test function is the mollified value, and so are its derivatives.
  rw [iteratedGradientTestFunction_def,
    ((localTest_eventuallyEq chi hchi phi (k + 1) u x hx).iteratedGradientChain k).eq_of_nhds]
  exact iteratedGradientChain_smoothField_value k u phi x (hphi x hx)

/-- The restricted `Lᵖ` class of a mollified zero extension used in the approximation. -/
private def localAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    (f : Lp F p (mu.restrict Omega)) : Lp F p (mu.restrict U) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
    simpa only [one_smul] using Measure.restrict_mono_set mu (subset_univ (U : Set E)))
      (normedBumpLp hp phi (mu.restrict univ)
        (extendByZeroLpₗᵢ ℝ mu Omega.isOpen.nullMeasurableSet (subset_univ _) f))

private theorem localAverage_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    (f : Lp F p (mu.restrict Omega)) :
    localAverage (U := U) hp phi f =ᵐ[mu.restrict U] smoothField phi f := by
  have he := normedBumpLp_extendByZero_ae_eq_convolution hp phi Omega.isOpen.nullMeasurableSet f
  have he' := he.filter_mono
    (ae_mono (Measure.restrict_mono_set mu (subset_univ (U : Set E))))
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans (by
    simpa only [Measure.restrict_univ, smoothField_def] using he')

/-- As the bump radii tend to zero, the mollifications of a zero-extended field
`f ∈ Lᵖ(Ω; F)`, `p < ∞`, converge to `f` in `Lᵖ(Ω; F)`. -/
theorem tendsto_eLpNorm_smoothField_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hp : p ≠ ∞) {I : Type*} {l : Filter I} {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i => (phi i).rOut) l (𝓝 0)) (f : Lp F p (mu.restrict Omega)) :
    Tendsto (fun i => eLpNorm (smoothField (phi i) f - (f : E → F)) p (mu.restrict Omega)) l
      (𝓝 0) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (tendsto_normedBumpLp_extendByZero_restrict hp Omega.isOpen.nullMeasurableSet subset_rfl hphi f)
  refine h.congr fun i => eLpNorm_congr_ae ?_
  filter_upwards [localAverage_ae (U := Omega) hp (phi i) f,
    Lp.coeFn_LpToLpOfMeasureLeSMul (μ := mu.restrict (Omega : Set E))
      (ν := mu.restrict (Omega : Set E)) (c := 1) (by simp) (by simp) f] with x h1 h2
  simp only [Pi.sub_apply, ← h1, h2, localAverage]

/-- Along a subsequence, the gradients of the mollifications of `u ∈ W^{1,p}(Ω)`, `p < ∞`, with
bump radii tending to zero converge to the weak gradient almost everywhere on `Ω`: near each point
of `Ω` they are the mollified weak gradients, which converge to it in `Lᵖ(Ω)`. -/
theorem exists_strictMono_ae_tendsto_gradient_smoothField (hp : p ≠ ∞) (u : Wkp mu Omega p 1)
    {phi : ℕ → ContDiffBump (0 : E)} (hphi : Tendsto (fun k => (phi k).rOut) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ y ∂mu, y ∈ Omega →
      Tendsto (fun j => ∇ (smoothField (phi (ψ j)) (value 1 u)) y) atTop
        (𝓝 (iteratedGradient 0 u y)) := by
  obtain ⟨ψ, hψm, hψ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    (tendsto_eLpNorm_smoothField_sub hp hphi (iteratedGradient 0 u))).exists_seq_tendsto_ae
  refine ⟨ψ, hψm, ?_⟩
  filter_upwards [(ae_restrict_iff' Omega.isOpen.measurableSet).1 hψ] with y hy hyΩ
  -- Near `y` the bump balls eventually lie in `Ω`, where the gradient of the mollified value is
  -- the mollified weak gradient.
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen y hyΩ
  refine (hy hyΩ).congr' (((hphi.comp hψm.tendsto_atTop).eventually (gt_mem_nhds hρ)).mono
    fun j hj => ?_)
  exact (gradient_smoothField u (phi (ψ j)) y
    ((Metric.closedBall_subset_ball hj).trans hρΩ)).symm

/-- The restriction to `U` of the `W^{k,p}(Ω)` element of a test function is represented on `U`
by that test function. -/
theorem value_restrictL_ofTestFunctionₗ_ae (hU : U ≤ Omega) (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    (value k (restrictL hU k (ofTestFunctionₗ (mu := mu) (p := p) k phi)) : E → ℝ)
      =ᵐ[mu.restrict U] phi := by
  have hmono : ae (mu.restrict (U : Set E)) ≤ ae (mu.restrict (Omega : Set E)) :=
    ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))
  filter_upwards [value_restrictL_ae hU k (ofTestFunctionₗ (mu := mu) (p := p) k phi),
    (testFunctionLp_apply_ae (mu := mu) p phi).filter_mono hmono] with x h1 h2
  rw [h1, value_ofTestFunctionₗ, h2]

/-- An element of `W^{k,p}(Ω)` is the restriction of a test function on the whole space if and only
if its value is represented almost everywhere on `Ω` by a smooth compactly supported function on
`E`. -/
theorem range_restrictL_ofTestFunctionₗ_top (k : ℕ) :
    (range fun psi : 𝓓((⊤ : Opens E), ℝ) =>
      restrictL (le_top : Omega ≤ ⊤) k (ofTestFunctionₗ (mu := mu) (p := p) k psi)) =
    {u : Wkp mu Omega p k | ∃ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f} := by
  ext u
  constructor
  · rintro ⟨psi, rfl⟩
    exact ⟨psi, psi.contDiff, psi.hasCompactSupport,
      value_restrictL_ofTestFunctionₗ_ae (le_top : Omega ≤ ⊤) k psi⟩
  · rintro ⟨f, hf, hsupp, hu⟩
    let psi : 𝓓((⊤ : Opens E), ℝ) := ⟨f, hf, hsupp, subset_univ _⟩
    exact ⟨psi, ext k (Lp.ext
      ((value_restrictL_ofTestFunctionₗ_ae (le_top : Omega ≤ ⊤) k psi).trans hu.symm))⟩

/-- The closure in `W^{k,p}(U)` of the restrictions to `U` of test functions on `Ω`, as an
`ℝ`-submodule of `W^{k,p}(U)`. -/
def restrictTestFunctionClosure (mu : Measure E) [mu.IsAddHaarMeasure] {Omega U : Opens E}
    (hU : U ≤ Omega) (p : ENNReal) [Fact (1 ≤ p)] (k : ℕ) : Submodule ℝ (Wkp mu U p k) :=
  (LinearMap.range ((restrictL hU k).toLinearMap ∘ₗ
    ofTestFunctionₗ (mu := mu) (p := p) k)).topologicalClosure

/-- Membership in `TauCeti.Wkp.restrictTestFunctionClosure` is membership in the Sobolev-norm
closure of the restrictions to `U` of test functions on `Ω`. -/
theorem mem_restrictTestFunctionClosure_iff (hU : U ≤ Omega) {k : ℕ} {u : Wkp mu U p k} :
    u ∈ restrictTestFunctionClosure mu hU p k ↔
      u ∈ closure (range fun psi : 𝓓(Omega, ℝ) =>
        restrictL hU k (ofTestFunctionₗ (mu := mu) (p := p) k psi)) := by
  rw [restrictTestFunctionClosure, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    LinearMap.coe_range]
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_def]

private theorem value_restrict_localTest (hp : p ≠ ∞) (hU : U ≤ Omega)
    (chi : 𝓓(Omega, ℝ)) (hchi : ∀ x ∈ U, chi x = 1)
    (phi : ContDiffBump (0 : E)) (k : ℕ) (u : Wkp mu Omega p k) :
    value k (restrictL hU k (ofTestFunctionₗ (mu := mu) (p := p) k (localTest chi phi k u))) =
      localAverage hp phi (value k u) := by
  apply Lp.ext
  filter_upwards [value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) hU k
      (localTest chi phi k u),
    localAverage_ae (U := U) hp phi (value k u), ae_restrict_mem U.isOpen.measurableSet]
    with x hr ha hx
  rw [hr, ha]
  simp [localTest, hchi x hx]

private theorem iteratedGradient_restrict_localTest (hp : p ≠ ∞) (hU : U ≤ Omega)
    (chi : 𝓓(Omega, ℝ)) (hchi : ∀ x ∈ U, chi x = 1)
    (phi : ContDiffBump (0 : E))
    (hphi : ∀ x ∈ U, Metric.closedBall x phi.rOut ⊆ Omega)
    (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    iteratedGradient k (restrictL hU (k + 1)
      (ofTestFunctionₗ (mu := mu) (p := p) (k + 1) (localTest chi phi (k + 1) u))) =
        localAverage hp phi (iteratedGradient k u) := by
  apply Lp.ext
  filter_upwards [iteratedGradient_restrictL_ae hU k
      (ofTestFunctionₗ (mu := mu) (p := p) (k + 1) (localTest chi phi (k + 1) u)),
    iteratedGradientTestFunctionLp_apply_ae (mu := mu) p k
      (localTest chi phi (k + 1) u) |>.filter_mono
        (ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU))),
    localAverage_ae (U := U) hp phi (iteratedGradient k u),
    ae_restrict_mem U.isOpen.measurableSet] with x hr ht ha hx
  rw [hr, iteratedGradient_ofTestFunctionₗ, ht, ha]
  exact iteratedGradient_localTest chi hchi phi hphi k u x hx

private theorem tendsto_restrict_localTest (hp : p ≠ ∞) (hU : U ≤ Omega)
    (chi : 𝓓(Omega, ℝ)) (hchi : ∀ x ∈ U, chi x = 1)
    {I : Type*} {l : Filter I} {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i => (phi i).rOut) l (𝓝 0))
    (hinterior : ∀ i x, x ∈ U → Metric.closedBall x (phi i).rOut ⊆ Omega) :
    ∀ (k : ℕ) (u : Wkp mu Omega p k),
      Tendsto (fun i => restrictL hU k
        (ofTestFunctionₗ (mu := mu) (p := p) k (localTest chi (phi i) k u)))
        l (𝓝 (restrictL hU k u)) := by
  intro k u
  refine tendsto_of_tendsto_iteratedGradient (P := fun _ _ => True) (fun _ _ _ => trivial)
    (v := fun k u _ i => restrictL hU k
      (ofTestFunctionₗ (mu := mu) (p := p) k (localTest chi (phi i) k u)))
    (w := fun k u => restrictL hU k u) (fun k u _ i => ?_)
    (fun k u => lowerOrder_restrictL hU k u) (fun u _ => ?_) (fun k u _ => ?_) k u trivial
  · rw [lowerOrder_restrictL, lowerOrder_ofTestFunctionₗ, localTest_lowerOrder]
  · have h : Tendsto (fun i => localAverage hp (phi i) (value 0 u)) l
        (𝓝 (value 0 (restrictL hU 0 u))) :=
      Wkp.tendsto_mollified_value hp hU hphi 0 u
    simp only [value_zero] at h
    convert h using 1
    funext i
    simpa only [value_zero] using value_restrict_localTest hp hU chi hchi (phi i) 0 u
  · have h : Tendsto (fun i => localAverage hp (phi i) (iteratedGradient k u)) l
        (𝓝 (iteratedGradient k (restrictL hU (k + 1) u))) :=
      Wkp.tendsto_mollified_iteratedGradient hp hU hphi k u
    simpa only [← iteratedGradient_restrict_localTest hp hU chi hchi _ (hinterior _) k u] using h

/-- On every open subdomain with compact closure inside `Ω`, restrictions of test functions
on `Ω` approximate the restriction of a `W^{k,p}(Ω)` element in the full Sobolev norm.
The order is arbitrary, and no boundary regularity is assumed. -/
theorem exists_testFunction_approximation_restrictL (hp : p ≠ ∞)
    (hcompact : IsCompact (closure (U : Set E)))
    (hclosure : closure (U : Set E) ⊆ Omega) (k : ℕ) (u : Wkp mu Omega p k) :
    ∃ psi : ℕ → 𝓓(Omega, ℝ),
      Tendsto (fun j => restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hclosure)) k
        (ofTestFunctionₗ (mu := mu) (p := p) k (psi j))) atTop
        (𝓝 (restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hclosure)) k u)) := by
  obtain ⟨chi, hchi, -, hchi_one, hchi_cpt, hchi_ts⟩ :=
    hcompact.exists_contDiff_cutoff_eventuallyEq_one Omega.isOpen hclosure
  let chiTest : 𝓓(Omega, ℝ) := ⟨chi, hchi, hchi_cpt, hchi_ts⟩
  have hchiU : ∀ x ∈ U, chiTest x = 1 := by
    intro x hx
    simpa only [chiTest, TestFunction.coe_mk] using
      (hchi_one x (subset_closure hx)).self_of_nhds
  obtain ⟨δ, hδ, hδO⟩ := hcompact.exists_cthickening_subset_open Omega.isOpen hclosure
  let phi : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  refine ⟨fun j => localTest chiTest (phi j) k u,
    tendsto_restrict_localTest hp _ chiTest hchiU (ContDiffBump.tendsto_rOut_shrinking hδ) ?_ k u⟩
  intro j x hx
  exact (Metric.closedBall_subset_closedBall (ContDiffBump.rOut_shrinking_le hδ j)).trans
    ((Metric.closedBall_subset_cthickening (subset_closure hx) δ).trans hδO)

/-- The restriction of a `W^{k,p}(Ω)` function to an open subdomain compactly contained in `Ω`
is in the Sobolev-norm closure of restrictions of test functions on the larger domain. -/
theorem restrictL_mem_closure_range_ofTestFunctionₗ (hp : p ≠ ∞)
    (hcompact : IsCompact (closure (U : Set E)))
    (hclosure : closure (U : Set E) ⊆ Omega) (k : ℕ) (u : Wkp mu Omega p k) :
    restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hclosure)) k u ∈
      closure (Set.range (fun psi : 𝓓(Omega, ℝ) =>
        restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hclosure)) k
          (ofTestFunctionₗ (mu := mu) (p := p) k psi))) := by
  obtain ⟨psi, hpsi⟩ := exists_testFunction_approximation_restrictL hp hcompact hclosure k u
  exact mem_closure_of_tendsto hpsi (Eventually.of_forall fun j => ⟨psi j, rfl⟩)

/-- The order-one case of `TauCeti.Wkp.restrictL_mem_closure_range_ofTestFunctionₗ`, stated with
`W1p.restrictL` and `W1p.ofTestFunctionₗ` so that first-order callers need not rewrite through
`Wkp.restrictL_one` and `Wkp.ofTestFunctionₗ_one`. -/
theorem _root_.TauCeti.W1p.restrictL_mem_closure_range_ofTestFunctionₗ (hp : p ≠ ∞)
    (hcompact : IsCompact (closure (U : Set E)))
    (hclosure : closure (U : Set E) ⊆ Omega) (u : W1p mu Omega p) :
    W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hclosure)) u ∈
      closure (Set.range (fun psi : 𝓓(Omega, ℝ) =>
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hclosure))
          (W1p.ofTestFunctionₗ mu Omega p psi))) := by
  have h := Wkp.restrictL_mem_closure_range_ofTestFunctionₗ hp hcompact hclosure 1 u
  simp only [Wkp.restrictL_one, Wkp.ofTestFunctionₗ_one] at h
  exact h

/-- **Smooth approximation of a `W^{2,p}` function on a compact set.** Let `u ∈ W^{2,p}(Ω)`,
`p < ∞`, have a representative `ū` continuous on `Ω`, and let `K ⊆ Ω` be compact. For every
`η > 0` there is a smooth function `v` on the whole space with `|v - ū| ≤ η` on `K` whose Hessian
`D²v` is within `η` of the weak Hessian of `u` in `Lᵖ(K)`. -/
theorem exists_contDiff_abs_sub_le_and_eLpNorm_fderiv_gradient_sub_le (hp : p ≠ ∞)
    (u : Wkp mu Omega p 2) {ū : E → ℝ} (hcont : ContinuousOn ū Omega)
    (hū : (value 2 u : E → ℝ) =ᵐ[mu.restrict Omega] ū) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Omega) {η : ℝ} (hη : 0 < η) :
    ∃ v : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ (∀ y ∈ K, |v y - ū y| ≤ η) ∧
      eLpNorm (fun y => fderiv ℝ (∇ v) y - iteratedGradient 1 u y) p (mu.restrict K) ≤
        ENNReal.ofReal η := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Omega.isOpen hKΩ
  -- At points of `K`, `ū` moves by less than `η` over distances less than `ρ`.
  obtain ⟨ρ, hρ, hucont⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt ū
    (fun y hy => hcont.continuousAt (Omega.isOpen.mem_nhds (hKΩ hy)))
    (Metric.dist_mem_uniformity hη))
  -- Mollifiers of radius at most `min δ ρ / 2 < min δ ρ`.
  have hR : 0 < min δ ρ / 2 := half_pos (lt_min hδ hρ)
  let phi : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hR
  have hrlt (j : ℕ) : (phi j).rOut < min δ ρ :=
    (ContDiffBump.rOut_shrinking_le hR j).trans_lt (half_lt_self (lt_min hδ hρ))
  -- Near each point of `K`, the bump balls stay in `Ω`.
  have hball (j : ℕ) {y : E} (hy : y ∈ K) {z : E} (hz : z ∈ Metric.ball y (δ - (phi j).rOut)) :
      Metric.closedBall z (phi j).rOut ⊆ Omega := by
    refine Subset.trans ?_ ((Metric.closedBall_subset_cthickening hy δ).trans hδΩ)
    refine Metric.closedBall_subset_closedBall' ?_
    have hzy := Metric.mem_ball.1 hz
    linarith
  have hrδ (j : ℕ) : 0 < δ - (phi j).rOut := sub_pos.2 ((hrlt j).trans_le (min_le_left _ _))
  obtain ⟨j, hj⟩ := ((tendsto_eLpNorm_smoothField_sub hp (ContDiffBump.tendsto_rOut_shrinking hR)
    (iteratedGradient 1 u)).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  refine ⟨smoothField (phi j) (value 2 u), contDiff_smoothField _ _, fun y hy => ?_, ?_⟩
  · -- The mollification at `y` averages `ū` over a ball of radius less than `ρ`.
    rw [← Real.dist_eq]
    refine dist_smoothField_le (phi j) hū
      (Metric.ball_subset_closedBall.trans (hball j hy (Metric.mem_ball_self (hrδ j))))
      fun z hz => ?_
    rw [dist_comm]
    exact (hucont ((Metric.mem_ball'.1 hz).trans ((hrlt j).trans_le (min_le_right _ _))) hy).le
  · -- On `K` the Hessian of the mollification is the mollified weak Hessian.
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hKΩ le_rfl)).trans hj)
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [Pi.sub_apply, fderiv_gradient_smoothField_value u (phi j)
      (hball j hy (Metric.mem_ball_self (hrδ j)))]

end TauCeti.Wkp
