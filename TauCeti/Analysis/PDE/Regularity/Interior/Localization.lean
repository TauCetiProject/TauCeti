/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Extension.Estimate
import TauCeti.Analysis.Sobolev.Wkp.Leibniz

/-!
# Localization of a weak elliptic equation by a smooth cutoff

For a Lipschitz principal coefficient field `a` and a weak solution `u ∈ H¹(Ω)` of
`-div(a ∇u) = f` in `Ω ⊆ H` with `f ∈ L²(Ω)`, multiplying `u` by a smooth compactly supported
cutoff `ψ` with `tsupport ψ ∩ H ⊆ Ω` and `ψ u ∈ H¹₀(Ω)` and extending by zero produces a weak
solution `w ∈ H¹₀(H)` of

`-div(a ∇w) = ψ f - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)` on `H`,

extended by zero (`TauCeti.PDE.localizedForcing`). No ellipticity and no regularity of `∂Ω` is
needed. When `ψ` is compactly supported in `Ω`, this yields a whole-space weak solution agreeing
with `u` and `f` near a compact subset of `Ω`.

The file also proves quantitative `L²` bounds for `localizedForcing`, shows that for `Cᵏ⁺¹`
coefficients, `f ∈ W^{k,2}(Ω)` and `u ∈ W^{k+1,2}(Ω)` the localized forcing lies in `W^{k,2}(Ω)`,
and extends that higher-order forcing by zero to `H` when `ψ u ∈ H¹₀(Ω)`.

## Main declarations

* `TauCeti.PDE.localizedForcing`: the forcing term in the localized equation.
* `TauCeti.PDE.exists_value_ae_eq_localizedForcing`: for `Cᵏ⁺¹` coefficients, `f ∈ W^{k,2}(Ω)`
  and `u ∈ W^{k+1,2}(Ω)`, the localized forcing lies in `W^{k,2}(Ω)`.
* `TauCeti.PDE.norm_localizedForcing_le`, `TauCeti.PDE.eLpNorm_localizedForcing_le` and
  `TauCeti.PDE.norm_le_of_ae_eq_indicator_localizedForcing`: pointwise and `L²` bounds for the
  localized forcing.
* `TauCeti.PDE.exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem`: a cutoff `ψ u`
  of a weak solution on `Ω ⊆ H`, with `tsupport ψ ∩ H ⊆ Ω` and `ψ u ∈ H¹₀(Ω)`, extended by zero,
  is a weak solution on `H` with an explicit `L²` forcing term.
* `TauCeti.PDE.exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul`: its case `H = ℝⁿ`, for
  a cutoff compactly supported in `Ω`.
* `TauCeti.PDE.exists_isWeakSolutionDirichlet_top_ae_eq_on_of_isCompact`: near a compact subset
  of `Ω`, a weak solution and its forcing agree with a whole-space weak solution and its forcing.
* `TauCeti.PDE.exists_isWeakSolutionDirichlet_value_ae_eq_indicator_and_norm_eq`: refinement of
  `exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem` to a given representative of
  the localized forcing in `W^{k,2}(Ω)`, whose extension by zero has the same norm.
* `TauCeti.PDE.exists_isWeakSolutionDirichlet_value_ae_eq_indicator`: refinement of
  `exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem` to `W^{k,2}` forcing.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

section LocalizedEquation

variable {H : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {K : ℝ≥0}
  {M : ℝ}

/-- The test function `φ ⟨v, a ∇ψ⟩`, for a test function `φ` on `H` and a smooth cutoff `ψ` with
`tsupport ψ ∩ H ⊆ Ω`, is Lipschitz with compact support in `Ω`. -/
private theorem exists_lipschitzWith_mul_matrixBilinearForm_gradient
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ∩ H ⊆ (Omega : Set (EuclideanSpace ℝ ι))) (φ : 𝓓(H, ℝ))
    (v : EuclideanSpace ℝ ι) :
    ∃ L : ℝ≥0, LipschitzWith L (fun y => φ y * matrixBilinearForm (a y) v (∇ ψ y)) ∧
      HasCompactSupport (fun y => φ y * matrixBilinearForm (a y) v (∇ ψ y)) ∧
      tsupport (fun y => φ y * matrixBilinearForm (a y) v (∇ ψ y)) ⊆ Omega := by
  obtain ⟨Lh, hLh⟩ := exists_lipschitzWith_matrixBilinearForm_gradient hK hψ hψc v
  have hhc : HasCompactSupport fun y => matrixBilinearForm (a y) v (∇ ψ y) :=
    hψc.mono' ((subset_tsupport _).trans (tsupport_matrixBilinearForm_gradient_subset ψ v))
  obtain ⟨Ch, hCh⟩ := hLh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨Lφ, hLφ⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hsupp : Function.support (fun y => φ y * matrixBilinearForm (a y) v (∇ ψ y)) ⊆
      tsupport ψ ∩ tsupport φ := fun x hx =>
    ⟨tsupport_matrixBilinearForm_gradient_subset (a := a) ψ v
      (subset_tsupport _ fun h0 => hx (by simp only [h0, mul_zero])),
      subset_tsupport _ fun h0 => hx (by simp only [h0, zero_mul])⟩
  refine ⟨_, holderWith_one.1 ((ContinuousLinearMap.mul ℝ ℝ).holderWith_comp₂
      (holderWith_one.2 hLφ) (holderWith_one.2 hLh) (Mf := Cφ.toNNReal) (Mg := Ch.toNNReal)
      (fun x => (hCφ x).trans (Real.le_coe_toNNReal _))
      (fun x => (hCh x).trans (Real.le_coe_toNNReal _))), hψc.mono' (hsupp.trans inter_subset_left),
    (closure_minimal hsupp ((isClosed_tsupport ψ).inter (isClosed_tsupport _))).trans
      fun x hx => hts ⟨hx.1, φ.tsupport_subset hx.2⟩⟩

/-- **Integration by parts against the conormal field of a cutoff.** For `u ∈ H¹(Ω)`, a test
function `φ` on an open set `H`, and a smooth compactly supported `ψ` with
`tsupport ψ ∩ H ⊆ Ω`,

`∫_Ω u (⟨∇φ, a ∇ψ⟩ + φ div(a ∇ψ)) = -∫_Ω φ ⟨∇u, a ∇ψ⟩`,

the integration by parts of `u` against the Lipschitz components of `φ a ∇ψ`, which are compactly
supported in `Ω`. -/
private theorem setIntegral_value_mul_eq_neg
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) (u : W1p mu Omega 2)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ∩ H ⊆ (Omega : Set (EuclideanSpace ℝ ι))) (φ : 𝓓(H, ℝ)) :
    ∫ x in Omega, W1p.value u x * (matrixBilinearForm (a x) (∇ φ x) (∇ ψ x)
        + φ x * divMatrixGradient a ψ x) ∂mu
      = -∫ x in Omega, φ x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x) ∂mu := by
  set b := EuclideanSpace.basisFun ι ℝ
  set h : ι → EuclideanSpace ℝ ι → ℝ := fun i y => matrixBilinearForm (a y) (b i) (∇ ψ y)
  choose Lh hLh using fun i => exists_lipschitzWith_matrixBilinearForm_gradient hK hψ hψc (b i)
  choose L hLg hgc hgs using fun i =>
    exists_lipschitzWith_mul_matrixBilinearForm_gradient hK hψ hψc hts φ (b i)
  -- Each `gᵢ = φ hᵢ` is Lipschitz with compact support in `Ω`.
  set g : ι → EuclideanSpace ℝ ι → ℝ := fun i y => φ y * h i y
  have key : ∀ i, ∫ x in Omega, lineDeriv ℝ (g i) x (b i) * W1p.value u x ∂mu =
      -∫ x in Omega, g i x * ⟪W1p.gradient u x, b i⟫_ℝ ∂mu := fun i =>
    W1p.setIntegral_lineDeriv_mul_value_eq_neg (by norm_num) u (hLg i) (hgc i) (hgs i) (b i)
  -- The product rule for `φ hᵢ`, in the direction `bᵢ`, at every point where `hᵢ` is
  -- differentiable, hence almost everywhere by Rademacher's theorem.
  have hderiv : ∀ᵐ x ∂mu, ∀ i, lineDeriv ℝ (g i) x (b i)
      = ⟪∇ φ x, b i⟫_ℝ * h i x + φ x * lineDeriv ℝ (h i) x (b i) := by
    refine ae_all_iff.2 fun i => (hLh i).ae_differentiableAt.mono fun x hhx => ?_
    have hφx : DifferentiableAt ℝ φ x := (φ.contDiff.differentiable (by simp)) x
    have hmul : DifferentiableAt ℝ (fun y => φ y * h i y) x := hφx.mul hhx
    rw [hmul.lineDeriv_eq_fderiv, hhx.lineDeriv_eq_fderiv, fderiv_fun_mul hφx hhx,
      inner_gradient_left]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hint1 := fun i => W1p.integrable_lineDeriv_mul_value u (hLg i) (hgc i) (b i)
  have hint2 := fun i => W1p.integrable_mul_inner_gradient u (hLg i).continuous (hgc i) (b i)
  calc ∫ x in Omega, W1p.value u x * (matrixBilinearForm (a x) (∇ φ x) (∇ ψ x)
        + φ x * divMatrixGradient a ψ x) ∂mu
      = ∫ x in Omega, ∑ i, lineDeriv ℝ (g i) x (b i) * W1p.value u x ∂mu := by
        refine integral_congr_ae ((ae_restrict_of_ae hderiv).mono fun x hx => ?_)
        simp only [hx, divMatrixGradient_def]
        rw [← sum_inner_mul_matrixBilinearForm (A := a x)]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add, add_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h]
        ring
    _ = ∑ i, ∫ x in Omega, lineDeriv ℝ (g i) x (b i) * W1p.value u x ∂mu :=
        integral_finsetSum _ fun i _ => hint1 i
    _ = ∑ i, -∫ x in Omega, g i x * ⟪W1p.gradient u x, b i⟫_ℝ ∂mu :=
        Finset.sum_congr rfl fun i _ => key i
    _ = -∫ x in Omega, ∑ i, g i x * ⟪W1p.gradient u x, b i⟫_ℝ ∂mu := by
        rw [integral_finsetSum _ fun i _ => hint2 i, Finset.sum_neg_distrib]
    _ = -∫ x in Omega, φ x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x) ∂mu := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← sum_inner_mul_matrixBilinearForm (A := a x), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [g, h]
        ring

/-! ### The localized equation -/

/-- The right-hand side of the equation satisfied by a cutoff `ψ u` of a weak solution `u` of
`-div(a ∇u) = f`:

`-div(a ∇(ψ u)) = ψ f - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)`. -/
def localizedForcing (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) (x : EuclideanSpace ℝ ι) : ℝ :=
  ψ x * f x - matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x)
    - matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x) - W1p.value u x * divMatrixGradient a ψ x

/-- The defining formula for `localizedForcing`. -/
theorem localizedForcing_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι → ℝ)
    (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) (x : EuclideanSpace ℝ ι) :
    localizedForcing a ψ f u x =
      ψ x * f x - matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x)
        - matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)
        - W1p.value u x * divMatrixGradient a ψ x := by
  rw [localizedForcing]

/-- Where the cutoff `ψ` is identically one near `x`, the localized forcing is `f` itself at `x`:
its other terms carry `∇ψ` or `div(a ∇ψ)`, which vanish there. -/
theorem localizedForcing_eq_of_eventuallyEq_one {ψ : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hψ : ψ =ᶠ[𝓝 x] fun _ => (1 : ℝ)) (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p mu Omega 2) : localizedForcing a ψ f u x = f x := by
  rw [localizedForcing_def, hψ.eq_of_nhds, hψ.gradient_eq.trans (gradient_fun_const x 1),
    divMatrixGradient_eq_zero_of_eventuallyEq_const hψ]
  simp

/-- The localized forcing term is square integrable, since each of its terms is an `L²(Ω)`
function times a bounded one. -/
theorem memLp_localizedForcing
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p mu Omega 2) :
    MemLp (localizedForcing a ψ f u) 2 (mu.restrict Omega) := by
  obtain ⟨N, _, hψN, -⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  obtain ⟨C, hC⟩ := exists_norm_divMatrixGradient_le hK hψ hψc
  have hgψ := ContDiff.continuous_gradient hψ (by simp)
  -- The field times `∇ ψ` is continuous with compact support, hence bounded.
  have ha : Continuous fun x => ‖matrixBilinearForm (a x)‖ :=
    hK.continuous.norm (E := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
  obtain ⟨D, hD⟩ :=
    (ha.mul hgψ.norm).bounded_above_of_compact_support hψc.gradient.norm.mul_left
  have hM' (x : EuclideanSpace ℝ ι) : ‖matrixBilinearForm (a x)‖ * ‖∇ ψ x‖ ≤ D :=
    (Real.le_norm_self _).trans (by simpa only [Pi.mul_apply] using hD x)
  have h1 : MemLp (fun x => ψ x * f x) 2 (mu.restrict Omega) :=
    (Lp.memLp f).of_le_mul (c := N)
      (hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψN x) (norm_nonneg _))
  have h2 : MemLp (fun x => matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x)) 2
      (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient u)).of_le_mul (c := D)
      (aestronglyMeasurable_matrixBilinearForm_apply hK.continuous.aestronglyMeasurable
        (Lp.aestronglyMeasurable _) hgψ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans <| by
          calc _ = (‖matrixBilinearForm (a x)‖ * ‖∇ ψ x‖) * ‖W1p.gradient u x‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hM' x) (norm_nonneg _))
  have h3 : MemLp (fun x => matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)) 2
      (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient u)).of_le_mul (c := D)
      (aestronglyMeasurable_matrixBilinearForm_apply hK.continuous.aestronglyMeasurable
        hgψ.aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun x => ((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans <|
          mul_le_mul_of_nonneg_right (hM' x) (norm_nonneg _))
  have h4 : MemLp (fun x => W1p.value u x * divMatrixGradient a ψ x) 2 (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u)).of_le_mul (c := C)
      ((Lp.aestronglyMeasurable _).mul
        (measurable_divMatrixGradient hK.continuous hψ).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  exact ((h1.sub h2).sub h3).sub h4

/-- **The localized forcing gains the regularity of the data for `Cᵏ⁺¹` coefficients.** Let the
entries of `a` be of class `Cᵏ⁺¹`, let `ψ` be smooth with compact support, let `F ∈ W^{k,2}(Ω)`
and let `u ∈ W^{k+1,2}(Ω)`. Then the forcing `ψ F - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)` of
the equation satisfied by `ψ u`, when `u` solves `-div(a ∇u) = F`, lies in `W^{k,2}(Ω)`: it
combines `F`, the first derivatives of `u` and `u` itself with compactly supported `Cᵏ`
multipliers; that of `u` is `div(a ∇ψ)`, which costs one derivative of `a`. -/
theorem exists_value_ae_eq_localizedForcing (k : ℕ)
    (hsmooth : ∀ i j, ContDiff ℝ (k + 1) fun x => a x i j) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (F : Wkp mu Omega 2 k)
    (U : Wkp mu Omega 2 (k + 1)) :
    ∃ h : Wkp mu Omega 2 k, Wkp.value k h =ᵐ[mu.restrict Omega]
      localizedForcing a ψ (Wkp.value k F) (Wkp.firstOrder k U) := by
  set b := EuclideanSpace.basisFun ι ℝ
  set u : W1p mu Omega 2 := Wkp.firstOrder k U
  have hgψ : ContDiff ℝ ∞ (∇ ψ) := hψ.gradient_right (m := ∞) (by simp)
  -- The multipliers of the first derivatives of `u` and of `u` itself.
  set c : ι → EuclideanSpace ℝ ι → ℝ := fun i x =>
    -(matrixBilinearForm (a x) (b i) (∇ ψ x) + matrixBilinearForm (a x) (∇ ψ x) (b i))
  have hc : ∀ i, ContDiff ℝ k (c i) := fun i =>
    have hak : ∀ i j, ContDiff ℝ k fun x => a x i j := fun i j => (hsmooth i j).of_le (by simp)
    ((contDiff_matrixBilinearForm_apply hak contDiff_const (hgψ.of_le (by simp))).add
      (contDiff_matrixBilinearForm_apply hak (hgψ.of_le (by simp)) contDiff_const)).neg
  have hcc : ∀ i, HasCompactSupport (c i) := fun i => hψc.mono' fun x hx => by
    by_contra hxψ
    exact hx (by simp [c, gradient_of_notMem_tsupport hxψ])
  have hc₀c : HasCompactSupport fun x => -divMatrixGradient a ψ x := hψc.mono' fun x hx => by
    by_contra hxψ
    exact hx (by simp [divMatrixGradient_eq_zero_of_notMem_tsupport hxψ])
  -- The first derivatives of `u` lie in `W^{k,2}(Ω)`, since `u ∈ W^{k+1,2}(Ω)`.
  have hdv : ∀ i, Wkp.value k (Wkp.lineDerivL (b i) k U) =ᵐ[mu.restrict Omega]
      fun x => ⟪W1p.gradient u x, b i⟫_ℝ := fun i => Wkp.value_lineDerivL_ae (b i) k U
  have hu : Wkp.value k (Wkp.lowerOrder k U) = W1p.value u := by
    rw [← Wkp.value_succ, Wkp.value_firstOrder]
  -- Multiplying by a compactly supported `Cᵏ` function preserves `W^{k,2}(Ω)`.
  obtain ⟨T, hT⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport k hψ hψc F
  choose S hS using fun i => Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    ((hcc i).bddDerivOn (hc i) _) (Wkp.lineDerivL (b i) k U)
  obtain ⟨Z, hZ⟩ := Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    (hc₀c.bddDerivOn (contDiff_divMatrixGradient hsmooth (hψ.of_le (by simp))).neg _)
    (Wkp.lowerOrder k U)
  rw [hu] at hZ
  refine ⟨T + ∑ i, S i + Z, ?_⟩
  filter_upwards [Wkp.value_add_ae k (T + ∑ i, S i) Z, Wkp.value_add_ae k T (∑ i, S i),
    Wkp.value_finsetSum_ae k Finset.univ S, hT, hZ, ae_all_iff.2 hS, ae_all_iff.2 hdv]
    with x h1 h2 h3 h4 h5 h6 h7
  -- Expand both bilinear terms along the basis in the slot of `∇u`.
  have hB₁ : ∑ i, ⟪W1p.gradient u x, b i⟫_ℝ * matrixBilinearForm (a x) (b i) (∇ ψ x) =
      matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x) :=
    sum_inner_mul_matrixBilinearForm _ _
  have hB₂ : ∑ i, ⟪W1p.gradient u x, b i⟫_ℝ * matrixBilinearForm (a x) (∇ ψ x) (b i) =
      matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x) :=
    by simpa only [matrixBilinearForm_transpose_apply] using
      sum_inner_mul_matrixBilinearForm (A := (a x).transpose) (W1p.gradient u x) (∇ ψ x)
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2, h3, h4, h5, localizedForcing_def]
  simp only [h6, h7, c, ← hB₁, ← hB₂]
  simp only [neg_add, neg_mul, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [mul_comm _ ⟪W1p.gradient u x, _⟫_ℝ]
  ring

/-- **A pointwise bound for the localized forcing term.** If `|ψ| ≤ P`, `‖∇ψ‖ ≤ N`,
`|div(a ∇ψ)| ≤ D` and `‖a(x)‖ ≤ M` everywhere, then at every point

`|ψ f - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)| ≤ P |f| + 2 M N ‖∇u‖ + D |u|`. -/
theorem norm_localizedForcing_le {M N P D : ℝ} (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hP : ∀ x, |ψ x| ≤ P) (hN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (hD : ∀ x, ‖divMatrixGradient a ψ x‖ ≤ D) (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p mu Omega 2) (x : EuclideanSpace ℝ ι) :
    ‖localizedForcing a ψ f u x‖ ≤
      P * ‖f x‖ + 2 * (M * N) * ‖W1p.gradient u x‖ + D * ‖W1p.value u x‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (matrixBilinearForm (a 0))).trans (hM 0)
  have hMN : ‖matrixBilinearForm (a x)‖ * ‖∇ ψ x‖ ≤ M * N :=
    mul_le_mul (hM x) (hN x) (norm_nonneg _) hM0
  have h1 := (matrixBilinearForm (a x)).le_opNorm₂ (W1p.gradient u x) (∇ ψ x)
  have h2 := (matrixBilinearForm (a x)).le_opNorm₂ (∇ ψ x) (W1p.gradient u x)
  rw [localizedForcing_def]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right (hP x) (norm_nonneg (f x)),
    mul_le_mul_of_nonneg_right hMN (norm_nonneg (W1p.gradient u x)),
    mul_le_mul_of_nonneg_left (hD x) (norm_nonneg (W1p.value u x))]

/-- **An `L²` bound for the localized forcing term.** If `|ψ| ≤ P`, `‖∇ψ‖ ≤ N`,
`|div(a ∇ψ)| ≤ D` and `‖a(x)‖ ≤ M` everywhere, then the forcing term of the localized equation
satisfies

`‖ψ f - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)‖_{L²(Ω)} ≤ P ‖f‖ + 2 M N ‖∇u‖ + D ‖u‖`. -/
theorem eLpNorm_localizedForcing_le {M N P D : ℝ} (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (ha : Continuous fun x => matrixBilinearForm (a x)) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hP : ∀ x, |ψ x| ≤ P) (hN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (hD : ∀ x, ‖divMatrixGradient a ψ x‖ ≤ D) (f : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p mu Omega 2) :
    eLpNorm (localizedForcing a ψ f u) 2 (mu.restrict Omega) ≤
      ENNReal.ofReal (P * ‖f‖ + 2 * (M * N) * ‖W1p.gradient u‖ + D * ‖W1p.value u‖) := by
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have hMN : 0 ≤ 2 * (M * N) := mul_nonneg zero_le_two (mul_nonneg
    ((norm_nonneg (matrixBilinearForm (a 0))).trans (hM 0)) ((norm_nonneg _).trans (hN 0)))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hgψ := (ContDiff.continuous_gradient hψ (by simp)).aestronglyMeasurable
    (μ := mu.restrict Omega)
  have hBm := ha.aestronglyMeasurable (μ := mu.restrict Omega)
  have hmeas : AEStronglyMeasurable (localizedForcing a ψ f u) (mu.restrict Omega) :=
    (((hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).sub
      (aestronglyMeasurable_matrixBilinearForm_apply hBm (Lp.aestronglyMeasurable _) hgψ)).sub
      (aestronglyMeasurable_matrixBilinearForm_apply hBm hgψ (Lp.aestronglyMeasurable _))).sub
      ((Lp.aestronglyMeasurable _).mul (measurable_divMatrixGradient ha hψ).aestronglyMeasurable)
  set F₁ : EuclideanSpace ℝ ι → ℝ := fun x => P * ‖f x‖
  set F₂ : EuclideanSpace ℝ ι → ℝ := fun x => 2 * (M * N) * ‖W1p.gradient u x‖
  set F₃ : EuclideanSpace ℝ ι → ℝ := fun x => D * ‖W1p.value u x‖
  -- Each term of the pointwise bound is a nonnegative multiple of the norm of an `L²` function.
  have key : ∀ {C X : ℝ} {g : EuclideanSpace ℝ ι → ℝ}, 0 ≤ C →
      eLpNorm g 2 (mu.restrict Omega) = ENNReal.ofReal X →
      eLpNorm (fun x => C * g x) 2 (mu.restrict Omega) ≤ ENNReal.ofReal (C * X) :=
    fun {C _ g} hC hg => by
      rw [ENNReal.ofReal_mul hC, ← hg, ← Real.eNorm_of_nonneg hC]
      exact (eLpNorm_const_smul C g 2 (mu.restrict Omega)).le
  have h₁ : eLpNorm F₁ 2 (mu.restrict Omega) ≤ ENNReal.ofReal (P * ‖f‖) :=
    key hP0 (by rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), ofReal_norm, Lp.eNorm_def])
  have h₂ : eLpNorm F₂ 2 (mu.restrict Omega) ≤
      ENNReal.ofReal (2 * (M * N) * ‖W1p.gradient u‖) :=
    key hMN (by rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), ofReal_norm, Lp.eNorm_def])
  have h₃ : eLpNorm F₃ 2 (mu.restrict Omega) ≤ ENNReal.ofReal (D * ‖W1p.value u‖) :=
    key hD0 (by rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), ofReal_norm, Lp.eNorm_def])
  calc eLpNorm (localizedForcing a ψ f u) 2 (mu.restrict Omega)
      ≤ eLpNorm (F₁ + F₂ + F₃) 2 (mu.restrict Omega) :=
        eLpNorm_mono_ae_real hmeas (.of_forall fun x => by
          simpa only [F₁, F₂, F₃, Pi.add_apply] using norm_localizedForcing_le hM hP hN hD f u x)
    _ ≤ eLpNorm F₁ 2 (mu.restrict Omega) + eLpNorm F₂ 2 (mu.restrict Omega) +
          eLpNorm F₃ 2 (mu.restrict Omega) :=
        (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
    _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add (add_le_add h₁ h₂) h₃

/-- **The `L²` norm of the zero extension of the localized forcing term.** If `Ω ⊆ H` and
`g ∈ L²(H)` agrees almost everywhere with the extension by zero of the localized forcing term of
`eLpNorm_localizedForcing_le`, then `‖g‖ ≤ P ‖f‖ + 2 M N ‖∇u‖ + D ‖u‖` under the same bounds. -/
theorem norm_le_of_ae_eq_indicator_localizedForcing {M N P D : ℝ} (hΩH : Omega ≤ H)
    (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (ha : Continuous fun x => matrixBilinearForm (a x)) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hP : ∀ x, |ψ x| ≤ P) (hN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (hD : ∀ x, ‖divMatrixGradient a ψ x‖ ≤ D) {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p mu Omega 2} {g : Lp ℝ 2 (mu.restrict H)}
    (hg : ∀ᵐ x ∂mu.restrict H, g x = (Omega : Set (EuclideanSpace ℝ ι)).indicator
      (localizedForcing a ψ f u) x) :
    ‖g‖ ≤ P * ‖f‖ + 2 * (M * N) * ‖W1p.gradient u‖ + D * ‖W1p.value u‖ := by
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have hMN : 0 ≤ 2 * (M * N) := mul_nonneg zero_le_two (mul_nonneg
    ((norm_nonneg (matrixBilinearForm (a 0))).trans (hM 0)) ((norm_nonneg _).trans (hN 0)))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  rw [Lp.norm_def, eLpNorm_congr_ae hg, eLpNorm_indicator_eq_eLpNorm_restrict
    Omega.isOpen.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict Omega.isOpen.measurableSet,
    inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hΩH)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eLpNorm_localizedForcing_le hM ha hψ hP hN hD f u)

/-- **The weak equation tested against `ψ φ`.** For a weak solution `u` of `-div(a ∇u) = f` in
`Ω ⊆ H`, a smooth compactly supported `ψ` with `tsupport ψ ∩ H ⊆ Ω`, and a test function `φ` on
`H`, the product `ψ φ` is an admissible test function, and its gradient is `ψ ∇φ + φ ∇ψ`. -/
private theorem setIntegral_matrixBilinearForm_smul_add_eq (hΩH : Omega ≤ H)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ∩ H ⊆ (Omega : Set (EuclideanSpace ℝ ι))) (φ : 𝓓(H, ℝ)) :
    ∫ x in Omega, matrixBilinearForm (a x) (ψ x • ∇ φ x + φ x • ∇ ψ x) (W1p.gradient u x) ∂mu =
      ∫ x in Omega, ψ x * f x * φ x ∂mu := by
  obtain ⟨N, hN, hψN, hgradN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  have hψN' : ∀ x ∈ Omega, |ψ x| ≤ N := fun x _ => hψN x
  have hgradN' : ∀ x ∈ Omega, ‖∇ ψ x‖ ≤ N := fun x _ => hgradN x
  have hΩ : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ H := SetLike.coe_subset_coe.mpr hΩH
  -- `φ` as an element of `H¹(Ω)`, and the test function `ψ φ ∈ H¹₀(Ω)`.
  set φΩ := W1p.restrictL hΩH (W1p.ofTestFunctionₗ mu H 2 φ)
  have hφv : ∀ᵐ x ∂mu.restrict Omega, W1p.value φΩ x = φ x := by
    filter_upwards [W1p.value_restrictL_ae hΩH (W1p.ofTestFunctionₗ mu H 2 φ),
      ae_restrict_of_ae_restrict_of_subset hΩ (testFunctionLp_apply_ae (mu := mu) 2 φ)]
      with x h1 h2
    rw [h1, W1p.value_ofTestFunctionₗ, h2]
  have hφg : ∀ᵐ x ∂mu.restrict Omega, W1p.gradient φΩ x = ∇ φ x :=
    W1p.gradient_restrictL_ofTestFunctionₗ_ae hΩH φ
  set v := W1p.contDiffSMul ψ hψ hN hψN' hgradN' φΩ
  -- `ψ φ` vanishes off the compact set `tsupport φ ∩ tsupport ψ ⊆ Ω`.
  have hv : v ∈ w1p0Submodule mu Omega 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num)
      (φ.hasCompactSupport.inter_right (isClosed_tsupport ψ))
      (fun x hx => hts ⟨hx.2, φ.tsupport_subset hx.1⟩) ?_
    filter_upwards [W1p.value_contDiffSMul_ae hψ hN hψN' hgradN' φΩ, hφv] with x h1 h2 hxK
    rw [h1, h2, smul_eq_mul]
    by_cases hxφ : x ∈ tsupport φ
    · rw [image_eq_zero_of_notMem_tsupport fun hxψ => hxK ⟨hxφ, hxψ⟩, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxφ, mul_zero]
  have h := hu ⟨v, hv⟩
  simp only at h
  rw [energyFormH1_zero_zero_eq_setIntegral] at h
  calc _ = ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_contDiffSMul_ae hψ hN hψN' hgradN' φΩ, hφv, hφg]
          with x h1 h2 h3
        rw [h1, h2, h3]
    _ = ∫ x in Omega, f x * W1p.value v x ∂mu := h
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_contDiffSMul_ae hψ hN hψN' hgradN' φΩ, hφv] with x h1 h2
        rw [h1, h2, smul_eq_mul]
        ring

/-- A function vanishing wherever the cutoff `ψ`, its gradient, and `div(a ∇ψ)` vanish has compact
support if `ψ` does. -/
private theorem hasCompactSupport_of_forall_eq_zero_cutoff {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψc : HasCompactSupport ψ) (W : EuclideanSpace ℝ ι → ℝ)
    (hW : ∀ x, ψ x = 0 → ∇ ψ x = 0 → divMatrixGradient a ψ x = 0 → W x = 0) :
    HasCompactSupport W :=
  hψc.mono' fun x hx => by_contra fun hxψ => hx (hW x (image_eq_zero_of_notMem_tsupport hxψ)
    (gradient_of_notMem_tsupport hxψ) (divMatrixGradient_eq_zero_of_notMem_tsupport hxψ))

/-- An `L²` function times a square-integrable weight is integrable. -/
private theorem integrable_of_norm_le_mul_memLp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F W g : X → ℝ} (hF : MemLp F 2 ν) (hW : MemLp W 2 ν) (hg : AEStronglyMeasurable g ν)
    (hle : ∀ x, ‖g x‖ ≤ W x * F x) : Integrable g ν :=
  (hW.integrable_mul hF).mono' hg (Filter.Eventually.of_forall hle)

/-- The terms of the cutoff computation that pair the weak gradient of `u ∈ H¹(Ω)` with a bounded
weight supported in `tsupport ψ` are integrable on `Ω`. -/
private theorem integrable_matrixBilinearForm_gradient_terms
    (hBc : Continuous fun x => matrixBilinearForm (a x)) (u : W1p mu Omega 2)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (φ : 𝓓(H, ℝ)) :
    Integrable (fun x => matrixBilinearForm (a x) (ψ x • ∇ φ x + φ x • ∇ ψ x)
      (W1p.gradient u x)) (mu.restrict Omega) ∧
    Integrable (fun x => φ x * matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x))
      (mu.restrict Omega) ∧
    Integrable (fun x => φ x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x))
      (mu.restrict Omega) := by
  -- Every weight vanishes off `tsupport ψ` and is continuous.
  have hψ' := hψ.continuous
  have hφ' := φ.continuous
  have hgψ := ContDiff.continuous_gradient hψ (by simp)
  have hBn : Continuous fun x => ‖matrixBilinearForm (a x)‖ :=
    Continuous.norm (E := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) hBc
  have hcs := hasCompactSupport_of_forall_eq_zero_cutoff (a := a) hψc
  have hgu_m := Lp.aestronglyMeasurable (W1p.gradient u)
  have hT1 : Integrable (fun x => matrixBilinearForm (a x) (ψ x • ∇ φ x + φ x • ∇ ψ x)
      (W1p.gradient u x)) (mu.restrict Omega) :=
    integrable_of_norm_le_mul_memLp (Lp.memLp (W1p.gradient u)).norm
      ((Continuous.memLp_of_hasCompactSupport (μ := mu) (p := 2)
        (f := fun x => ‖matrixBilinearForm (a x)‖ * ‖ψ x • ∇ φ x + φ x • ∇ ψ x‖)
        (by fun_prop) (hcs _ fun x h1 h2 _ => by simp [h1, h2])).restrict _)
      (aestronglyMeasurable_matrixBilinearForm_apply hBc.aestronglyMeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)) hgu_m)
      (fun x => (matrixBilinearForm (a x)).le_opNorm₂ _ _)
  have hW : MemLp (fun x => ‖φ x‖ * (‖matrixBilinearForm (a x)‖ * ‖∇ ψ x‖)) 2 (mu.restrict Omega) :=
    (Continuous.memLp_of_hasCompactSupport (μ := mu) (p := 2) (by fun_prop)
      (hcs _ fun x _ h2 _ => by simp [h2])).restrict _
  have hT2 : Integrable (fun x => φ x * matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x))
      (mu.restrict Omega) :=
    integrable_of_norm_le_mul_memLp (Lp.memLp (W1p.gradient u)).norm
      hW
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (aestronglyMeasurable_matrixBilinearForm_apply hBc.aestronglyMeasurable
          (Continuous.aestronglyMeasurable (by fun_prop)) hgu_m))
      (fun x => by
        rw [norm_mul, mul_assoc]
        gcongr
        exact (matrixBilinearForm (a x)).le_opNorm₂ _ _)
  have hQ : Integrable (fun x => φ x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x))
      (mu.restrict Omega) :=
    integrable_of_norm_le_mul_memLp (Lp.memLp (W1p.gradient u)).norm
      hW
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (aestronglyMeasurable_matrixBilinearForm_apply hBc.aestronglyMeasurable hgu_m
          (Continuous.aestronglyMeasurable (by fun_prop))))
      (fun x => by
        rw [norm_mul, mul_assoc]
        gcongr
        exact ((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans_eq (by ring))
  exact ⟨hT1, hT2, hQ⟩

/-- The terms of the cutoff computation that pair `u ∈ H¹(Ω)` or the right-hand side `f` with a
weight supported in `tsupport ψ` are integrable on `Ω`. -/
private theorem integrable_value_terms
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) {f : Lp ℝ 2 (mu.restrict Omega)}
    (u : W1p mu Omega 2) {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (φ : 𝓓(H, ℝ)) :
    Integrable (fun x => W1p.value u x * (matrixBilinearForm (a x) (∇ φ x) (∇ ψ x)
      + φ x * divMatrixGradient a ψ x)) (mu.restrict Omega) ∧
    Integrable (fun x => W1p.value u x * (φ x * divMatrixGradient a ψ x))
      (mu.restrict Omega) ∧
    Integrable (fun x => ψ x * f x * φ x) (mu.restrict Omega) := by
  -- Every weight vanishes off `tsupport ψ`, and all but `div(a ∇ψ)` are continuous.
  have hBc := hK.continuous
  have hψ' := hψ.continuous
  have hφ' := φ.continuous
  have hgψ := ContDiff.continuous_gradient hψ (by simp)
  obtain ⟨C, hC⟩ := exists_norm_divMatrixGradient_le hK hψ hψc
  obtain ⟨Cφ, hCφ⟩ := hφ'.bounded_above_of_compact_support φ.hasCompactSupport
  have hcs := hasCompactSupport_of_forall_eq_zero_cutoff (a := a) hψc
  have hu_m := Lp.aestronglyMeasurable (W1p.value u)
  -- The one discontinuous weight, `φ div(a ∇ψ)`, is bounded with compact support.
  have hφD : MemLp (fun x => φ x * divMatrixGradient a ψ x) 2 (mu.restrict Omega) :=
    ((hcs _ fun x _ _ h3 => by simp [h3]).memLp_of_bound
      (hφ'.measurable.mul (measurable_divMatrixGradient hBc hψ)).aestronglyMeasurable (Cφ * C)
      (Filter.Eventually.of_forall fun x => by
        simp only [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hCφ x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hCφ x)))).restrict _
  have hT4 : Integrable (fun x => W1p.value u x * (φ x * divMatrixGradient a ψ x))
      (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u)).integrable_mul hφD
  have hT3 : Integrable (fun x => W1p.value u x * (matrixBilinearForm (a x) (∇ φ x) (∇ ψ x)
      + φ x * divMatrixGradient a ψ x)) (mu.restrict Omega) := by
    have hT3' : Integrable (fun x => W1p.value u x * matrixBilinearForm (a x) (∇ φ x) (∇ ψ x))
        (mu.restrict Omega) :=
      integrable_of_norm_le_mul_memLp (Lp.memLp (W1p.value u)).norm
        ((Continuous.memLp_of_hasCompactSupport (μ := mu) (p := 2)
          (f := fun x => ‖matrixBilinearForm (a x) (∇ φ x) (∇ ψ x)‖) (by fun_prop)
          (hcs _ fun x _ h2 _ => by simp [h2])).restrict _)
        (hu_m.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (fun x => by rw [norm_mul, mul_comm])
    exact (hT3'.add hT4).congr (.of_forall fun x => by simp only [Pi.add_apply, mul_add])
  have hP : Integrable (fun x => ψ x * f x * φ x) (mu.restrict Omega) :=
    integrable_of_norm_le_mul_memLp (Lp.memLp f).norm
      ((Continuous.memLp_of_hasCompactSupport (μ := mu) (p := 2) (f := fun x => ‖ψ x * φ x‖)
        (by fun_prop) (hcs _ fun x h1 _ _ => by simp [h1])).restrict _)
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable f)).mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (fun x => by
        simp only [norm_mul]
        exact le_of_eq (by ring))
  exact ⟨hT3, hT4, hP⟩

/-- **The localized weak equation, tested against a test function on `H`.** If `u` is a weak
solution of `-div(a ∇u) = f` in `Ω ⊆ H` and `ψ` is a smooth compactly supported cutoff with
`tsupport ψ ∩ H ⊆ Ω`, then `ψ u`, whose weak gradient is `ψ ∇u + u ∇ψ`, satisfies the weak form
of `-div(a ∇(ψ u)) = localizedForcing a ψ f u` against every test function `φ` on `H`. -/
private theorem setIntegral_matrixBilinearForm_cutoff_eq
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) (hΩH : Omega ≤ H)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ∩ H ⊆ (Omega : Set (EuclideanSpace ℝ ι))) (φ : 𝓓(H, ℝ)) :
    ∫ x in Omega, matrixBilinearForm (a x) (∇ φ x)
        (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) ∂mu
      = ∫ x in Omega, localizedForcing a ψ f u x * φ x ∂mu := by
  -- The weak equation tested against `ψ φ`.
  have hE1 := setIntegral_matrixBilinearForm_smul_add_eq hΩH hu hψ hψc hts φ
  -- Integration by parts moves the derivative off `φ` in the term `u ⟨∇φ, a ∇ψ⟩`.
  have hE2 := setIntegral_value_mul_eq_neg hK u hψ hψc hts φ
  obtain ⟨hT1, hT2, hQ⟩ :=
    integrable_matrixBilinearForm_gradient_terms (a := a) hK.continuous u hψ hψc φ
  obtain ⟨hT3, hT4, hP⟩ := integrable_value_terms hK (f := f) u hψ hψc φ
  -- Assemble: both sides are the same combination of the six integrals above.
  calc ∫ x in Omega, matrixBilinearForm (a x) (∇ φ x)
        (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) ∂mu
      = ∫ x in Omega, (matrixBilinearForm (a x) (ψ x • ∇ φ x + φ x • ∇ ψ x) (W1p.gradient u x)
          - φ x * matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)
          + W1p.value u x * (matrixBilinearForm (a x) (∇ φ x) (∇ ψ x)
            + φ x * divMatrixGradient a ψ x)
          - W1p.value u x * (φ x * divMatrixGradient a ψ x)) ∂mu := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
    _ = (∫ x in Omega, ψ x * f x * φ x ∂mu)
          - ∫ x in Omega, φ x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x) ∂mu
          - ∫ x in Omega, φ x * matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x) ∂mu
          - ∫ x in Omega, W1p.value u x * (φ x * divMatrixGradient a ψ x) ∂mu := by
        rw [integral_sub ?_ hT4, integral_add ?_ hT3, integral_sub hT1 hT2, hE1, hE2]
        · ring
        · exact hT1.sub hT2
        · exact (hT1.sub hT2).add hT3
    _ = ∫ x in Omega, (ψ x * f x * φ x
          - φ x * matrixBilinearForm (a x) (W1p.gradient u x) (∇ ψ x)
          - φ x * matrixBilinearForm (a x) (∇ ψ x) (W1p.gradient u x)
          - W1p.value u x * (φ x * divMatrixGradient a ψ x)) ∂mu := by
        rw [integral_sub ?_ hT4, integral_sub ?_ hT2, integral_sub hP hQ]
        · exact hP.sub hQ
        · exact (hP.sub hQ).sub hT2
    _ = ∫ x in Omega, localizedForcing a ψ f u x * φ x ∂mu := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [localizedForcing_def]
        ring

/-- The weak equation on `H` for an extended cutoff product, against a test function. -/
private theorem energyFormH1_ofTestFunctionₗ_eq_of_ae_eq_indicator
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) (hΩH : Omega ≤ H)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ∩ H ⊆ (Omega : Set (EuclideanSpace ℝ ι))) {w : W1p mu H 2}
    (hwg : ∀ᵐ x ∂mu.restrict H, W1p.gradient w x = (Omega : Set (EuclideanSpace ℝ ι)).indicator
      (fun y => ψ y • W1p.gradient u y + W1p.value u y • ∇ ψ y) x)
    {g : EuclideanSpace ℝ ι → ℝ}
    (hg : ∀ᵐ x ∂mu.restrict H, g x = (Omega : Set (EuclideanSpace ℝ ι)).indicator
      (localizedForcing a ψ f u) x)
    (φ : 𝓓(H, ℝ)) :
    energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ mu H 2 φ) = ∫ x in H, g x * φ x ∂mu := by
  have hΩ := Omega.isOpen.measurableSet
  -- Integrals over `H` of functions supported in `Ω ⊆ H` are integrals over `Ω`.
  have hHΩ : (H : Set (EuclideanSpace ℝ ι)) ∩ Omega = Omega :=
    inter_eq_right.2 (SetLike.coe_subset_coe.mpr hΩH)
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in H, matrixBilinearForm (a x) (W1p.gradient (W1p.ofTestFunctionₗ mu H 2 φ) x)
          (W1p.gradient w x) ∂mu
      = ∫ x in H, (Omega : Set (EuclideanSpace ℝ ι)).indicator (fun y => matrixBilinearForm (a y)
          (∇ φ y) (ψ y • W1p.gradient u y + W1p.value u y • ∇ ψ y)) x ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ, hwg] with x h1 h2
        rw [W1p.gradient_ofTestFunctionₗ, h1, h2]
        by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
        · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
        · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, map_zero]
    _ = ∫ x in Omega, localizedForcing a ψ f u x * φ x ∂mu := by
        rw [setIntegral_indicator hΩ, hHΩ]
        exact setIntegral_matrixBilinearForm_cutoff_eq hK hΩH hu hψ hψc hts φ
    _ = ∫ x in H, g x * φ x ∂mu := by
        rw [← hHΩ, ← setIntegral_indicator hΩ]
        refine integral_congr_ae ?_
        filter_upwards [hg] with x h
        rw [h]
        by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
        · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
        · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, zero_mul]

/-- **A cutoff of a weak solution with zero boundary values solves an equation on a larger
domain.** Let `a` be a coefficient field on the whole space with `‖a(x)‖ ≤ M` and `x ↦ a(x)`
Lipschitz, both measured in the operator norm of its bilinear forms. Let `Ω ⊆ H` be open, let
`u ∈ H¹(Ω)` be a weak solution of `-div(a ∇u) = f` in `Ω`, with `f ∈ L²(Ω)`, and let `ψ` be smooth
and compactly supported with `tsupport ψ ∩ H ⊆ Ω` and `ψ u ∈ H¹₀(Ω)`. Then `ψ u`, extended by
zero, lies in `H¹₀(H)` and is a weak solution of `-div(a ∇w) = g` on `H` for `g ∈ L²(H)` given
almost everywhere by

`g = ψ f - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)`, extended by zero.

The support of `ψ` may meet `∂Ω`, but only where `∂Ω` is part of `∂H`; there the hypothesis
`ψ u ∈ H¹₀(Ω)` expresses that `u` vanishes on that part of the boundary. No ellipticity and no
regularity of `∂Ω` is needed. -/
theorem exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem
    (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x)) (hΩH : Omega ≤ H)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ∩ H ⊆ (Omega : Set (EuclideanSpace ℝ ι))) {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ x ∈ Omega, |ψ x| ≤ N) (hgradN : ∀ x ∈ Omega, ‖∇ ψ x‖ ≤ N)
    (hmem : W1p.contDiffSMul ψ hψ hN hψN hgradN u ∈ w1p0Submodule mu Omega 2) :
    ∃ w : W1p0 mu H 2, ∃ g : Lp ℝ 2 (mu.restrict H),
      IsWeakSolutionDirichlet a 0 0 g w ∧
        (∀ᵐ x ∂mu.restrict H, g x = (Omega : Set (EuclideanSpace ℝ ι)).indicator
          (localizedForcing a ψ f u) x) ∧
        (∀ᵐ x ∂mu.restrict H, W1p.value (w : W1p mu H 2) x =
          (Omega : Set (EuclideanSpace ℝ ι)).indicator
            (fun y => ψ y * W1p.value u y) x) ∧
        ∀ᵐ x ∂mu.restrict H, W1p.gradient (w : W1p mu H 2) x =
          (Omega : Set (EuclideanSpace ℝ ι)).indicator
            (fun y => ψ y • W1p.gradient u y + W1p.value u y • ∇ ψ y) x := by
  have hΩ := Omega.isOpen.measurableSet
  have hsub : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ H := SetLike.coe_subset_coe.mpr hΩH
  let w : W1p0 mu H 2 := W1p0.extendByZeroL hΩH ⟨_, hmem⟩
  -- The forcing term, extended by zero.
  have hG := memLp_localizedForcing hK hψ hψc f u
  have hg : ∀ᵐ x ∂mu.restrict H,
      extendByZeroLpₗᵢ ℝ mu hΩ.nullMeasurableSet hsub (hG.toLp (localizedForcing a ψ f u)) x =
        (Omega : Set (EuclideanSpace ℝ ι)).indicator (localizedForcing a ψ f u) x := by
    have h3 := (ae_restrict_iff' hΩ).1 hG.coeFn_toLp
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ (μ := mu) hΩ.nullMeasurableSet hsub
      (hG.toLp (localizedForcing a ψ f u)), ae_restrict_of_ae h3] with x hx2 hx3
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · rw [hx2, indicator_of_mem hxΩ, indicator_of_mem hxΩ, hx3 hxΩ]
    · rw [hx2, indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
  have hwg := W1p.gradient_extendByZeroL_contDiffSMul_ae hΩH hψ hN hψN hgradN u hmem
  -- The energy form is continuous, so testing against test functions suffices.
  have hcoeff := memLp_energyIntegrand_of_continuous (mu := mu) hM hK.continuous H
  exact ⟨w, _, (isWeakSolutionDirichlet_iff_forall_testFunction hcoeff _ _).2
    (energyFormH1_ofTestFunctionₗ_eq_of_ae_eq_indicator hK hΩH hu hψ hψc hts hwg hg), hg,
    W1p.value_extendByZeroL_contDiffSMul_ae hΩH hψ hN hψN hgradN u hmem, hwg⟩

/-- **A cutoff of a weak solution solves an equation on the whole space.** Let `a` be a
coefficient field on the whole space with `‖a(x)‖ ≤ M` and `x ↦ a(x)` Lipschitz, both measured in
the operator norm of its bilinear forms. Let `u ∈ H¹(Ω)` be a weak solution of
`-div(a ∇u) = f` in `Ω`, with `f ∈ L²(Ω)` and no boundary condition, and let `ψ` be smooth and
compactly supported in `Ω`. Then `ψ u`, extended by zero, is a weak solution of
`-div(a ∇w) = g` on the whole space for `g ∈ L²(ℝⁿ)` given almost everywhere by

`g = ψ f - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)`, extended by zero.

No ellipticity and no regularity of `∂Ω` is needed. This is the case `H = ℝⁿ` of
`TauCeti.PDE.exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem`. -/
theorem exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul
    (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    ∃ w : W1p0 mu ⊤ 2, ∃ g : Lp ℝ 2
        (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))),
      IsWeakSolutionDirichlet a 0 0 g w ∧
        (∀ᵐ x ∂mu, g x = (Omega : Set (EuclideanSpace ℝ ι)).indicator
          (localizedForcing a ψ f u) x) ∧
        (∀ᵐ x ∂mu, W1p.value (w : W1p mu ⊤ 2) x =
          (Omega : Set (EuclideanSpace ℝ ι)).indicator
            (fun y => ψ y * W1p.value u y) x) ∧
        ∀ᵐ x ∂mu, W1p.gradient (w : W1p mu ⊤ 2) x =
          (Omega : Set (EuclideanSpace ℝ ι)).indicator
            (fun y => ψ y • W1p.gradient u y + W1p.value u y • ∇ ψ y) x := by
  obtain ⟨N, hN, hψN, hgradN⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  have hmem := W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (p := 2) (by norm_num)
    hψ hN (fun x _ => hψN x) (fun x _ => hgradN x) hψc hts u
  have h := exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem hM hK le_top hu hψ
    hψc (inter_subset_left.trans hts) hN _ _ hmem
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

/-- **Localizing a weak solution to the whole space.** Let `a` be a coefficient field on the
whole space with `‖a(x)‖ ≤ M` and `x ↦ a(x)` Lipschitz, both measured in the operator norm of its
bilinear forms. Let `u ∈ H¹(Ω)` be a weak solution of `-div(a ∇u) = f` in `Ω`, with
`f ∈ L²(Ω)` and no boundary condition. Near any compact `S ⊆ Ω`, `u` agrees, in value and in
gradient, with a weak solution `w ∈ H¹(ℝⁿ)` of an equation `-div(a ∇w) = g` on the whole space,
with `g ∈ L²(ℝⁿ)` and `g = f` almost everywhere on `S`.

One may take for `w` the product of `u` with a smooth cutoff equal to one near `S` and compactly
supported in `Ω`, extended by zero
(`TauCeti.PDE.exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul`). This is the device
that reduces interior regularity to regularity on the whole space. -/
theorem exists_isWeakSolutionDirichlet_top_ae_eq_on_of_isCompact
    (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {S : Set (EuclideanSpace ℝ ι)} (hS : IsCompact S)
    (hSΩ : S ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    ∃ w : W1p0 mu ⊤ 2, ∃ g : Lp ℝ 2
        (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))),
      IsWeakSolutionDirichlet a 0 0 g w ∧
        (∀ᵐ x ∂mu, x ∈ S → W1p.value (w : W1p mu ⊤ 2) x = W1p.value u x) ∧
        (∀ᵐ x ∂mu, x ∈ S → W1p.gradient (w : W1p mu ⊤ 2) x = W1p.gradient u x) ∧
        ∀ᵐ x ∂mu, x ∈ S → g x = f x := by
  -- A smooth cutoff, equal to one near `S` and compactly supported in `Ω`.
  obtain ⟨ψ, hψ, -, hψ_one, hψc, hts⟩ :=
    hS.exists_contDiff_cutoff_eventuallyEq_one Omega.isOpen hSΩ
  have hψ_S : ∀ x ∈ S, ψ x = 1 ∧ ∇ ψ x = 0 := fun x hx => by
    have hev : ψ =ᶠ[nhds x] fun _ => (1 : ℝ) := hψ_one x hx
    exact ⟨hev.eq_of_nhds, hev.gradient_eq.trans (gradient_fun_const x 1)⟩
  obtain ⟨w, g, hg, hforce, hval, hgrad⟩ :=
    exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul hM hK hu hψ hψc hts
  refine ⟨w, g, hg, ?_, ?_, ?_⟩
  · filter_upwards [hval] with x hx hxS
    rw [hx, indicator_of_mem (hSΩ hxS), (hψ_S x hxS).1, one_mul]
  · filter_upwards [hgrad] with x hx hxS
    rw [hx, indicator_of_mem (hSΩ hxS), (hψ_S x hxS).1, (hψ_S x hxS).2, one_smul, smul_zero,
      add_zero]
  · filter_upwards [hforce] with x hx hxS
    rw [hx, indicator_of_mem (hSΩ hxS), localizedForcing_eq_of_eventuallyEq_one (hψ_one x hxS)]

end LocalizedEquation

section HigherOrderExtension
variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
local notation "E" => EuclideanSpace ℝ ι

/-- **The localized equation with a given forcing in `W^{k,2}`.** Let `a` be a coefficient field on
the whole space whose bilinear form is bounded and Lipschitz, let `Ω ⊆ H`, and let the first-order
part `u` of `U ∈ W^{k+1,2}(Ω)` solve `-div(a ∇u) = F` in `Ω` with `F ∈ W^{k,2}(Ω)`. Let `ψ` be a
smooth compactly supported cutoff with `tsupport ψ ∩ H ⊆ Ω` and `ψ u ∈ H¹₀(Ω)`, and let
`q ∈ W^{k,2}(Ω)` have the value of the localized forcing
`ψ F - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)`. Then the zero extension of `ψ u` belongs to
`H¹₀(H)` and solves a Dirichlet problem on `H` whose forcing, the zero extension of `q`, lies in
`W^{k,2}(H)` with the norm of `q`. -/
theorem exists_isWeakSolutionDirichlet_value_ae_eq_indicator_and_norm_eq {H : Opens E} {M : ℝ}
    {L : ℝ≥0} (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hL : LipschitzWith L (fun x ↦ matrixBilinearForm (a x))) (hΩH : Omega ≤ H) {k : ℕ}
    {F : Wkp mu Omega 2 k} {U : Wkp mu Omega 2 (k + 1)}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (Wkp.firstOrder k U) (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ∩ H ⊆ (Omega : Set E)) {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ x ∈ Omega, |ψ x| ≤ N) (hgradN : ∀ x ∈ Omega, ‖∇ ψ x‖ ≤ N)
    (hmem : W1p.contDiffSMul ψ hψ hN hψN hgradN (Wkp.firstOrder k U) ∈
      w1p0Submodule mu Omega 2) {q : Wkp mu Omega 2 k}
    (hq : Wkp.value k q =ᵐ[mu.restrict Omega]
      localizedForcing a ψ (Wkp.value k F) (Wkp.firstOrder k U)) :
    ∃ w : W1p0 mu H 2, ∃ G : Wkp mu H 2 k, IsWeakSolutionDirichlet a 0 0 (Wkp.value k G) w ∧
      W1p.value (w : W1p mu H 2) =ᵐ[mu.restrict H]
        (Omega : Set E).indicator (fun x ↦ ψ x * W1p.value (Wkp.firstOrder k U) x) ∧
      ‖G‖ = ‖q‖ := by
  obtain ⟨w, g, hw, hg, hwv, -⟩ :=
    exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem
      hM hL hΩH hu hψ hψc hts hN hψN hgradN hmem
  have hq₀ : ∀ᵐ x ∂mu.restrict Omega, x ∉ tsupport ψ → Wkp.value k q x = 0 := by
    filter_upwards [hq] with x hx h
    rw [hx, localizedForcing_def, image_eq_zero_of_notMem_tsupport h, gradient_of_notMem_tsupport h,
      divMatrixGradient_eq_zero_of_notMem_tsupport h]
    simp
  obtain ⟨G, hG, hGn⟩ := Wkp.exists_value_ae_eq_indicator_and_norm_eq_of_isClosed hΩH
    (isClosed_tsupport ψ) (fun x hx ↦ hts ⟨hx.2, hx.1⟩) k q hq₀
  have hval : Wkp.value k G = g := by
    refine Lp.ext ?_
    filter_upwards [hG, hg, ae_restrict_of_ae ((ae_restrict_iff' Omega.isOpen.measurableSet).1 hq)]
      with x h₁ h₂ h₃
    rw [h₁, h₂]
    by_cases hx : x ∈ (Omega : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem hx, h₃ hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  exact ⟨w, G, hval ▸ hw, hwv, hGn⟩

/-- Let `u ∈ H^{k+1}(Ω)` solve `-div(a ∇u) = F` in `Ω` with `F ∈ H^k(Ω)`,
where `a` has entries of class `Cᵏ⁺¹` and its associated bilinear form is bounded and Lipschitz,
and let `Ω ⊆ H`. If `ψ` is a smooth compactly supported cutoff with
`tsupport ψ ∩ H ⊆ Ω` and `ψ u ∈ H¹₀(Ω)`, then the zero extension of `ψ u` belongs to
`H¹₀(H)`, solves a Dirichlet problem on `H` with forcing in `H^k(H)`, and agrees with
`ψ u` on `Ω`. -/
theorem exists_isWeakSolutionDirichlet_value_ae_eq_indicator {H : Opens E} {M : ℝ} {L : ℝ≥0}
    (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hL : LipschitzWith L (fun x ↦ matrixBilinearForm (a x)))
    (hΩH : Omega ≤ H) (k : ℕ) (ha : ∀ i j, ContDiff ℝ (k + 1) (fun x ↦ a x i j))
    (F : Wkp mu Omega 2 k) (U : Wkp mu Omega 2 (k + 1))
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (Wkp.firstOrder k U) (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ∩ H ⊆ (Omega : Set E)) {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ x ∈ Omega, |ψ x| ≤ N) (hgradN : ∀ x ∈ Omega, ‖∇ ψ x‖ ≤ N)
    (hmem : W1p.contDiffSMul ψ hψ hN hψN hgradN (Wkp.firstOrder k U) ∈
      w1p0Submodule mu Omega 2) :
    ∃ w : W1p0 mu H 2, ∃ G : Wkp mu H 2 k, IsWeakSolutionDirichlet a 0 0 (Wkp.value k G) w ∧
      W1p.value (w : W1p mu H 2) =ᵐ[mu.restrict H]
        (Omega : Set E).indicator (fun x ↦ ψ x * W1p.value (Wkp.firstOrder k U) x) := by
  obtain ⟨q, hq⟩ := exists_value_ae_eq_localizedForcing k ha hψ hψc F U
  obtain ⟨w, G, hw, hwv, -⟩ := exists_isWeakSolutionDirichlet_value_ae_eq_indicator_and_norm_eq hM
    hL hΩH hu hψ hψc hts hN hψN hgradN hmem hq
  exact ⟨w, G, hw, hwv⟩

end HigherOrderExtension

end TauCeti.PDE
