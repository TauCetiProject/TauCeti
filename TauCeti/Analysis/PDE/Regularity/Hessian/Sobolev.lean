/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Matrix.Contraction
public import TauCeti.Topology.Algebra.Module.Trace
public import TauCeti.Analysis.PDE.Regularity.Hessian.ConstantCoefficient
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Trace

/-!
# The Calderón–Zygmund estimate for strong solutions in `W^{2,p}` of the whole space

For `1 < p < ∞`, this file proves the `W^{2,p}` estimate of the Hessian on the whole space for
constant-coefficient operators on `ℝⁿ`, and for the Laplacian on every finite-dimensional real
inner product space `V`. Here `D²u` is the highest recorded weak derivative
`TauCeti.Wkp.iteratedGradient 1 u`, the weak Hessian as an `Lᵖ` field of endomorphisms with the
operator norm, so that `⟪D²u(x) eᵢ, eⱼ⟫` is the weak second derivative `∂ᵢ∂ⱼu`.

* **Constant coefficients**
  (`TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq`). There is a constant
  `C`, depending only on `n` and `p`, such that for every matrix `A` with `λ ‖ξ‖² ≤ ξᵀ A ξ` and
  `0 < λ`, every `u ∈ W^{2,p}(ℝⁿ)` with `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f ∈ Lᵖ(ℝⁿ)` almost everywhere satisfies
  `‖D²u‖_{Lᵖ} ≤ (C / λ) ‖f‖_{Lᵖ}`.
* **The Laplacian**. There is a constant `C`, depending only on `V` and `p`, such that
  `‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}` for every `u ∈ W^{2,p}(V)` and `f ∈ Lᵖ(V)` with `Δu = f`. The
  equation `Δu = f` is taken either strongly, the trace of the weak Hessian of `u` being `f` in
  `Lᵖ` (`TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq`), or against
  test functions, `∫ Δφ • u = ∫ φ • f` for every `φ ∈ C_c^∞(V)`
  (`TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_integral_laplacian_smul_eq`); the two
  agree by `TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff`. Stating this on a general
  `V` rather than on `ℝⁿ` lets it apply on products such as `ℝ × E`, where half-spaces are
  described.

On an open set `Ω ⊆ V`, a non-divergence-form operator `u ↦ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` with
bounded measurable coefficients is a bounded operator `W^{2,p}(Ω) → Lᵖ(Ω)`
(`TauCeti.exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul`). Along the segment
`(1 - t) Δ + t L` the operators keep this form, with coefficients `(1 - t) I + t A`, `t b` and
`t c` (`TauCeti.ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply`), and `(1 - t) I + t A` is
elliptic with constant `min 1 λ` when `A` is elliptic with constant `λ`
(`TauCeti.min_one_mul_norm_sq_le_inner_smul_id_add_smul_apply`).

## The argument

For Schwartz functions the constant-coefficient estimate is
`TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv_real` and the
estimate for the Laplacian is `TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real`,
the singular integral estimates for the Hessian, and test functions are Schwartz functions. Both
sides of each estimate are continuous on `W^{2,p}`: `D²u` is a continuous projection, and
`D²u ↦ ∑ᵢⱼ Aᵢⱼ ⟪D²u eᵢ, eⱼ⟫` and `D²u ↦ tr D²u` are continuous linear functionals
(`Matrix.contraction A` and `traceCLM`) applied pointwise. For a test function `φ` the trace of
the Hessian is `Δφ` (`TauCeti.Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq`). Test functions
are dense in `W^{2,p}` of the whole space for `p < ∞`
(`TauCeti.Wkp.denseRange_ofTestFunctionₗ_top`), so the estimates hold on all of `W^{2,p}`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.9 and §9.4.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §1.3.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Laplacian Distributions SchwartzMap Topology

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Hessian of a test function `φ`, regarded as an element of `W^{2,p}(ℝⁿ)`, contracted with a
matrix `A` is `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼφ` almost everywhere. -/
private theorem contraction_compLpL_iteratedGradient_ofTestFunctionₗ_ae_eq
    (A : Matrix (Fin n) (Fin n) ℝ) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ((Matrix.contraction A).compLpL p _ (Wkp.iteratedGradient 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
      fun x => ∑ i, ∑ j, A i j • fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  filter_upwards [(Matrix.contraction A).coeFn_compLpL (Wkp.iteratedGradient 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)),
    iteratedGradientTestFunctionLp_apply_ae (mu := volume) p 1 φ] with x hx hHx
  rw [hx, Matrix.contraction_apply, Wkp.iteratedGradient_ofTestFunctionₗ 1 φ, hHx,
    iteratedGradientTestFunction_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, inner_iteratedGradientChain_one_apply]

/-- An `Lᵖ` bound on the classical Hessian of a test function `φ` bounds the weak Hessian of `φ`,
regarded as an element of `W^{2,p}(ℝⁿ)`. -/
private theorem norm_iteratedGradient_ofTestFunctionₗ_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {c : ℝ} (hc : 0 ≤ c) {L : V → ℝ} (hL : eLpNorm L p volume ≠ ∞) (φ : 𝓓((⊤ : Opens V), ℝ))
    (h : eLpNorm (iteratedFDeriv ℝ 2 (φ : V → ℝ)) p volume ≤
      ENNReal.ofReal c * eLpNorm L p volume) :
    ‖Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)‖ ≤
      c * lpNorm L p volume := by
  have hφ : ContDiff ℝ 2 (φ : V → ℝ) := φ.contDiff.of_le (by simp)
  rw [Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 1 _ hφ.contDiffOn
    (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae p φ), Opens.coe_top,
    Measure.restrict_univ]
  calc lpNorm (iteratedFDeriv ℝ (1 + 1) (φ : V → ℝ)) p volume
      ≤ (ENNReal.ofReal c * eLpNorm L p volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL) h
    _ = c * lpNorm L p volume := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, lpNorm]

/-- **The Calderón–Zygmund estimate for constant coefficients in `W^{2,p}(ℝⁿ)`.** Let `1 < p < ∞`,
in any dimension `n`. There is a constant `C`, depending only on `n` and `p`, such that for every
matrix `A` with `λ ‖ξ‖² ≤ ξᵀ A ξ` and `0 < λ`, every `u ∈ W^{2,p}(ℝⁿ)` solving
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere, with `f ∈ Lᵖ(ℝⁿ)`, satisfies

`‖D²u‖_{Lᵖ} ≤ (C / λ) ‖f‖_{Lᵖ}`,

where `D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u`, with the operator norm on
endomorphisms of `ℝⁿ`. -/
theorem exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))),
        (∀ᵐ x, ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C / lam * ‖f‖ := by
  obtain ⟨C, hC⟩ :=
    PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv_real hp hp_top
  refine ⟨C, fun {A lam} hlam hA u f hf => ?_⟩
  set T := Matrix.contraction A
  have hvol : ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  -- The equation says that `f` is the contraction of the weak Hessian with `A`.
  have hTf : T.compLpL p _ (Wkp.iteratedGradient 1 u) = f := by
    refine Lp.ext ?_
    filter_upwards [T.coeFn_compLpL (Wkp.iteratedGradient 1 u), ae_restrict_of_ae hf]
      with x hx hfx
    rw [hx, Matrix.contraction_apply, hfx]
  rw [← hTf]
  -- Both sides are continuous on `W^{2,p}(ℝⁿ)`, so it suffices to treat test functions.
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on u
    (isClosed_le ?_ ?_) fun φ => ?_
  · simp only [← Wkp.iteratedGradientL_apply]
    exact (Wkp.iteratedGradientL 1).continuous.norm
  · simp only [← Wkp.iteratedGradientL_apply]
    exact continuous_const.mul ((T.compLpL p _).continuous.comp
      (Wkp.iteratedGradientL 1).continuous).norm
  -- For a test function, the right side is the norm of `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼφ`, and the estimate is the
  -- one for Schwartz functions.
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) → ℝ, L = fun x => ∑ i, ∑ j, A i j •
    fderiv ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := ⟨_, rfl⟩
  have hae := contraction_compLpL_iteratedGradient_ofTestFunctionₗ_ae_eq (p := p) A φ
  rw [← hL] at hae
  have hLfin : eLpNorm L p volume ≠ ∞ := by
    rw [← hvol, ← eLpNorm_congr_ae hae]
    exact Lp.eLpNorm_ne_top _
  have h : eLpNorm (iteratedFDeriv ℝ 2 (φ : EuclideanSpace ℝ (Fin n) → ℝ)) p volume ≤
      ENNReal.ofReal (C / lam) * eLpNorm L p volume := by
    have hcoe : ⇑(φ.hasCompactSupport.toSchwartzMap φ.contDiff) = φ :=
      funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have := hC hlam hA (φ.hasCompactSupport.toSchwartzMap φ.contDiff)
    rwa [hcoe, ← hL] at this
  have hTH : ‖T.compLpL p _ (Wkp.iteratedGradient 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ))‖ = lpNorm L p volume := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hae, hvol]
  rw [hTH]
  exact norm_iteratedGradient_ofTestFunctionₗ_le (by positivity) hLfin φ h

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The Calderón–Zygmund estimate for strong solutions in `W^{2,p}`.** Let `1 < p < ∞`, and let
`V` be a finite-dimensional real inner product space with its volume measure. There is a constant
`C` such that every `u ∈ W^{2,p}(V)` solving `Δu = f` with `f ∈ Lᵖ(V)` strongly, in the sense that
the trace of the weak Hessian of `u` is `f` in `Lᵖ`, satisfies

`‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`,

where `D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u`, with the operator norm on
endomorphisms of `V`. -/
theorem exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (u : Wkp (volume : Measure V) ⊤ p 2)
      (f : Lp ℝ p ((volume : Measure V).restrict (⊤ : Opens V))),
      (traceCLM ℝ V).compLpL p _ (Wkp.iteratedGradient 1 u) = f →
      ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real (V := V) hp hp_top
  refine ⟨C, fun u f hf => ?_⟩
  subst hf
  set T := (traceCLM ℝ V).compLpL p ((volume : Measure V).restrict ((⊤ : Opens V) : Set V))
  -- Both sides are continuous on `W^{2,p}(V)`, so it suffices to treat test functions.
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on u
    (isClosed_le ?_ ?_) fun φ => ?_
  · simp only [← Wkp.iteratedGradientL_apply]
    exact (Wkp.iteratedGradientL 1).continuous.norm
  · simp only [← Wkp.iteratedGradientL_apply]
    exact continuous_const.mul (T.continuous.comp (Wkp.iteratedGradientL 1).continuous).norm
  -- For a test function, the right side is the norm of `Δφ`, and the estimate is the one for
  -- Schwartz functions.
  have hvol : (volume : Measure V).restrict ((⊤ : Opens V) : Set V) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hae : (T (Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)) :
      V → ℝ) =ᵐ[(volume : Measure V).restrict ((⊤ : Opens V) : Set V)] Δ (φ : V → ℝ) := by
    filter_upwards [(traceCLM ℝ V).coeFn_compLpL (Wkp.iteratedGradient 1
        (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ)),
      Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq (mu := volume) (p := p) φ] with x hx hΔ
    rw [hx, traceCLM_apply, hΔ]
  have hLfin : eLpNorm (Δ (φ : V → ℝ)) p volume ≠ ∞ := by
    rw [← hvol, ← eLpNorm_congr_ae hae]
    exact Lp.eLpNorm_ne_top _
  have h : eLpNorm (iteratedFDeriv ℝ 2 (φ : V → ℝ)) p volume ≤
      ENNReal.ofReal C * eLpNorm (Δ (φ : V → ℝ)) p volume := by
    set ψ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
    have hcoe : ⇑ψ = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have hΔ : ⇑(Δ ψ : 𝓢(V, ℝ)) = Δ (φ : V → ℝ) := funext fun x => by
      rw [SchwartzMap.laplacian_apply, hcoe]
    rw [ENNReal.ofReal_coe_nnreal, ← hΔ, ← hcoe]
    exact hC ψ
  have hTH : ‖T (Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 φ))‖ =
      lpNorm (Δ (φ : V → ℝ)) p volume := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hae, hvol]
  rw [hTH]
  exact norm_iteratedGradient_ofTestFunctionₗ_le C.coe_nonneg hLfin φ h

/-- **The Calderón–Zygmund estimate in `W^{2,p}`, against test functions.** Let `1 < p < ∞`, and
let `V` be a finite-dimensional real inner product space with its volume measure. There is a
constant `C` such that every `u ∈ W^{2,p}(V)` solving `Δu = f` with `f ∈ Lᵖ(V)`, in the sense that
`∫ Δφ • u = ∫ φ • f` for every test function `φ`, satisfies

`‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`,

where `D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u`, with the operator norm on
endomorphisms of `V`. -/
theorem exists_norm_iteratedGradient_le_mul_norm_of_integral_laplacian_smul_eq
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (u : Wkp (volume : Measure V) ⊤ p 2)
      (f : Lp ℝ p ((volume : Measure V).restrict (⊤ : Opens V))),
      (∀ φ : 𝓓((⊤ : Opens V), ℝ), ∫ x, Δ (φ : V → ℝ) x • Wkp.value 2 u x = ∫ x, φ x • f x) →
      ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq (V := V) hp
    hp_top
  refine ⟨C, fun u f hf => hC u f ?_⟩
  -- A solution against test functions is a strong solution: the trace of its weak Hessian is `f`.
  have hloc : LocallyIntegrableOn (f : V → ℝ) ⊤ volume :=
    (((Lp.memLp f).locallyIntegrable Fact.out).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])).locallyIntegrableOn _
  refine Lp.ext ?_
  filter_upwards [(traceCLM ℝ V).coeFn_compLpL (Wkp.iteratedGradient 1 u),
    (Wkp.forall_integral_laplacian_smul_value_eq_iff u hloc).1 hf] with x hx htr
  rw [hx, traceCLM_apply, htr]

/-- **A non-divergence-form operator with bounded measurable coefficients is bounded on
`W^{2,p}`.** Let `A`, `b` and `c` be almost everywhere strongly measurable on `Ω`, with
`‖A x‖ ≤ Λ`, `‖b x‖ ≤ β` and `|c x| ≤ γ` almost everywhere. Then
`u ↦ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` is a continuous linear map `W^{2,p}(Ω) → Lᵖ(Ω)`. -/
theorem exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul {μ : Measure V}
    [μ.IsAddHaarMeasure] {Omega : Opens V} {A : V → V →L[ℝ] V} {b : V → V} {c : V → ℝ}
    {Λ β γ : ℝ} (hA : AEStronglyMeasurable A (μ.restrict Omega))
    (hAΛ : ∀ᵐ x ∂μ.restrict Omega, ‖A x‖ ≤ Λ) (hb : AEStronglyMeasurable b (μ.restrict Omega))
    (hbβ : ∀ᵐ x ∂μ.restrict Omega, ‖b x‖ ≤ β) (hc : AEStronglyMeasurable c (μ.restrict Omega))
    (hcγ : ∀ᵐ x ∂μ.restrict Omega, |c x| ≤ γ) :
    ∃ T : Wkp μ Omega p 2 →L[ℝ] Lp ℝ p (μ.restrict Omega),
      ∀ u, ∀ᵐ x ∂μ.restrict Omega,
        T u x = traceCLM ℝ V (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x := by
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_traceCLM_comp (p := p) hA hAΛ
  -- The lower-order terms are pointwise pairings with the `L^∞` classes of `b` and `c`.
  have hb' := memLp_top_of_bound hb β hbβ
  have hc' := memLp_top_of_bound hc γ (hcγ.mono fun x hx => by rwa [Real.norm_eq_abs])
  set B := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).holderL (μ.restrict Omega) ∞ p p (hb'.toLp b)
  set M := (ContinuousLinearMap.mul ℝ ℝ).holderL (μ.restrict Omega) ∞ p p (hc'.toLp c)
  refine ⟨T₁.comp (Wkp.iteratedGradientL 1) +
    B.comp ((Wkp.iteratedGradientL 0).comp (Wkp.lowerOrderL 1)) + M.comp (Wkp.valueL 2),
    fun u => ?_⟩
  filter_upwards [Lp.coeFn_add (T₁ (Wkp.iteratedGradientL 1 u) +
      B (Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 u))) (M (Wkp.valueL 2 u)),
    Lp.coeFn_add (T₁ (Wkp.iteratedGradientL 1 u))
      (B (Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 u))),
    hT₁ (Wkp.iteratedGradientL 1 u),
    (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).coeFn_holder (r := p) (hb'.toLp b)
      (Wkp.iteratedGradientL 0 (Wkp.lowerOrderL 1 u)),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p) (hc'.toLp c) (Wkp.valueL 2 u),
    hb'.coeFn_toLp, hc'.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
  simp only [add_apply, ContinuousLinearMap.comp_apply, B, M,
    ContinuousLinearMap.holderL_apply_apply, Wkp.iteratedGradientL_apply 1 u,
    Wkp.lowerOrderL_apply 1 u, Wkp.iteratedGradientL_apply 0 (Wkp.lowerOrder 1 u),
    Wkp.valueL_apply 2 u] at h1 h2 h3 h4 h5 ⊢
  simp only [h1, Pi.add_apply, h2, h3, h4, h5, h6, h7, ContinuousLinearMap.mul_apply']
  rw [innerSL_apply_apply]

/-- **The segment from the Laplacian to a non-divergence-form operator.** If `T₀` and `T₁` realize
`u ↦ tr D²u` and `u ↦ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` on `W^{2,p}(Ω)`, then `(1 - t) T₀ + t T₁`
realizes the operator of the same form with coefficients `(1 - t) I + t A`, `t b` and `t c`. This
is the family along which the method of continuity deforms the Laplacian into the operator. -/
theorem ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply {μ : Measure V}
    [μ.IsAddHaarMeasure] {Omega : Opens V}
    {A : V → V →L[ℝ] V} {b : V → V} {c : V → ℝ}
    {T₀ T₁ : Wkp μ Omega p 2 →L[ℝ] Lp ℝ p (μ.restrict Omega)}
    (hT₀ : ∀ u, ∀ᵐ x ∂μ.restrict Omega,
      T₀ u x = LinearMap.trace ℝ V (Wkp.iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂μ.restrict Omega,
      T₁ u x = traceCLM ℝ V (A x ∘L Wkp.iteratedGradient 1 u x) +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x)
    (t : ℝ) (u : Wkp μ Omega p 2) :
    ∀ᵐ x ∂μ.restrict Omega,
      traceCLM ℝ V (((1 - t) • ContinuousLinearMap.id ℝ V + t • A x) ∘L
          Wkp.iteratedGradient 1 u x) +
        ⟪t • b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + t * c x * Wkp.value 2 u x =
      AffineMap.lineMap T₀ T₁ t u x := by
  rw [AffineMap.lineMap_apply_module]
  filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_add ((1 - t) • T₀ u) (t • T₁ u),
    Lp.coeFn_smul (1 - t) (T₀ u), Lp.coeFn_smul t (T₁ u)] with x h₀ h₁ hadd hs₀ hs₁
  simp only [add_apply, smul_apply, hadd, Pi.add_apply, hs₀, hs₁, Pi.smul_apply, h₀, h₁,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
    map_add, map_smul, traceCLM_apply, smul_eq_mul, real_inner_smul_left]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **Ellipticity along the segment from the Laplacian.** If `a` is elliptic with constant `λ`,
`λ ‖ξ‖² ≤ ⟪a ξ, ξ⟫`, then for `t ∈ [0, 1]` the coefficient `(1 - t) I + t a` of
`TauCeti.ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply` is elliptic with constant
`min 1 λ`. -/
theorem min_one_mul_norm_sq_le_inner_smul_id_add_smul_apply {a : V →L[ℝ] V} {lam t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a ξ, ξ⟫_ℝ) (ξ : V) :
    min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪((1 - t) • ContinuousLinearMap.id ℝ V + t • a) ξ, ξ⟫_ℝ := by
  have hm₁ : min 1 lam * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  have hm₂ : min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪a ξ, ξ⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h ξ)
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [mul_le_mul_of_nonneg_left hm₁ (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hm₂ ht.1]

end InnerProductSpace

end TauCeti
