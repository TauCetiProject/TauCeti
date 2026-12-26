/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
import TauCeti.Analysis.PDE.EnergyForm.TestFunction
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Classical and weak divergence-form solutions

For variable coefficients, Green's identity turns an almost-everywhere equation with measurable
drift and potential into the weak equation against smooth compactly supported tests. It requires a
`C¹` representative with `C¹` conormal components. On an interior ball, `C²` solutions with `C¹`
principal coefficients admit Sobolev representatives satisfying the equation against every `H¹₀`
test. When `div(a ∇g)` is in `L²`, Green's identity itself extends to every `H¹₀` test.

A `C¹` representative of a weak solution of `-div(a ∇u) = f`, with `C¹` conormal components and
continuous `f`, satisfies this equation at every point of the open domain; in particular so does a
`C²` representative for a constant matrix `A`. No boundary condition
or symmetry of `A` is needed. For uniformly elliptic `A`, a weak solution of the homogeneous
equation has a smooth representative whose classical gradient agrees almost everywhere with its
weak gradient. This allows classical interior estimates to be applied to weak solutions of the
frozen coefficient equation.

Conversely, without any regularity of the coefficients, a `C¹` function `u` on an open set, square
integrable together with `∇u` and satisfying the classical weak equation `∫ ⟨a ∇u, ∇φ⟩ = 0` against
smooth compactly supported tests, is an `H¹` weak solution with weak gradient `∇u` as soon as `a` is
bounded (`ContDiffOn.exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero`). The square
integrability is automatic on an open set with compact closure in the domain of `u`
(`ContDiffOn.exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero_of_isCompact`), in
particular on an interior ball
(`exists_w1p_ball_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero_of_contDiffOn`).
De Giorgi–Nash–Moser estimates
apply under uniform ellipticity and the other hypotheses of the respective estimates.

The operator is the existing `TauCeti.PDE.divMatrixGradient`, with the sign convention
`-divMatrixGradient (fun _ => A) u = f`. The coordinate formula
`divMatrixGradient_eq_sum_fderiv_fderiv_apply` identifies it with the contraction of `A` against the
Hessian, including nonsymmetric matrices.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.1 (freezing coefficients) and §8.1 (weak solutions).
-/

public section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace ContDiff Matrix

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {A : Matrix ι ι ℝ} {g f : EuclideanSpace ℝ ι → ℝ}

/-- Green's identity for a `C¹` representative of a Sobolev function with `C¹` conormal
components, tested against a compactly supported smooth function. No ellipticity or boundary
condition is used. -/
theorem _root_.ContDiffOn.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hg : ContDiffOn ℝ 1 g Omega)
    (hq : ∀ i, ContDiffOn ℝ 1
      (fun x ↦ matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i) (∇ g x)) Omega)
    {u : W1p mu Omega 2}
    (hug : W1p.value u =ᵐ[mu.restrict Omega] g) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -∫ x in Omega, φ x * divMatrixGradient a g x ∂mu := by
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn u hg hug
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc
    ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient u x) ∂mu =
        ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad, gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx hφx
      rw [W1p.gradient_ofTestFunctionₗ, hφx, hx]
    _ = ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ g x) ∂mu :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [gradient_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), map_zero, zero_apply])
    _ = -∫ x, φ x * divMatrixGradient a g x ∂mu :=
      integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient hq φ
    _ = -∫ x in Omega, φ x * divMatrixGradient a g x ∂mu := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ by simp [φ.zero_on_compl hx])]

/-- If the divergence of the conormal field of `g` is in `L²`, Green's identity extends from
compactly supported smooth tests to every `H¹₀` test. -/
theorem _root_.ContDiffOn.energyFormH1_eq_neg_setIntegral_divMatrixGradient
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hg : ContDiffOn ℝ 1 g Omega)
    (hq : ∀ i, ContDiffOn ℝ 1
      (fun x ↦ matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i) (∇ g x)) Omega)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hd : MemLp (divMatrixGradient a g) 2 (mu.restrict Omega))
    {u : W1p mu Omega 2} (hug : W1p.value u =ᵐ[mu.restrict Omega] g) (w : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 u (w : W1p mu Omega 2) =
      -∫ x in Omega, W1p.value (w : W1p mu Omega 2) x * divMatrixGradient a g x ∂mu := by
  have hneg : (-hd.toLp _ : Lp ℝ 2 (mu.restrict Omega)) =ᵐ[mu.restrict Omega]
      fun x ↦ -divMatrixGradient a g x :=
    Lp.coeFn_neg_ae_eq_of_ae_eq hd.coeFn_toLp
  have hforce (ψ : EuclideanSpace ℝ ι → ℝ) :
      ∫ x in Omega, (-hd.toLp _ : Lp ℝ 2 (mu.restrict Omega)) x * ψ x ∂mu =
        -∫ x in Omega, ψ x * divMatrixGradient a g x ∂mu := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hneg] with x hx
    rw [hx, neg_mul, mul_comm]
  have h := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff (-hd.toLp _) u).2
    fun φ ↦ (hg.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient hq hug φ).trans
      (hforce φ).symm
  exact (h w).trans (hforce _)

/-- A `C¹` representative of a weak solution with `C¹` conormal components and continuous
forcing satisfies `-div(a ∇g) = f` pointwise. Only compactly supported test functions are
required in the weak formulation, and the matrix field need not be elliptic or symmetric. -/
theorem _root_.ContDiffOn.divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hg : ContDiffOn ℝ 1 g Omega)
    (hq : ∀ i, ContDiffOn ℝ 1
      (fun x ↦ matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i) (∇ g x)) Omega)
    (hf : ContinuousOn f Omega) {u : W1p mu Omega 2}
    (hug : W1p.value u =ᵐ[mu.restrict Omega] g)
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) = ∫ x in Omega, f x * φ x ∂mu) :
    ∀ x ∈ Omega, divMatrixGradient a g x = -f x := by
  have hD : ContinuousOn (divMatrixGradient a g) Omega :=
    (contDiffOn_divMatrixGradient_of_conormal (k := 0) Omega.isOpen
      (by simpa using hq)).continuousOn
  have hDl : LocallyIntegrableOn (divMatrixGradient a g) Omega mu :=
    hD.locallyIntegrableOn Omega.isOpen.measurableSet
  have hfl : LocallyIntegrableOn f Omega mu := hf.locallyIntegrableOn Omega.isOpen.measurableSet
  have hzero : ∀ᵐ x ∂mu, x ∈ Omega → divMatrixGradient a g x + f x = 0 := by
    refine Omega.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hDl.add hfl) fun φ hφ hφc hφs => ?_
    let ψ : 𝓓(Omega, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have he := hg.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient hq hug ψ
    rw [hu ψ] at he
    have hfi := ψ.integrable_smul hfl
    have hDi := ψ.integrable_smul hDl
    have hset : ∫ x in Omega, f x * ψ x ∂mu = ∫ x, ψ x * f x ∂mu := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [ψ.zero_on_compl hx])]
      simp only [mul_comm]
    rw [hset, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [ψ.zero_on_compl hx])] at he
    have hψ : (ψ : EuclideanSpace ℝ ι → ℝ) = φ := TestFunction.coe_mk
    simp only [hψ, smul_eq_mul] at hDi hfi he
    simp only [smul_eq_mul, mul_add]
    rw [integral_add hDi hfi]
    linarith
  have hae : (fun x => divMatrixGradient a g x + f x) =ᵐ[mu.restrict Omega] 0 :=
    (ae_restrict_iff' Omega.isOpen.measurableSet).2 hzero
  have hpoint := Measure.eqOn_open_of_ae_eq hae Omega.isOpen (hD.add hf) continuousOn_const
  intro x hx
  exact eq_neg_iff_add_eq_zero.mpr (hpoint hx)

/-- A `C²` representative of a weak solution with continuous forcing satisfies
`-div(A ∇g) = f` pointwise. Only compactly supported test functions are required in the weak
formulation, and the matrix need not be elliptic or symmetric. -/
theorem divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    (hg : ContDiffOn ℝ 2 g Omega) (hf : ContinuousOn f Omega) {u : W1p mu Omega 2}
    (hug : W1p.value u =ᵐ[mu.restrict Omega] g)
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 (fun _ => A) 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, f x * φ x ∂mu) :
    ∀ x ∈ Omega, divMatrixGradient (fun _ => A) g x = -f x :=
  (hg.of_le one_le_two).divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    (fun _ ↦ hg.matrixBilinearForm_gradient _) hf hug hu

/-- Every weak solution of a homogeneous, constant, uniformly elliptic equation has a smooth
classical representative. Its classical gradient is the weak gradient almost everywhere.
There is no boundary condition on the solution or regularity assumption on the boundary. -/
theorem UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero
    {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => A) 0 0 u (v : W1p volume Omega 2) = 0) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      W1p.value u =ᵐ[volume.restrict Omega] g ∧
      W1p.gradient u =ᵐ[volume.restrict Omega] ∇ g ∧
      ∀ x ∈ Omega, divMatrixGradient (fun _ => A) g x = 0 := by
  have hf : ∀ x ∈ Omega, ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧
      ∀ k, ∃ F : Wkp volume V 2 k,
        (Wkp.value k F : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict V]
          (0 : EuclideanSpace ℝ ι → ℝ) := by
    intro x hx
    refine ⟨Omega, hx, fun k => ⟨0, ?_⟩⟩
    rw [← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨g, hg, hug⟩ := UniformlyEllipticOn.exists_contDiffOn_ae_eq hlam hA (b := 0) (c := 0)
    contDiffOn_const contDiffOn_const hf
    (fun v => by simpa using hu v)
  refine ⟨g, hg, hug, W1p.gradient_ae_eq_of_contDiffOn u (hg.of_le (by simp)) hug, ?_⟩
  have hp := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    (hg.of_le (by simp)) (f := 0) continuousOn_const hug fun φ => by
      simpa using hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  simpa using hp

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}

/-- Green's identity gives the weak equation against smooth test functions for a `C¹` solution
with `C¹` conormal components of the full homogeneous divergence equation holding almost
everywhere, with essentially bounded lower-order coefficients. -/
theorem _root_.ContDiffOn.energyFormH1_ofTestFunctionₗ_eq_zero_of_divMatrixGradient_eq_lowerOrder
    (hg : ContDiffOn ℝ 1 g Omega)
    (hq : ∀ i, ContDiffOn ℝ 1
      (fun x ↦ matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i) (∇ g x)) Omega)
    (hA : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {u : W1p mu Omega 2} (hu : W1p.value u =ᵐ[mu.restrict Omega] g)
    (heq : ∀ᵐ x ∂mu.restrict Omega, divMatrixGradient a g x = ⟪b x, ∇ g x⟫_ℝ + c x * g x)
    (φ : 𝓓(Omega, ℝ)) : energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) = 0 := by
  rw [energyFormH1_eq_principal_add_setIntegral hA hb hc,
    hg.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient hq hu, neg_add_eq_zero]
  apply integral_congr_ae
  filter_upwards [heq, hu,
    W1p.gradient_ae_eq_of_contDiffOn u hg hu,
    W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ] with x hx hux hgrad hφ
  rw [hx, hux, hgrad, hφ, mul_comm]

/-- A `C²` solution with `C¹` principal coefficients and essentially bounded drift and potential
on an interior ball has a Sobolev representative satisfying the weak equation against every
`H¹₀` test. No sign or ellipticity assumption is imposed. -/
theorem exists_w1p_weak_ball {U : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c g : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {R Lam : ℝ}
    (hsub : closedBall x₀ R ⊆ U) (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U)
    (hg : ContDiffOn ℝ 2 g U)
    (hLam : 0 ≤ Lam)
    (hA : ∀ x ∈ ball x₀ R, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hb : MemLp b ⊤ (mu.restrict (ball x₀ R))) (hc : MemLp c ⊤ (mu.restrict (ball x₀ R)))
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      divMatrixGradient a g x = ⟪b x, ∇ g x⟫_ℝ + c x * g x) :
    let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
    ∃ v : W1p mu B 2, W1p.value v =ᵐ[mu.restrict B] g ∧
      (∀ w : W1p0 mu B 2, energyFormH1 a b c v (w : W1p mu B 2) = 0) ∧
      AEStronglyMeasurable a (mu.restrict B) := by
  classical
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  have hBU : (B : Set (EuclideanSpace ℝ ι)) ⊆ U := ball_subset_closedBall.trans hsub
  obtain ⟨v, hv, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := mu) (p := 2) (Omega := B) U.isOpen (hg.of_le one_le_two) (isCompact_closedBall x₀ R)
    ball_subset_closedBall hsub
  have haU : ContinuousOn a U :=
    continuousOn_iff_continuous_domRestrict.2
      (continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.1 (ha i j).continuousOn)
  have haB : AEStronglyMeasurable a (mu.restrict B) := by
    let := Matrix.instL2OpMetricSpace (m := ι) (n := ι) (𝕜 := ℝ)
    exact (haU.mono hBU).aestronglyMeasurable B.isOpen.measurableSet
  have hprincipal := memLp_energyIntegrand_of_bounds (Omega := B) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) hLam haB aestronglyMeasurable_const
    aestronglyMeasurable_const hA (by simp) (by simp)
  have hg₁ : ContDiffOn ℝ 1 (∇ g) B := (hg.mono hBU).gradient_of_isOpen B.isOpen (by norm_num)
  have hq (i : ι) : ContDiffOn ℝ 1
      (fun x ↦ matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i) (∇ g x)) B :=
    contDiffOn_matrixBilinearForm_apply (fun j k ↦ (ha j k).mono hBU) contDiffOn_const hg₁
  exact ⟨v, hv, forall_energyFormH1_eq_zero_of_forall_testFunction
    (memLp_energyIntegrand_of_memLp_top hLam haB hA hb hc)
    (ContDiffOn.energyFormH1_ofTestFunctionₗ_eq_zero_of_divMatrixGradient_eq_lowerOrder
      ((hg.mono hBU).of_le one_le_two) hq hprincipal hb hc hv heq), haB⟩

section ClassicalWeak

variable {U V : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {u : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

omit [mu.IsAddHaarMeasure] in
/-- The weak equation `∫_U ∇φ ⬝ᵥ (a G) = 0` for a vector field `G`, against test functions on `U`,
restricts to every open `V ⊆ U`: a test function on `V`, extended by zero, is a test function on
`U`. The field `G` can be a classical or a weak gradient. -/
theorem setIntegral_matrixBilinearForm_eq_zero_of_le (hVU : V ≤ U)
    (heq : ∀ φ : 𝓓(U, ℝ), ∫ x in U,
      matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (G x) ∂mu = 0)
    (φ : 𝓓(V, ℝ)) :
    ∫ x in V, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (G x) ∂mu = 0 := by
  let ψ : 𝓓(U, ℝ) := TestFunction.monoCLM ℝ φ
  have hψ : (ψ : EuclideanSpace ℝ ι → ℝ) = φ := by simp [ψ, TestFunction.monoCLM_apply, hVU]
  have hzero (x : EuclideanSpace ℝ ι) (hx : x ∉ V) : ∇ (φ : EuclideanSpace ℝ ι → ℝ) x = 0 :=
    gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
  have hh := heq ψ
  simp only [hψ] at hh
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero U.isOpen.measurableSet hVU
    (fun x hx ↦ by simp [hzero x hx.2])] at hh
  exact hh

/-- **Classical weak solutions are `H¹` weak solutions.** Let `u` be `C¹` on the open set `V`, with
`u` and its classical gradient `∇u` in `L²(V)`, and let the energy density of `a` be essentially
bounded on `V`. If `∫_V ∇φ ⬝ᵥ (a ∇u) = 0` for every test function `φ` on `V`, then `u` is
represented by `w ∈ H¹(V)` with weak gradient `∇u`, and `w` solves the weak equation against every
`H¹₀(V)` test. Nothing is assumed about `u` at the boundary of `V`, and no ellipticity or symmetry
of `a` is used. -/
theorem _root_.ContDiffOn.exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero
    (hu : ContDiffOn ℝ 1 u V) (hv : MemLp u 2 (mu.restrict V))
    (hg : MemLp (∇ u) 2 (mu.restrict V))
    (heq : ∀ φ : 𝓓(V, ℝ), ∫ x in V,
      matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ u x) ∂mu = 0)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (mu.restrict V)) :
    ∃ w : W1p mu V 2, W1p.value w =ᵐ[mu.restrict V] u ∧
      W1p.gradient w =ᵐ[mu.restrict V] ∇ u ∧
      ∀ v : W1p0 mu V 2, energyFormH1 a 0 0 w (v : W1p mu V 2) = 0 := by
  obtain ⟨w, hw, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hu hv hg
  refine ⟨w, hw, hgrad, forall_energyFormH1_eq_zero_of_forall_testFunction hcoeff fun φ ↦ ?_⟩
  rw [energyFormH1_test_eq_setIntegral, ← heq φ]
  refine integral_congr_ae ?_
  filter_upwards [hgrad] with x hx
  rw [hx]

/-- **Classical weak solutions are `H¹` weak solutions on relatively compact subdomains.** Let `u`
be `C¹` on the open set `U`, and let `V` be an open set with compact closure in `U` on which the
energy density of `a` is essentially bounded. If `∫_V ∇φ ⬝ᵥ (a ∇u) = 0` for every test function `φ`
on `V`, then `u` is represented by `w ∈ H¹(V)` with weak gradient `∇u`, and `w` solves the weak
equation against every `H¹₀(V)` test. An equation known on `U` restricts to `V` by
`TauCeti.PDE.setIntegral_matrixBilinearForm_eq_zero_of_le`. -/
theorem
    _root_.ContDiffOn.exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero_of_isCompact
    (hu : ContDiffOn ℝ 1 u U)
    (heq : ∀ φ : 𝓓(V, ℝ), ∫ x in V,
      matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (∇ u x) ∂mu = 0)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (mu.restrict V))
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U) :
    ∃ w : W1p mu V 2, W1p.value w =ᵐ[mu.restrict V] u ∧
      W1p.gradient w =ᵐ[mu.restrict V] ∇ u ∧
      ∀ v : W1p0 mu V 2, energyFormH1 a 0 0 w (v : W1p mu V 2) = 0 := by
  obtain ⟨w, hw, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := mu) (p := 2) (Omega := V) U.isOpen hu hVc subset_closure hVU
  exact (hu.mono (subset_closure.trans hVU))
    |>.exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero
      ((Lp.memLp _).ae_eq hw) ((Lp.memLp _).ae_eq hgrad) heq hcoeff

omit [mu.IsAddHaarMeasure] in
/-- The classical form `∫_U ⟨a G, ∇φ⟩ = 0` of the weak equation for a vector field `G`, for smooth
`φ` with compact support in `U`, gives its form `∫_U ∇φ ⬝ᵥ (a G) = 0` against test functions on `U`.
The field `G` can be a classical or a weak gradient. -/
theorem setIntegral_matrixBilinearForm_eq_zero_of_forall_contDiff [DecidableEq ι]
    (heq : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x in U, ⟪Matrix.toEuclideanLin (a x) (G x), ∇ φ x⟫_ℝ ∂mu = 0)
    (φ : 𝓓(U, ℝ)) :
    ∫ x in U, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (G x) ∂mu = 0 := by
  rw [← heq φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset]
  congr 1 with x
  rw [matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM, real_inner_comm,
    ← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]

/-- **Classical weak solutions are `H¹` weak solutions on balls.** Let `u` be `C¹` on the open
set `U` with `∫_U ⟨a ∇u, ∇φ⟩ = 0` for every smooth `φ` with compact support in `U`, and let `a`
be almost everywhere strongly measurable and essentially bounded on a ball `B` whose closure
lies in `U`. Then `u` is represented by `w ∈ H¹(B)` with weak gradient `∇u`, and `w` solves
the weak equation against every `H¹₀(B)` test. -/
theorem exists_w1p_ball_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero_of_contDiffOn
    [DecidableEq ι]
    {x₀ : EuclideanSpace ℝ ι} {R Lam : ℝ} (hsub : closedBall x₀ R ⊆ U) (hu : ContDiffOn ℝ 1 u U)
    (ha : AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (ha_bound : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (heq : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x in U, ⟪Matrix.toEuclideanLin (a x) (∇ u x), ∇ φ x⟫_ℝ ∂mu = 0) :
    let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
    ∃ w : W1p mu B 2, W1p.value w =ᵐ[mu.restrict B] u ∧
      W1p.gradient w =ᵐ[mu.restrict B] ∇ u ∧
      ∀ v : W1p0 mu B 2, energyFormH1 a 0 0 w (v : W1p mu B 2) = 0 := by
  intro B
  have hcl : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ closedBall x₀ R :=
    closure_ball_subset_closedBall
  have hbound : ∀ᵐ x ∂mu.restrict B, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ max Lam 0 * ‖η‖ * ‖ξ‖ := by
    filter_upwards [ha_bound] with x hx η ξ
    exact (hx η ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Lam 0) (norm_nonneg η)) (norm_nonneg ξ))
  exact hu.exists_w1p_value_gradient_ae_eq_and_forall_energyFormH1_eq_zero_of_isCompact
    (setIntegral_matrixBilinearForm_eq_zero_of_le (ball_subset_closedBall.trans hsub)
      (setIntegral_matrixBilinearForm_eq_zero_of_forall_contDiff heq))
    (memLp_energyIntegrand_of_ae_bounds (Omega := B) (b := 0) (c := 0) (beta := 0) (gamma := 0)
      (le_max_right Lam 0) ha aestronglyMeasurable_const aestronglyMeasurable_const hbound
      (by simp) (by simp))
    Metric.isCompact_closure_ball (hcl.trans hsub)

end ClassicalWeak

end TauCeti.PDE
