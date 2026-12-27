/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The weak Laplacian on the Sobolev scale

For `u ∈ W^{2,p}(Ω)` on an open set `Ω` of a finite-dimensional real inner product space, the
weak Hessian `TauCeti.Wkp.iteratedGradient 1 u` is an `Lᵖ` field of endomorphisms, and its trace
is the Laplacian of `u` in the sense of distributions: for every test function `φ` on `Ω`,

`∫ Δφ • u = ∫ φ • tr D²u`.

Consequently the two notions of a solution of `Δu = f` coincide in `W^{2,p}(Ω)`: for locally
integrable `f`, the weak formulation `∫ Δφ • u = ∫ φ • f` for all test functions `φ` holds exactly
when `u` is a strong solution, `tr D²u = f` almost everywhere in `Ω`. This is the form in which
`Lᵖ` estimates for the second derivatives, which are stated through the Laplacian, apply to
solutions of Poisson's equation given in either formulation.

On the whole Sobolev scale, the sum of the second directional weak derivatives along an
orthonormal basis is a bounded operator `Δ : W^{k+2,p}(Ω) → W^{k,p}(Ω)`
(`TauCeti.Wkp.laplacianL`). Integrating by parts twice in each direction shows that it is the
distributional Laplacian, `∫ Δφ • u = ∫ φ • Δu` for every test function `φ` on `Ω`, and this
identity determines it; in particular it is the same sum along every orthonormal basis. On
`W^{2,p}(Ω)` it is the trace of the weak Hessian.

No boundedness or boundary regularity of `Ω` is used.

## Main declarations

* `TauCeti.Wkp.integral_laplacian_smul_value_eq`: the distributional Laplacian of a `W^{2,p}`
  function is the trace of its weak Hessian.
* `TauCeti.Wkp.integral_fderiv_fderiv_smul_value_eq_inner_iteratedGradient`: more generally,
  `∫ D²φ(v, w) • u = ∫ φ • ⟪D²u v, w⟫` for all directions `v` and `w`.
* `TauCeti.Wkp.integral_sum_smul_fderiv_fderiv_smul_value_eq_sum_mul_inner_iteratedGradient`: the
  distributional action of a constant-coefficient operator `∑ᵢⱼ Aᵢⱼ ∂_{bᵢ}∂_{bⱼ}` on a `W^{2,p}`
  function is its strong form `∑ᵢⱼ Aᵢⱼ ⟪D²u bᵢ, bⱼ⟫`.
* `TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff`: weak and strong solutions of
  `Δu = f` agree in `W^{2,p}(Ω)`.
* `TauCeti.Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq`: for a test function `φ`, regarded
  as an element of `W^{2,p}(Ω)`, the trace of the weak Hessian is `Δφ`.
* `TauCeti.Wkp.laplacianL`: the weak Laplacian as a bounded operator
  `W^{k+2,p}(Ω) → W^{k,p}(Ω)`, and `TauCeti.Wkp.laplacianL_eq_sum`: it is the sum of the second
  directional weak derivatives along any orthonormal basis.
* `TauCeti.Wkp.integral_laplacian_smul_value_eq_laplacianL`: it is the distributional Laplacian,
  and `TauCeti.Wkp.laplacianL_eq_of_forall_integral_laplacian_smul_eq`: it is the only element of
  `W^{k,p}(Ω)` that is, since elements of `W^{k,p}(Ω)` are determined by their integrals against
  test functions (`TauCeti.Wkp.ext_of_forall_integral_smul_value_eq`).
* `TauCeti.Wkp.value_laplacianL_zero_ae_eq_trace`: on `W^{2,p}(Ω)` the weak Laplacian is the trace
  of the weak Hessian.
* `TauCeti.Wkp.seminorm_laplacianL_le`: `|Δu|_{j,p} ≤ n |u|_{j+2,p}` in dimension `n`.
* `TauCeti.Wkp.smul_valueL_sub_laplacianL_ae`: the operator `c - Δ` on `W^{2,p}(Ω)` sends `u` to
  the class of `c u - tr D²u`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §9.4.
-/

public section

namespace TauCeti.Wkp

open InnerProductSpace Laplacian MeasureTheory TopologicalSpace
open scoped Distributions

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- **The distributional Laplacian of a `W^{2,p}` function is the trace of its weak Hessian**:
`∫ Δφ • u = ∫ φ • tr D²u` for every test function `φ` on `Ω`. -/
theorem integral_laplacian_smul_value_eq (u : Wkp mu Omega p 2) (φ : 𝓓(Omega, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • value 2 u x ∂mu =
      ∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (iteratedGradient 1 u x) ∂mu := by
  rw [value_succ]
  exact (hasWeakFDerivOn_value (lowerOrder 1 u)).integral_laplacian_smul_eq_integral_smul_trace
    (hasWeakFDerivOn_iteratedGradient 0 u) φ

/-- **Second weak derivatives against test functions.** For `u ∈ W^{2,p}(Ω)`, a test function `φ`
on `Ω` and directions `v` and `w`, `∫ D²φ(v, w) • u = ∫ φ • ⟪D²u v, w⟫`, where `D²u` is the weak
Hessian. Contracting with a coefficient matrix identifies the distributional action of a
constant-coefficient second-order operator on `u` with its strong form. -/
theorem integral_fderiv_fderiv_smul_value_eq_inner_iteratedGradient (u : Wkp mu Omega p 2)
    (φ : 𝓓(Omega, ℝ)) (v w : E) :
    ∫ x, fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x v w • value 2 u x ∂mu =
      ∫ x, (φ : E → ℝ) x • ⟪iteratedGradient 1 u x v, w⟫_ℝ ∂mu := by
  set g := iteratedGradient 0 (lowerOrder 1 u)
  -- `∂_w u = ⟪∇u, w⟫` and `∂_v ⟪∇u, w⟫ = ⟪D²u v, w⟫` weakly.
  have hval : HasWeakLineDerivOn mu Omega (value 1 (lowerOrder 1 u)) (fun x => ⟪g x, w⟫_ℝ) w := by
    simpa only [innerSL_apply_apply, real_inner_comm w] using
      (hasWeakFDerivOn_value (lowerOrder 1 u)).hasWeakLineDerivOn w
  have hcomp : HasWeakLineDerivOn mu Omega (fun x => ⟪g x, w⟫_ℝ)
      (fun x => ⟪iteratedGradient 1 u x v, w⟫_ℝ) v := by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm w] using
      ((hasWeakFDerivOn_iteratedGradient 0 u).clm_comp (innerSL ℝ w)).hasWeakLineDerivOn v
  -- `∂_w (∂_v φ) = ∂_v (∂_w φ)`, whose value at `x` is `D²φ(x) v w`.
  have e1 := hval.integral_lineDeriv_smul_eq_neg_integral_smul (LineDeriv.lineDerivOp v φ)
  have e2 := hcomp.integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp_rw [TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.lineDeriv_lineDerivOp_comm φ v w]
    at e1
  simp_rw [TestFunction.lineDeriv_eq_fderiv _ le_top] at e2
  rw [value_succ, ← neg_neg (∫ x, (φ : E → ℝ) x • _ ∂mu), ← e2, ← e1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← TestFunction.lineDerivCLM_lineDerivCLM_apply (𝕜 := ℝ) (k := ⊤) (l := ⊤) _ le_top le_top,
    TestFunction.coe_lineDerivCLM _ le_top,
    TestFunction.lineDerivOp_eq_lineDerivCLM ℝ]

/-- **Constant-coefficient second-order operators against test functions.** For
`u ∈ W^{2,p}(Ω)`, a test function `φ` on `Ω`, a coefficient matrix `A` and directions `bᵢ`, the
distributional action of `∑ᵢⱼ Aᵢⱼ ∂_{bᵢ}∂_{bⱼ}` on `u` is its strong form:
`∫ (∑ᵢⱼ Aᵢⱼ D²φ(bᵢ, bⱼ)) • u = ∫ φ • ∑ᵢⱼ Aᵢⱼ ⟪D²u bᵢ, bⱼ⟫`, where `D²u` is the weak Hessian. -/
theorem integral_sum_smul_fderiv_fderiv_smul_value_eq_sum_mul_inner_iteratedGradient {ι : Type*}
    [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → E) (u : Wkp mu Omega p 2) (φ : 𝓓(Omega, ℝ)) :
    ∫ x, (∑ i, ∑ j, A i j • fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x (b i) (b j)) • value 2 u x ∂mu =
      ∫ x, (φ : E → ℝ) x • ∑ i, ∑ j, A i j * ⟪iteratedGradient 1 u x (b i), b j⟫_ℝ ∂mu := by
  -- The second derivatives of `φ` are test functions, so their products with `u` are integrable.
  set φ₂ : ι → ι → 𝓓(Omega, ℝ) := fun i j =>
    TestFunction.lineDerivCLM ℝ (b i) (TestFunction.lineDerivCLM ℝ (b j) φ)
  have hφ₂ : ∀ i j x, φ₂ i j x = fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x (b i) (b j) :=
    fun i j x => TestFunction.lineDerivCLM_lineDerivCLM_apply φ le_top le_top (b i) (b j) x
  have hval : LocallyIntegrableOn (value 2 u : E → ℝ) Omega mu := locallyIntegrableOn_value 2 u
  have hH : ∀ i j, LocallyIntegrableOn
      (fun x => ⟪iteratedGradient 1 u x (b i), b j⟫_ℝ) Omega mu := fun i j => by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm (b j)] using
      (((hasWeakFDerivOn_iteratedGradient 0 u).clm_comp (innerSL ℝ (b j))).hasWeakLineDerivOn
        (b i)).locallyIntegrableOn_deriv
  -- Exchange the finite sums with the integrals on both sides.
  have hsum : ∀ (F : ι → ι → E → ℝ), (∀ i j, Integrable (F i j) mu) →
      ∫ x, ∑ i, ∑ j, A i j * F i j x ∂mu = ∑ i, ∑ j, A i j * ∫ x, F i j x ∂mu := fun F hF =>
    (integral_finsetSum (f := fun i x => ∑ j, A i j * F i j x) Finset.univ fun i _ =>
      integrable_finsetSum _ fun j _ => (hF i j).const_mul (A i j)).trans
      (Finset.sum_congr rfl fun i _ =>
        (integral_finsetSum (f := fun j x => A i j * F i j x) Finset.univ fun j _ =>
          (hF i j).const_mul (A i j)).trans
          (Finset.sum_congr rfl fun j _ => integral_const_mul _ _))
  calc ∫ x, (∑ i, ∑ j, A i j • fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x (b i) (b j)) • value 2 u x ∂mu
      = ∫ x, ∑ i, ∑ j, A i j * (φ₂ i j x * value 2 u x) ∂mu := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hφ₂, smul_eq_mul, Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ j, A i j * ∫ x, φ₂ i j x * value 2 u x ∂mu :=
        hsum _ fun i j => (φ₂ i j).integrable_smul hval
    _ = ∑ i, ∑ j, A i j * ∫ x, (φ : E → ℝ) x * ⟪iteratedGradient 1 u x (b i), b j⟫_ℝ ∂mu := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hφ₂]
        exact congrArg (A i j * ·)
          (integral_fderiv_fderiv_smul_value_eq_inner_iteratedGradient u φ (b i) (b j))
    _ = _ := by
        refine (hsum (fun i j x => (φ : E → ℝ) x * ⟪iteratedGradient 1 u x (b i), b j⟫_ℝ)
          fun i j => φ.integrable_smul (hH i j)).symm.trans
          (integral_congr_ae (ae_of_all _ fun x => ?_))
        simp only [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Weak and strong solutions of `Δu = f` agree in `W^{2,p}(Ω)`.** For `u ∈ W^{2,p}(Ω)` and `f`
locally integrable on `Ω`, `∫ Δφ • u = ∫ φ • f` holds for every test function `φ` on `Ω` if and
only if the trace of the weak Hessian of `u` is `f` almost everywhere in `Ω`. -/
theorem forall_integral_laplacian_smul_value_eq_iff (u : Wkp mu Omega p 2) {f : E → ℝ}
    (hf : LocallyIntegrableOn f Omega mu) :
    (∀ φ : 𝓓(Omega, ℝ),
        ∫ x, Δ (φ : E → ℝ) x • value 2 u x ∂mu = ∫ x, (φ : E → ℝ) x • f x ∂mu) ↔
      (fun x => LinearMap.trace ℝ E (iteratedGradient 1 u x)) =ᵐ[mu.restrict Omega] f := by
  -- The trace of the weak Hessian is locally integrable on `Ω`, as the weak Hessian is.
  have htr : LocallyIntegrableOn (fun x => LinearMap.trace ℝ E (iteratedGradient 1 u x))
      Omega mu := fun x hx => by
    obtain ⟨t, ht, hint⟩ := (hasWeakFDerivOn_iteratedGradient 0 u).locallyIntegrableOn_deriv x hx
    exact ⟨t, ht, by simpa only [IntegrableOn, Function.comp_def, traceCLM_apply] using
      (traceCLM ℝ E).integrable_comp hint⟩
  simp_rw [integral_laplacian_smul_value_eq]
  constructor
  · intro h
    have hzero := Omega.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (htr.sub hf)
      fun g hg hgc hgs => by
        set φ : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
        have hi₁ : Integrable (fun x => g x • LinearMap.trace ℝ E (iteratedGradient 1 u x)) mu := by
          simpa [φ] using φ.integrable_smul htr
        have hi₂ : Integrable (fun x => g x • f x) mu := by
          simpa [φ] using φ.integrable_smul hf
        simp only [Pi.sub_apply, smul_sub]
        rw [integral_sub hi₁ hi₂, sub_eq_zero]
        simpa [φ] using h φ
    rw [Filter.EventuallyEq, ae_restrict_iff' Omega.isOpen.measurableSet]
    filter_upwards [hzero] with x hx hxΩ
    exact sub_eq_zero.1 (hx hxΩ)
  · intro h φ
    rw [← setIntegral_smul_eq_integral_smul, ← setIntegral_smul_eq_integral_smul (w := f)]
    exact integral_congr_ae (h.mono fun x hx => congrArg ((φ : E → ℝ) x • ·) hx)

/-- **The trace of the weak Hessian of a test function is its Laplacian**: for a test function
`φ` on `Ω`, regarded as an element of `W^{2,p}(Ω)`, `tr D²φ = Δφ` almost everywhere in `Ω`. -/
theorem trace_iteratedGradient_ofTestFunctionₗ_ae_eq (φ : 𝓓(Omega, ℝ)) :
    (fun x => LinearMap.trace ℝ E
      (iteratedGradient 1 (ofTestFunctionₗ (mu := mu) (p := p) 2 φ) x : E →L[ℝ] E))
        =ᵐ[mu.restrict Omega] Δ (φ : E → ℝ) := by
  filter_upwards [iteratedGradientTestFunctionLp_apply_ae (mu := mu) p 1 φ] with x hx
  rw [iteratedGradient_ofTestFunctionₗ 1 φ, hx, iteratedGradientTestFunction_def,
    laplacian_eq_trace_iteratedGradientChain_one]

/-! ### The weak Laplacian on the Sobolev scale -/

/-- **The weak Laplacian** `Δu = ∑ᵢ ∂ᵢ∂ᵢu` as a bounded operator `W^{k+2,p}(Ω) → W^{k,p}(Ω)`, the
sum of the second directional weak derivatives along the standard orthonormal basis of `E`. It is
the distributional Laplacian (`TauCeti.Wkp.integral_laplacian_smul_value_eq_laplacianL`), which
determines it (`TauCeti.Wkp.laplacianL_eq_of_forall_integral_laplacian_smul_eq`), so the choice of
basis does not matter (`TauCeti.Wkp.laplacianL_eq_sum`). -/
noncomputable def laplacianL (k : ℕ) : Wkp mu Omega p (k + 2) →L[ℝ] Wkp mu Omega p k :=
  ∑ i, (lineDerivL (stdOrthonormalBasis ℝ E i) k).comp
    (lineDerivL (stdOrthonormalBasis ℝ E i) (k + 1))

/-- **Second-order integration by parts in one direction on the Sobolev scale**: for
`u ∈ W^{k+2,p}(Ω)` and a test function `φ` on `Ω`, `∫ ∂ᵥ∂ᵥφ • u = ∫ φ • ∂ᵥ∂ᵥu`. -/
theorem integral_fderiv_fderiv_smul_value_eq (k : ℕ) (u : Wkp mu Omega p (k + 2))
    (φ : 𝓓(Omega, ℝ)) (v : E) :
    ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y v) x v • value (k + 2) u x ∂mu =
      ∫ x, (φ : E → ℝ) x • value k (lineDerivL v k (lineDerivL v (k + 1) u)) x ∂mu := by
  have e1 := (hasWeakLineDerivOn_lineDerivL v (k + 1)
    u).integral_lineDeriv_smul_eq_neg_integral_smul (TestFunction.lineDerivCLM ℝ v φ)
  have e2 := (hasWeakLineDerivOn_lineDerivL v k
    (lineDerivL v (k + 1) u)).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [TestFunction.coe_lineDerivCLM _ le_top] at e1
  simp_rw [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv _ le_top,
    TestFunction.lineDeriv_eq_fderiv _ le_top]
    at e1 e2
  rw [e1, e2, neg_neg]

/-- The sum of the second directional weak derivatives along an orthonormal basis `b` is the
distributional Laplacian: `∫ Δφ • u = ∫ φ • ∑ᵢ ∂_{bᵢ}∂_{bᵢ}u` for `u ∈ W^{k+2,p}(Ω)`. -/
private theorem integral_laplacian_smul_value_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (u : Wkp mu Omega p (k + 2)) (φ : 𝓓(Omega, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • value (k + 2) u x ∂mu =
      ∫ x, (φ : E → ℝ) x •
        value k ((∑ i, (lineDerivL (b i) k).comp (lineDerivL (b i) (k + 1))) u) x ∂mu := by
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ (φ : E → ℝ)) := φ.contDiff.fderiv_right (by simp)
  have hΔφ : ∀ x, Δ (φ : E → ℝ) x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) := fun x ↦
    laplacian_eq_sum_fderiv_fderiv_apply b (hφ1.differentiable one_ne_zero x)
  have hint₁ : ∀ i, Integrable
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) • value (k + 2) u x) mu := by
    intro i
    have := integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hasWeakLineDerivOn_lineDerivL (b i) (k + 1) u).locallyIntegrableOn
      (TestFunction.lineDerivCLM ℝ (b i) φ) (b i)
    rw [TestFunction.coe_lineDerivCLM _ le_top] at this
    simpa only [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv _ le_top] using this
  have hint₂ : ∀ i, Integrable (fun x ↦ (φ : E → ℝ) x •
      value k (lineDerivL (b i) k (lineDerivL (b i) (k + 1) u)) x) mu := fun i ↦
    φ.integrable_smul (hasWeakLineDerivOn_lineDerivL (b i) k
      (lineDerivL (b i) (k + 1) u)).locallyIntegrableOn_deriv
  calc ∫ x, Δ (φ : E → ℝ) x • value (k + 2) u x ∂mu
      = ∑ i, ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) •
          value (k + 2) u x ∂mu := by
        simp_rw [hΔφ, Finset.sum_smul]
        exact integral_finsetSum _ fun i _ ↦ hint₁ i
    _ = ∑ i, ∫ x, (φ : E → ℝ) x •
          value k (lineDerivL (b i) k (lineDerivL (b i) (k + 1) u)) x ∂mu :=
        Finset.sum_congr rfl fun i _ ↦ integral_fderiv_fderiv_smul_value_eq k u φ (b i)
    _ = ∫ x, (φ : E → ℝ) x •
          value k ((∑ i, (lineDerivL (b i) k).comp (lineDerivL (b i) (k + 1))) u) x ∂mu := by
        rw [← integral_finsetSum _ fun i _ ↦ hint₂ i]
        refine integral_congr_ae ?_
        -- the value of the sum is the sum of the values, almost everywhere in `Ω`
        have hsum := value_finsetSum_ae k Finset.univ
          fun i ↦ (lineDerivL (b i) k).comp (lineDerivL (b i) (k + 1)) u
        rw [ae_restrict_iff' Omega.isOpen.measurableSet] at hsum
        filter_upwards [hsum] with x hx
        by_cases hxΩ : x ∈ (Omega : Set E)
        · have h := hx hxΩ
          simp only [ContinuousLinearMap.comp_apply] at h
          simp only [sum_apply, ContinuousLinearMap.comp_apply] at h ⊢
          rw [h, Finset.smul_sum]
        · simp [φ.zero_on_compl hxΩ]

/-- **The weak Laplacian along any orthonormal basis**: for every orthonormal basis `b` of `E`,
`Δu = ∑ᵢ ∂_{bᵢ}∂_{bᵢ}u` for `u ∈ W^{k+2,p}(Ω)`. In particular the definition of
`TauCeti.Wkp.laplacianL` does not depend on the choice of basis. -/
theorem laplacianL_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (k : ℕ) :
    (laplacianL k : Wkp mu Omega p (k + 2) →L[ℝ] Wkp mu Omega p k) =
      ∑ i, (lineDerivL (b i) k).comp (lineDerivL (b i) (k + 1)) := by
  ext1 u
  refine ext_of_forall_integral_smul_value_eq fun φ ↦ ?_
  rw [← integral_laplacian_smul_value_eq_sum b, laplacianL, ← integral_laplacian_smul_value_eq_sum]

/-- **The weak Laplacian is the distributional Laplacian**: for `u ∈ W^{k+2,p}(Ω)` and a test
function `φ` on `Ω`, `∫ Δφ • u = ∫ φ • Δu`. -/
theorem integral_laplacian_smul_value_eq_laplacianL (k : ℕ) (u : Wkp mu Omega p (k + 2))
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • value (k + 2) u x ∂mu =
      ∫ x, (φ : E → ℝ) x • value k (laplacianL k u) x ∂mu := by
  rw [laplacianL_eq_sum (stdOrthonormalBasis ℝ E)]
  exact integral_laplacian_smul_value_eq_sum _ k u φ

/-- **The weak Laplacian is determined by integration by parts**: an element `d ∈ W^{k,p}(Ω)` with
`∫ Δφ • u = ∫ φ • d` for every test function `φ` on `Ω` is the weak Laplacian of
`u ∈ W^{k+2,p}(Ω)`. -/
theorem laplacianL_eq_of_forall_integral_laplacian_smul_eq {k : ℕ} {u : Wkp mu Omega p (k + 2)}
    {d : Wkp mu Omega p k}
    (h : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x, Δ (φ : E → ℝ) x • value (k + 2) u x ∂mu = ∫ x, (φ : E → ℝ) x • value k d x ∂mu) :
    laplacianL k u = d :=
  ext_of_forall_integral_smul_value_eq fun φ ↦
    (integral_laplacian_smul_value_eq_laplacianL k u φ).symm.trans (h φ)

/-- **The weak Laplacian is the trace of the weak Hessian** on `W^{2,p}(Ω)`:
`Δu = tr D²u` almost everywhere in `Ω`. -/
theorem value_laplacianL_zero_ae_eq_trace (u : Wkp mu Omega p 2) :
    ⇑(value 0 (laplacianL 0 u)) =ᵐ[mu.restrict Omega]
      fun x ↦ LinearMap.trace ℝ E (iteratedGradient 1 u x) :=
  ((forall_integral_laplacian_smul_value_eq_iff u (locallyIntegrableOn_value 0 _)).1
    (integral_laplacian_smul_value_eq_laplacianL 0 u)).symm

/-- **The weak Laplacian loses two orders of differentiability in the Sobolev seminorms**: for
`u ∈ W^{k+2,p}(Ω)` and `j ≤ k`, `|Δu|_{j,p} ≤ n |u|_{j+2,p}`, where `n` is the dimension of `E`. -/
theorem seminorm_laplacianL_le {j k : ℕ} (h : j ≤ k) (u : Wkp mu Omega p (k + 2)) :
    seminorm k j h (laplacianL k u) ≤
      Module.finrank ℝ E * seminorm (k + 2) (j + 2) (Nat.add_le_add_right h 2) u := by
  rw [laplacianL, sum_apply]
  refine (Finset.le_sum_of_subadditive _ (map_zero (seminorm k j h)).le
    (map_add_le_add (seminorm k j h)) _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (seminorm (k + 2) (j + 2) (Nat.add_le_add_right h 2) u)
      fun i _ ↦ ?_).trans_eq (by simp))
  have hb := (stdOrthonormalBasis ℝ E).norm_eq_one i
  simpa only [hb, one_mul, ContinuousLinearMap.comp_apply] using
    (seminorm_lineDerivL_le (stdOrthonormalBasis ℝ E i) h _).trans
      (mul_le_mul_of_nonneg_left
        (seminorm_lineDerivL_le (stdOrthonormalBasis ℝ E i) (Nat.succ_le_succ h) u) (norm_nonneg _))

/-- The operator `c - Δ` on `W^{2,p}(Ω)` sends `u` to the class of `x ↦ c u(x) - tr D²u(x)`,
where `D²u` is the weak Hessian. -/
theorem smul_valueL_sub_laplacianL_ae (c : ℝ) (u : Wkp mu Omega p 2) :
    ((c • valueL 2 - valueL 0 ∘L laplacianL 0 : Wkp mu Omega p 2 →L[ℝ] Lp ℝ p (mu.restrict Omega))
        u : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ c * value 2 u x - LinearMap.trace ℝ E (iteratedGradient 1 u x) := by
  filter_upwards [Lp.coeFn_sub (c • valueL 2 u) (valueL 0 (laplacianL 0 u)),
    Lp.coeFn_smul c (valueL 2 u), value_laplacianL_zero_ae_eq_trace u] with x h₁ h₂ h₃
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, h₁,
    Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul]
  rw [valueL_apply, valueL_apply, h₃]

end TauCeti.Wkp
