/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Lp
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# The Leray projection of a divergence

Let `E` be a finite-dimensional real inner product space and `1 < p < ∞`. For a matrix field
`F ∈ Lᵖ(E; E →L[ℝ] E)`, with divergence `(div F)ⱼ = ∑ₖ ∂ₖFⱼₖ` taken in the second index, the
Leray projection and the pressure operator `Π` are related by

`ℙ div F = div F + ∇(ΠF)` in distributions.

So the gradient part `(1 - ℙ) div F` of a divergence is the gradient `-∇(ΠF)`. This identity
turns a weak formulation of the Navier–Stokes or Stokes equations against solenoidal test fields,
with the nonlinearity `div (u ⊗ u)` or a force `div F`, into the equations in distributions with
the pressure `Π(u ⊗ u)` or `-ΠF`.

The field `div F` is a distribution, so `ℙ div F` is understood through the commutation of `ℙ`
with derivatives: it is `∑ₖ ∂ₖ ℙ(F eₖ)`, where `F eₖ` is the `k`-th column of `F`. Tested against
a test vector field `φ`, the identity reads

`∑ₖ ∫ ⟪∂ₖφ, ℙ(F eₖ)⟫ = ∑ₖ ∫ ⟪∂ₖφ, F eₖ⟫ + ∫ div φ · ΠF`

(`TauCeti.sum_integral_inner_lineDerivOp_lerayProjectionLp`). When `F` has a weak derivative in
`Lᵖ`, the divergence `div F` lies in `Lᵖ`, and the identity says that `ΠF` has the weak gradient
`ℙ div F - div F` (`TauCeti.HasWeakFDerivOn.hasWeakFDerivOn_pressureOperator`).

## The argument

The pressure operator commutes with weak derivatives, so for weakly differentiable `F` the
derivative `∂_v ΠF` is `Π(∂_v F)`. By the formula `⟪v, ℙu⟫ = ⟪v, u⟫ + Π(v ⊗ u)` for the Leray
projection, the claim `∂_v ΠF = ⟪v, ℙ div F - div F⟫` is therefore `Π(∂_v F) = Π(v ⊗ div F)`.
Both sides lie in `Lᵖ`, and both solve the Poisson equation `-Δq = ∂_v ∂ⱼ∂ₖFⱼₖ`, so they agree by
the uniqueness of `Lᵖ` solutions of the Poisson equation. The tested identity follows for
weakly differentiable `F` by integrating by parts, and for every `F ∈ Lᵖ` by density, since both
sides are continuous in `F`.

## Main declarations

* `TauCeti.HasWeakFDerivOn.hasWeakFDerivOn_pressureOperator`: for weakly differentiable `F`,
  `∇(ΠF) = ℙ div F - div F`.
* `TauCeti.sum_integral_inner_lineDerivOp_lerayProjectionLp`: `ℙ div F = div F + ∇(ΠF)` in
  distributions, for every `F ∈ Lᵖ`.
* `TauCeti.sum_integral_inner_lineDerivOp_lerayProjectionLp_smul_eq_zero`: the check
  `ℙ div (f · 1) = 0`; the divergence of the matrix field `f · 1` is the gradient `∇f`.

## References

* T. Tao, *254A, Notes 2: Weak solutions of the Navier–Stokes equations*, 2018, §1.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, §1.3.
-/

public section

noncomputable section

open InnerProductSpace Laplacian LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-! ### Integration by parts -/

/-- `∫ Δψ Π(F') = -∫ Δ(∂_v ψ) ΠF = ∫ tr (D(∇ ∂_v ψ) F)` when `F'` is the weak derivative of `F` in
the direction `v`. -/
private theorem integral_laplacian_mul_pressureOperator_of_hasWeakLineDerivOn (hp₁ : 1 < p)
    (hp : p ≠ ∞) {F F' : Lp (E →L[ℝ] E) p (volume : Measure E)} {v : E}
    (h : HasWeakLineDerivOn volume ⊤ F F' v) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (ψ : E → ℝ) x * pressureOperator hp₁ hp F' x =
      ∫ x, LinearMap.trace ℝ E
        (fderiv ℝ (∇ (∂_{v} ψ : 𝓓((⊤ : Opens E), ℝ))) x ∘L F x : E →L[ℝ] E) := by
  have h₁ := (h.pressureOperator hp₁ hp).integral_lineDeriv_smul_eq_neg_integral_smul
    (laplacianCLM ℝ E _ ψ)
  simp_rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_laplacianCLM,
    TestFunction.laplacianCLM_apply, smul_eq_mul, integral_laplacian_mul_pressureOperator] at h₁
  rw [integral_laplacian_mul_pressureOperator]
  linarith

/-- **Integration by parts for the divergence of a matrix field.** If `F` has weak derivatives
`F' k` in the directions `eₖ` of an orthonormal basis, then `∫ ⟪∇χ, div F⟫ = -∫ tr (D(∇χ) F)` for
every test function `χ`, where `div F = ∑ₖ F' k eₖ`. -/
private theorem integral_inner_gradient_sum_eq_neg_integral_trace (b : OrthonormalBasis ι ℝ E)
    {F : E → E →L[ℝ] E} {F' : ι → E → E →L[ℝ] E}
    (hF : ∀ k, HasWeakLineDerivOn volume ⊤ F (F' k) (b k)) (χ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, ⟪∇ (χ : E → ℝ) x, ∑ k, F' k x (b k)⟫ =
      -∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (χ : E → ℝ)) x ∘L F x : E →L[ℝ] E) := by
  -- The column `F eₖ` has weak derivative `F' k eₖ` in the direction `eₖ`.
  have hcol (k : ι) : HasWeakLineDerivOn volume ⊤ (fun x ↦ F x (b k))
      (fun x ↦ F' k x (b k)) (b k) :=
    (hF k).clm_comp (ContinuousLinearMap.apply ℝ E (b k))
  have hk (k : ι) := (hcol k).integral_inner_lineDeriv_eq_neg (TestFunction.gradientCLM χ)
  have hl (x w : E) : lineDeriv ℝ (∇ (χ : E → ℝ)) x w = fderiv ℝ (∇ (χ : E → ℝ)) x w := by
    rw [← TestFunction.gradientCLM_apply, TestFunction.lineDeriv_eq_fderiv _ le_top]
  simp only [TestFunction.gradientCLM_apply, hl] at hk
  -- `tr (D(∇χ) A) = ∑ₖ ⟪D(∇χ) eₖ, A eₖ⟫`, since the Hessian is symmetric.
  have htr (x : E) : LinearMap.trace ℝ E (fderiv ℝ (∇ (χ : E → ℝ)) x ∘L F x : E →L[ℝ] E) =
      ∑ k, ⟪fderiv ℝ (∇ (χ : E → ℝ)) x (b k), F x (b k)⟫ := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, real_inner_comm,
      TestFunction.inner_fderiv_gradient_apply, TestFunction.lineDerivOp_comm,
      ← TestFunction.inner_fderiv_gradient_apply]
  have hint (k : ι) : Integrable fun x ↦ ⟪∇ (χ : E → ℝ) x, F' k x (b k)⟫ := by
    simpa using TestFunction.integrable_inner (hcol k).locallyIntegrableOn_deriv
      (TestFunction.gradientCLM χ)
  have hint' (k : ι) : Integrable fun x ↦ ⟪fderiv ℝ (∇ (χ : E → ℝ)) x (b k), F x (b k)⟫ := by
    simpa using TestFunction.integrable_inner_fderiv (hcol k).locallyIntegrableOn
      (TestFunction.gradientCLM χ) (b k)
  simp_rw [htr, inner_sum]
  rw [integral_finsetSum _ fun k _ ↦ hint k, integral_finsetSum _ fun k _ ↦ hint' k,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k, neg_neg]

/-! ### The weak gradient of the pressure -/

/-- **The pressure of a weakly differentiable matrix field.** Let `F ∈ Lᵖ`, `1 < p < ∞`, have
weak derivatives `F' k ∈ Lᵖ` in the directions `eₖ` of an orthonormal basis, and let `g ∈ Lᵖ` be
its divergence, `g = ∑ₖ F' k eₖ`. Then `ΠF` is weakly differentiable with weak gradient
`ℙg - g`: that is, `ℙ div F = div F + ∇(ΠF)`. -/
theorem hasWeakFDerivOn_pressureOperator (hp₁ : 1 < p) (hp : p ≠ ∞)
    (b : OrthonormalBasis ι ℝ E) {F : Lp (E →L[ℝ] E) p (volume : Measure E)}
    {F' : ι → Lp (E →L[ℝ] E) p (volume : Measure E)}
    (hF : ∀ k, HasWeakLineDerivOn volume ⊤ F (F' k) (b k)) {g : Lp E p (volume : Measure E)}
    (hg : g =ᵐ[volume] fun x ↦ ∑ k, F' k x (b k)) :
    HasWeakFDerivOn volume ⊤ (pressureOperator hp₁ hp F)
      fun x ↦ innerSL ℝ ((lerayProjectionLp hp₁ hp g - g) x) := by
  refine b.toBasis.hasWeakFDerivOn_of_forall
    (((Lp.memLp _).locallyIntegrable Fact.out).locallyIntegrableOn _) fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  -- `∂ⱼ ΠF = Π(∂ⱼ F)`, and `Π(∂ⱼ F) = Π(eⱼ ⊗ g)` because both solve the same Poisson equation.
  have hpres : pressureOperator hp₁ hp (F' j) =ᵐ[volume]
      pressureOperator hp₁ hp ((rankOne ℝ (b j) : E →L[ℝ] E →L[ℝ] E).compLp g) := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · have : Subsingleton (Lp (E →L[ℝ] E) p (volume : Measure E)) :=
        (subsingleton_Lp_iff (zero_lt_one.trans hp₁).ne' hp).2 (.inl inferInstance)
      rw [Subsingleton.elim (F' j) ((rankOne ℝ (b j) : E →L[ℝ] E →L[ℝ] E).compLp g)]
    refine (ae_eq_pressureOperator_rankOne_iff hp₁ hp (b j) g Fact.out hp (Lp.memLp _)).2
      fun ψ ↦ ?_
    rw [integral_laplacian_mul_pressureOperator_of_hasWeakLineDerivOn hp₁ hp (hF j) ψ,
      ← neg_neg (∫ x, LinearMap.trace ℝ E _),
      ← integral_inner_gradient_sum_eq_neg_integral_trace b hF]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [hg] with x hx
    rw [hx, real_inner_comm]
  refine ((hF j).pressureOperator hp₁ hp).congr_ae_deriv (ae_restrict_of_ae ?_)
  have hP := congrArg (fun f : Lp ℝ p (volume : Measure E) ↦ (f : E → ℝ))
    (innerSL_compLp_lerayProjectionLp hp₁ hp (b j) g)
  filter_upwards [hpres, (innerSL ℝ (b j)).coeFn_compLp (lerayProjectionLp hp₁ hp g),
    (innerSL ℝ (b j)).coeFn_compLp g, Lp.coeFn_add ((innerSL ℝ (b j)).compLp g)
      (pressureOperator hp₁ hp ((rankOne ℝ (b j) : E →L[ℝ] E →L[ℝ] E).compLp g)),
    Lp.coeFn_sub (lerayProjectionLp hp₁ hp g) g] with x h₁ h₂ h₃ h₄ h₅
  have hx := congrFun hP x
  simp only [h₂, h₄, Pi.add_apply, h₃, innerSL_apply_apply] at hx
  rw [h₁, h₅, innerSL_apply_apply, Pi.sub_apply, inner_sub_left, real_inner_comm (b j),
    real_inner_comm (b j), hx]
  ring

/-! ### The Leray projection of a divergence -/

/-- The identity `ℙ div F = div F + ∇(ΠF)` for weakly differentiable `F`, tested against a test
vector field. -/
private theorem sum_integral_inner_lineDerivOp_lerayProjectionLp_of_hasWeakLineDerivOn
    (hp₁ : 1 < p) (hp : p ≠ ∞) (b : OrthonormalBasis ι ℝ E)
    {F : Lp (E →L[ℝ] E) p (volume : Measure E)} {F' : ι → Lp (E →L[ℝ] E) p (volume : Measure E)}
    (hF : ∀ k, HasWeakLineDerivOn volume ⊤ F (F' k) (b k)) (φ : 𝓓((⊤ : Opens E), E)) :
    ∑ k, ∫ x, ⟪(∂_{b k} φ) x,
        lerayProjectionLp hp₁ hp ((ContinuousLinearMap.apply ℝ E (b k)).compLp F) x⟫ =
      (∑ k, ∫ x, ⟪(∂_{b k} φ) x, F x (b k)⟫) +
        ∫ x, TestFunction.divergenceCLM φ x * pressureOperator hp₁ hp F x := by
  -- The column `F eₖ` has weak derivative `dₖ = F' k eₖ` in the direction `eₖ`, and the
  -- divergence of `F` is `g = ∑ₖ dₖ`.
  let d (k : ι) : Lp E p (volume : Measure E) :=
    (ContinuousLinearMap.apply ℝ E (b k)).compLp (F' k)
  let g : Lp E p (volume : Measure E) := ∑ k, d k
  have hg : g =ᵐ[volume] fun x ↦ ∑ k, F' k x (b k) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ d,
      ae_all_iff.2 fun k ↦ (ContinuousLinearMap.apply ℝ E (b k)).coeFn_compLp (F' k)]
      with x h₁ h₂
    simp only [g, h₁, Finset.sum_apply, d, h₂, ContinuousLinearMap.apply_apply]
  have hcol (k : ι) : HasWeakLineDerivOn volume ⊤
      ((ContinuousLinearMap.apply ℝ E (b k)).compLp F) (d k) (b k) :=
    (((hF k).clm_comp (ContinuousLinearMap.apply ℝ E (b k))).congr_ae
      (ae_restrict_of_ae (Filter.EventuallyEq.symm
        ((ContinuousLinearMap.apply ℝ E (b k)).coeFn_compLp F)))).congr_ae_deriv
      (ae_restrict_of_ae (Filter.EventuallyEq.symm
        ((ContinuousLinearMap.apply ℝ E (b k)).coeFn_compLp (F' k))))
  -- Integrate by parts in each term, and pair the results with `φ` through the functional `P`.
  let P := TestFunction.lpPairingCLM (innerSL ℝ) p volume φ
  have hP (f : Lp E p (volume : Measure E)) : P f = ∫ x, ⟪φ x, f x⟫ := by
    exact TestFunction.lpPairingCLM_apply _ φ f
  have h₁ (k : ι) := ((hcol k).lerayProjectionLp hp₁ hp).integral_inner_lineDeriv_eq_neg φ
  have h₂ (k : ι) := (hcol k).integral_inner_lineDeriv_eq_neg φ
  have h₃ := (hasWeakFDerivOn_pressureOperator hp₁ hp b hF
    hg).integral_divergenceCLM_smul_eq_neg_integral φ
  simp only [← TestFunction.lineDerivOp_apply, ← hP, innerSL_apply_apply, smul_eq_mul] at h₁ h₂ h₃
  have h₂' (k : ι) : ∫ x, ⟪(∂_{b k} φ) x, F x (b k)⟫ = -P (d k) := by
    rw [← h₂ k]
    refine integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.apply ℝ E (b k)).coeFn_compLp F] with x hx
    rw [hx, ContinuousLinearMap.apply_apply]
  have h₃' : ∫ x, ⟪(lerayProjectionLp hp₁ hp g - g) x, φ x⟫ =
      P (lerayProjectionLp hp₁ hp g - g) := by
    rw [hP]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  rw [Finset.sum_congr rfl fun k _ ↦ h₁ k, Finset.sum_congr rfl fun k _ ↦ h₂' k, h₃, h₃']
  simp only [Finset.sum_neg_distrib, ← map_sum, map_sub, g]
  ring

/-- **The Leray projection of a divergence**: `ℙ div F = div F + ∇(ΠF)` in distributions, for
every matrix field `F ∈ Lᵖ`, `1 < p < ∞`. Here `ℙ div F` is `∑ₖ ∂ₖ ℙ(F eₖ)` in an orthonormal
basis `eₖ`, where `F eₖ` is the `k`-th column of `F`. Tested against a test vector field `φ`, the
identity reads `∑ₖ ∫ ⟪∂ₖφ, ℙ(F eₖ)⟫ = ∑ₖ ∫ ⟪∂ₖφ, F eₖ⟫ + ∫ div φ · ΠF`. -/
theorem sum_integral_inner_lineDerivOp_lerayProjectionLp (hp₁ : 1 < p) (hp : p ≠ ∞)
    (b : OrthonormalBasis ι ℝ E) (F : Lp (E →L[ℝ] E) p (volume : Measure E))
    (φ : 𝓓((⊤ : Opens E), E)) :
    ∑ k, ∫ x, ⟪(∂_{b k} φ) x,
        lerayProjectionLp hp₁ hp ((ContinuousLinearMap.apply ℝ E (b k)).compLp F) x⟫ =
      (∑ k, ∫ x, ⟪(∂_{b k} φ) x, F x (b k)⟫) +
        ∫ x, TestFunction.divergenceCLM φ x * pressureOperator hp₁ hp F x := by
  -- Both sides are continuous in `F ∈ Lᵖ`, so it suffices that `F` is a test function.
  let P (k : ι) := TestFunction.lpPairingCLM (innerSL ℝ) p volume (∂_{b k} φ)
  let col (k : ι) := (ContinuousLinearMap.apply ℝ E (b k)).compLpL p (volume : Measure E)
  let L : Lp (E →L[ℝ] E) p (volume : Measure E) →L[ℝ] ℝ :=
    ∑ k, P k ∘L lerayProjectionLp hp₁ hp ∘L col k
  let R : Lp (E →L[ℝ] E) p (volume : Measure E) →L[ℝ] ℝ := ∑ k, P k ∘L col k +
    TestFunction.lpPairingCLM (ContinuousLinearMap.mul ℝ ℝ) p volume
      (TestFunction.divergenceCLM φ) ∘L pressureOperator hp₁ hp
  have hcol (k : ι) (G : Lp (E →L[ℝ] E) p (volume : Measure E)) :
      P k (col k G) = ∫ x, ⟪(∂_{b k} φ) x, G x (b k)⟫ := by
    refine (TestFunction.lpPairingCLM_apply _ _ _).trans (integral_congr_ae ?_)
    filter_upwards [(ContinuousLinearMap.apply ℝ E (b k)).coeFn_compLpL G] with x hx
    rw [hx, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
  have hL (G : Lp (E →L[ℝ] E) p (volume : Measure E)) : L G = ∑ k, ∫ x, ⟪(∂_{b k} φ) x,
      lerayProjectionLp hp₁ hp ((ContinuousLinearMap.apply ℝ E (b k)).compLp G) x⟫ := by
    simp only [L, sum_apply, ContinuousLinearMap.comp_apply, col,
      ContinuousLinearMap.compLpL_apply]
    exact Finset.sum_congr rfl fun k _ ↦ TestFunction.lpPairingCLM_apply _ _ _
  have hR (G : Lp (E →L[ℝ] E) p (volume : Measure E)) : R G =
      (∑ k, ∫ x, ⟪(∂_{b k} φ) x, G x (b k)⟫) +
        ∫ x, TestFunction.divergenceCLM φ x * pressureOperator hp₁ hp G x := by
    simp only [R, add_apply, sum_apply,
      ContinuousLinearMap.comp_apply, hcol, TestFunction.lpPairingCLM_apply,
      ContinuousLinearMap.mul_apply']
  suffices h : ⇑L = ⇑R by rw [← hL, ← hR, h]
  refine Continuous.ext_on (Lp.dense_hasCompactSupport_contDiff hp) L.continuous R.continuous
    fun G ⟨g, hGg, hgc, hg⟩ ↦ ?_
  -- A smooth compactly supported `G` is a test function, with weak derivatives `∂ₖ G`.
  let T : 𝓓((⊤ : Opens E), E →L[ℝ] E) := ⟨g, hg, hgc, fun _ _ ↦ Opens.mem_top _⟩
  have hT : ⇑G =ᵐ[volume] T := hGg
  have hdT (k : ι) : HasWeakLineDerivOn volume ⊤ G
      (TestFunction.ambientToLp ℝ p volume (∂_{b k} T)) (b k) := by
    refine ((hasWeakLineDerivOn_of_hasLineDerivAt
      (T.continuous.locallyIntegrable.locallyIntegrableOn _)
      ((∂_{b k} T).continuous.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_).congr_ae
      (ae_restrict_of_ae hT.symm)).congr_ae_deriv (ae_restrict_of_ae
        (Filter.EventuallyEq.symm (TestFunction.coeFn_ambientToLp _)))
    rw [TestFunction.lineDerivOp_apply]
    exact ((T.contDiff.differentiable (by simp)) x).lineDifferentiableAt.hasLineDerivAt
  rw [hL, hR]
  exact sum_integral_inner_lineDerivOp_lerayProjectionLp_of_hasWeakLineDerivOn hp₁ hp b hdT φ

/-- **The Leray projection of the divergence of `f · 1` vanishes.** The divergence of the matrix
field `f · 1`, a scalar `f ∈ Lᵖ` times the identity, is the gradient `∇f`, and `ℙ div (f · 1) = 0`:
in an orthonormal basis `eₖ`, `∑ₖ ∫ ⟪∂ₖφ, ℙ(f eₖ)⟫ = 0` for every test vector field `φ`. In
`TauCeti.sum_integral_inner_lineDerivOp_lerayProjectionLp` this is the cancellation of
`div (f · 1) = ∇f` against `∇Π(f · 1) = -∇f`. -/
theorem sum_integral_inner_lineDerivOp_lerayProjectionLp_smul_eq_zero (hp₁ : 1 < p)
    (hp : p ≠ ∞) (b : OrthonormalBasis ι ℝ E) (f : Lp ℝ p (volume : Measure E))
    (φ : 𝓓((⊤ : Opens E), E)) :
    ∑ k, ∫ x, ⟪(∂_{b k} φ) x, lerayProjectionLp hp₁ hp
      ((ContinuousLinearMap.toSpanSingleton ℝ (b k)).compLp f) x⟫ = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim _ (0 : E)]
  let F := (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ E)).compLp f
  have hF : ∀ᵐ x ∂volume, ∀ k, F x (b k) = f x • b k := by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ
      (ContinuousLinearMap.id ℝ E)).coeFn_compLp f] with x hx k
    simp [F, hx]
  have hcol (k : ι) : (ContinuousLinearMap.apply ℝ E (b k)).compLp F =
      (ContinuousLinearMap.toSpanSingleton ℝ (b k)).compLp f := by
    refine Lp.ext ?_
    filter_upwards [(ContinuousLinearMap.apply ℝ E (b k)).coeFn_compLp F,
      (ContinuousLinearMap.toSpanSingleton ℝ (b k)).coeFn_compLp f, hF] with x h₁ h₂ h₃
    rw [h₁, h₂, ContinuousLinearMap.apply_apply, h₃, ContinuousLinearMap.toSpanSingleton_apply]
  have hpresF : pressureOperator hp₁ hp F = -f := pressureOperator_smul_id hp₁ hp f
  have h := sum_integral_inner_lineDerivOp_lerayProjectionLp hp₁ hp b F φ
  simp only [hcol] at h
  rw [h, hpresF]
  -- `∑ₖ ⟪∂ₖφ, f eₖ⟫ = f div φ` cancels `div φ · Π(f · 1) = -f div φ`.
  have hdiv (x : E) : TestFunction.divergenceCLM φ x = ∑ k, ⟪(∂_{b k} φ) x, b k⟫ := by
    rw [TestFunction.divergenceCLM_apply, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, real_inner_comm, ContinuousLinearMap.coe_coe]
  have h₁ (k : ι) : ∫ x, ⟪(∂_{b k} φ) x, F x (b k)⟫ = ∫ x, f x * ⟪(∂_{b k} φ) x, b k⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx, inner_smul_right]
  have hint (k : ι) : Integrable fun x ↦ f x * ⟪(∂_{b k} φ) x, b k⟫ := by
    refine (TestFunction.integrable_inner (((Lp.memLp
      ((ContinuousLinearMap.toSpanSingleton ℝ (b k)).compLp f)).locallyIntegrable
        Fact.out).locallyIntegrableOn _) (∂_{b k} φ)).congr ?_
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (b k)).coeFn_compLp f] with x hx
    rw [hx, ContinuousLinearMap.toSpanSingleton_apply, inner_smul_right]
  have h₂ : ∫ x, TestFunction.divergenceCLM φ x * (-f : Lp ℝ p (volume : Measure E)) x =
      -∑ k, ∫ x, f x * ⟪(∂_{b k} φ) x, b k⟫ := by
    rw [← integral_finsetSum _ fun k _ ↦ hint k, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg f] with x hx
    rw [hx, Pi.neg_apply, hdiv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ h₁ k, h₂, add_neg_cancel]

end TauCeti
