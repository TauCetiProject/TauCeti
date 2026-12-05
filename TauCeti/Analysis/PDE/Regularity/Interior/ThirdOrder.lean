/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.HigherOrder
public import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# The interior `H³` estimate

Let `a` be uniformly elliptic on `B = B(x₀, 8 r)` with constants `λ ≤ Λ`, with entries of class
`C¹` there, `x ↦ a(x)` `K`-Lipschitz and every directional derivative `∂ᵥa` `K' ‖v‖`-Lipschitz on
`B`, in the operator norm of the attached bilinear forms; let the drift `b` and the mass `c` be
Lipschitz on `B`, with constants `β'` and `γ'`, and bounded there by `β` and `γ`. Let `u ∈ H¹(Ω)`,
`Ω ⊇ B`, be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`,

with no boundary condition, where `f ∈ L²(Ω)` agrees on `B` with some `f₁ ∈ H¹(B)`. This file
proves the **interior `H³` estimate** (in the `TauCeti.PDE` namespace,
`UniformlyEllipticOn.exists_value_ae_eq_and_norm_iteratedGradient_two_le_ball`): `u` lies in
`H³(B(x₀, r))`, with

`‖D³u‖_{L²(B(x₀, r))} ≤ C (‖∇f₁‖ / λ + ‖f‖ / (λ r) + ‖u‖ / r³)`,

the norms on the right being those of `L²(B)`, where `C` depends only on the dimension and on a
bound `M` for the dimensionless coefficient parameters

`Λ / λ`, `r β / λ`, `r K / λ`, `r² γ / λ`, `r² K' / λ`, `r² β' / λ`, `r³ γ' / λ`.

This is the case `k = 1` of the higher interior estimate of Evans (§6.3.1, Theorem 2) and
Gilbarg–Trudinger (Theorem 8.10), with the constant in the scaled form in which it does not depend
on the coefficients beyond these parameters. The qualitative estimate
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL_of_wkp_top` is
obtained from the closed graph theorem, and its constant depends on the coefficients themselves.

## The argument

* **The second derivatives of `u`.** The interior `H²` estimate on a set at positive distance from
  the boundary (in the `TauCeti.PDE.UniformlyEllipticOn` namespace,
  `exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_of_thickening`, and
  `TauCeti.PDE.exists_toReal_eLpNorm_gradient_le_of_thickening`) bounds the second derivatives
  and the gradient of `u` on `V = B(x₀, 6 r)` by `‖f‖` and `‖u‖` on `B`.
* **The differentiated equation.** Along every direction `e`, the derivative `d = ∂ₑu` lies in
  `H¹(V)` and satisfies `∫ ∇φᵀ a ∇d = -∫ (f - ⟪b, ∇u⟫ - c u) ∂ₑφ - ∫ ∇φᵀ (∂ₑa) ∇u` for every test
  function `φ` on `V` (in the `TauCeti.PDE.UniformlyEllipticOn` namespace,
  `exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub_of_contDiffOn`).
  The Leibniz rule with Lipschitz factors (`TauCeti.HasWeakLineDerivOn.locallyLipschitzOn_smul`)
  moves both derivatives on the right off the test function: the right-hand side is integration
  against `∂ₑ(f - ⟪b, ∇u⟫ - c u) + ∑ᵢⱼ ∂ᵢ((∂ₑaⁱʲ) ∂ⱼu)`, a function in `L²(V)` whose norm is
  bounded by `‖∇f₁‖` and the coefficient parameters times the norms of `u`, `∇u` and `D²u` on `V`.
* **The second derivatives of `d`.** The interior `H²` estimate on balls for the principal
  equation (in the `TauCeti.PDE.UniformlyEllipticOn` namespace,
  `exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_ball`), applied to `d` on `B(x₀, r)`
  with `B(x₀, 4 r) ⊆ V`, bounds the second derivatives of `d`.
* **Assembly.** The derivatives `∂ₗu` along an orthonormal basis lie in `H²(B(x₀, r))`, so `u`
  lies in `H³(B(x₀, r))`
  (`TauCeti.Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn`), and its third
  derivative is bounded by those of the `∂ₗu`
  (`TauCeti.Wkp.norm_iteratedGradient_succ_le_sum_norm_iteratedGradient_lineDerivL`).

The dimensionless parameters make every term scale like `‖∇f₁‖ / λ`, `‖f‖ / (λ r)` or `‖u‖ / r³`.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.10.
-/

public section

noncomputable section

open LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Gradient InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

local notation "E" => EuclideanSpace ℝ ι
local notation "eb" => EuclideanSpace.basisFun ι ℝ

/-! ### Square-integrable products -/

omit [mu.IsAddHaarMeasure] in
/-- The line derivative of a function Lipschitz on an open set `V` is a.e.-strongly measurable on
`V`. -/
private theorem aestronglyMeasurable_lineDeriv_of_lipschitzOnWith {V : Set E} (hV : IsOpen V)
    {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ V) (v : E) :
    AEStronglyMeasurable (fun x => lineDeriv ℝ ψ x v) (mu.restrict V) := by
  obtain ⟨g, hg, hgψ⟩ := hψ.extend_real
  refine (aestronglyMeasurable_lineDeriv (𝕜 := ℝ) (v := v) hg.continuous mu).restrict.congr ?_
  filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
  have hnear : g =ᶠ[nhds x] ψ :=
    Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy => (hgψ hy).symm
  exact hnear.lineDeriv_eq

omit [Fintype ι] [mu.IsAddHaarMeasure] in
/-- A function bounded by `B` on `V`, times a square integrable function on `V`, is the
representative of an element of `L²(V)` of norm at most `B` times that of the second factor. -/
private theorem exists_lp_eq_mul_le {V : Set E} (hV : MeasurableSet V) {β h : E → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hβ : AEStronglyMeasurable β (mu.restrict V)) (hB : ∀ x ∈ V, |β x| ≤ B)
    (hh : MemLp h 2 (mu.restrict V)) :
    ∃ P : Lp ℝ 2 (mu.restrict V), ⇑P =ᵐ[mu.restrict V] (fun x => β x * h x) ∧
      ‖P‖ ≤ B * (eLpNorm h 2 (mu.restrict V)).toReal := by
  have hle : ∀ᵐ x ∂mu.restrict V, ‖β x * h x‖ ≤ B * ‖h x‖ := by
    filter_upwards [ae_restrict_mem hV] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
  have hm : MemLp (fun x => β x * h x) 2 (mu.restrict V) :=
    hh.of_le_mul (hβ.mul hh.aestronglyMeasurable) hle
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable hle 2)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0]

/-- A coordinate `⟪g, y⟫` of a square integrable field `g` is square integrable, with `L²` norm at
most `‖y‖` times that of `g`. -/
private theorem memLp_inner_const_and_toReal_eLpNorm_le {ν : Measure E} {g : E → E}
    (hg : MemLp g 2 ν) (y : E) :
    MemLp (fun x => ⟪g x, y⟫_ℝ) 2 ν ∧
      (eLpNorm (fun x => ⟪g x, y⟫_ℝ) 2 ν).toReal ≤ ‖y‖ * (eLpNorm g 2 ν).toReal := by
  have hle : ∀ x, ‖⟪g x, y⟫_ℝ‖ ≤ ‖y‖ * ‖g x‖ := fun x => by
    rw [mul_comm]; exact norm_inner_le_norm _ _
  refine ⟨hg.inner_const y, ?_⟩
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hg.inner_const y).aestronglyMeasurable
      (.of_forall hle) 2)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

omit [Fintype ι] in
/-- The representative of a finite sum in `L²` is the sum of the given representatives. -/
private theorem coeFn_sum_ae_eq {ν : Measure E} {κ : Type*} [Fintype κ] {Q : κ → Lp ℝ 2 ν}
    {q : κ → E → ℝ} (h : ∀ k, ⇑(Q k) =ᵐ[ν] q k) :
    ⇑(∑ k, Q k) =ᵐ[ν] fun x => ∑ k, q k x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ Q, ae_all_iff.2 h] with x h₁ h₂
  rw [h₁, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => h₂ k

/-! ### The differentiated equation -/

/-- The coordinate `⟪b, eⱼ⟫` of a `K`-Lipschitz field is `K`-Lipschitz. -/
private theorem lipschitzOnWith_inner_basisFun {V : Set E} {b : E → E} {K : ℝ≥0}
    (hb : LipschitzOnWith K b V) (j : ι) :
    LipschitzOnWith K (fun x => ⟪b x, eb j⟫_ℝ) V := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  simpa [dist_eq_norm] using hb.dist_le_mul x hx y hy

/-- **The derivative of the forcing of the principal equation.** On an open set `V`, let `f` have
the weak derivative `Df` in the direction `e`, let `w` have the weak derivative `⟪g, e⟫`, and let
each coordinate `⟪g, eⱼ⟫` have a weak derivative `Gⱼ` in the direction `e`. For a Lipschitz drift
`b` and a Lipschitz mass `c`, the function `f - ⟪b, g⟫ - c w` then has the weak derivative

`Df - ∑ⱼ (⟪b, eⱼ⟫ Gⱼ + ∂ₑ⟪b, eⱼ⟫ ⟪g, eⱼ⟫) - (c ⟪g, e⟫ + (∂ₑc) w)`

in the direction `e`. For `g = ∇u` and `w = u` this is the derivative of `f - ⟪b, ∇u⟫ - c u`. -/
private theorem hasWeakLineDerivOn_sub_inner_sub_mul {V : Opens E} {f Df w : E → ℝ}
    {b g : E → E} {c : E → ℝ} {β' γ' : ℝ≥0} (hb : LipschitzOnWith β' b V)
    (hc : LipschitzOnWith γ' c V) {e : E} (hf : HasWeakLineDerivOn mu V f Df e)
    (hw : HasWeakLineDerivOn mu V w (fun x => ⟪g x, e⟫_ℝ) e) {G : ι → E → ℝ}
    (hG : ∀ j, HasWeakLineDerivOn mu V (fun x => ⟪g x, eb j⟫_ℝ) (G j) e) :
    HasWeakLineDerivOn mu V (fun x => f x - ⟪b x, g x⟫_ℝ - c x * w x)
      (fun x => Df x - ∑ j, (⟪b x, eb j⟫_ℝ * G j x +
          lineDeriv ℝ (fun y => ⟪b y, eb j⟫_ℝ) x e * ⟪g x, eb j⟫_ℝ) -
        (c x * ⟪g x, e⟫_ℝ + lineDeriv ℝ c x e * w x)) e := by
  -- Expand `⟪b, g⟫ = ∑ⱼ ⟪b, eⱼ⟫ ⟪g, eⱼ⟫` and apply the Leibniz rule to each term.
  have hbg : (fun x => ⟪b x, g x⟫_ℝ) = fun x => ∑ j, ⟪b x, eb j⟫_ℝ * ⟪g x, eb j⟫_ℝ := by
    ext x
    rw [← (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner (b x) (g x)]
    simp only [real_inner_comm (g x)]
  have hsum := HasWeakLineDerivOn.sum (μ := mu) (Ω := V) (v := e) Finset.univ fun j _ =>
    (hG j).locallyLipschitzOn_smul
      fun _ _ => ⟨_, _, self_mem_nhdsWithin, lipschitzOnWith_inner_basisFun hb j⟩
  have hcw := hw.locallyLipschitzOn_smul fun _ _ => ⟨_, _, self_mem_nhdsWithin, hc⟩
  simp only [smul_eq_mul] at hsum hcw
  rw [← hbg] at hsum
  convert (hf.sub hsum).sub hcw using 1

/-- The row `∑ⱼ βᵢⱼ ⟪g, eⱼ⟫` of a locally Lipschitz matrix field applied to `g` has the weak
derivative `∑ⱼ (βᵢⱼ Gⱼᵢ + ∂ᵢβᵢⱼ ⟪g, eⱼ⟫)` along `eᵢ`, when each coordinate `⟪g, eⱼ⟫` has the weak
derivative `Gⱼᵢ` along `eᵢ`. -/
private theorem hasWeakLineDerivOn_sum_mul_inner {V : Opens E}
    {β : ι → ι → E → ℝ} (hβ : ∀ i j, LocallyLipschitzOn (V : Set E) (β i j)) {g : E → E}
    {G : ι → ι → E → ℝ}
    (hG : ∀ i j, HasWeakLineDerivOn mu V (fun x => ⟪g x, eb j⟫_ℝ) (G j i) (eb i)) (i : ι) :
    HasWeakLineDerivOn mu V (fun x => ∑ j, β i j x * ⟪g x, eb j⟫_ℝ)
      (fun x => ∑ j, (β i j x * G j i x + lineDeriv ℝ (β i j) x (eb i) * ⟪g x, eb j⟫_ℝ))
      (eb i) := by
  have := HasWeakLineDerivOn.sum (μ := mu) (Ω := V) (v := eb i) Finset.univ fun j _ =>
    (hG i j).locallyLipschitzOn_smul (hβ i j)
  simpa only [smul_eq_mul] using this

/-- **The divergence of a Lipschitz matrix field applied to a gradient.** On an open set `V`, let
`β` be a matrix of locally Lipschitz functions and let each coordinate `⟪g, eⱼ⟫` of `g` have the
weak derivative `Gⱼᵢ` in the direction `eᵢ`. Then for every test function `φ` on `V`,

`∫_V ∇φᵀ β g = -∫_V (∑ᵢⱼ (βᵢⱼ Gⱼᵢ + ∂ᵢβᵢⱼ ⟪g, eⱼ⟫)) φ`:

the divergence of the field `β g` is the function `∑ᵢⱼ ∂ᵢ(βᵢⱼ ⟪g, eⱼ⟫)`. -/
private theorem setIntegral_matrixBilinearForm_gradient_eq_neg {V : Opens E}
    {β : ι → ι → E → ℝ} (hβ : ∀ i j, LocallyLipschitzOn (V : Set E) (β i j)) {g : E → E}
    {G : ι → ι → E → ℝ}
    (hG : ∀ i j, HasWeakLineDerivOn mu V (fun x => ⟪g x, eb j⟫_ℝ) (G j i) (eb i))
    (φ : 𝓓(V, ℝ)) :
    ∫ x in V, matrixBilinearForm (Matrix.of fun i j => β i j x) (∇ (φ : E → ℝ) x) (g x) ∂mu =
      -∫ x in V, (∑ i, ∑ j, (β i j x * G j i x +
        lineDeriv ℝ (β i j) x (eb i) * ⟪g x, eb j⟫_ℝ)) * φ x ∂mu := by
  have hh := hasWeakLineDerivOn_sum_mul_inner hβ hG
  -- Pointwise, `∇φᵀ β g = ∑ᵢ (∂ᵢφ) hᵢ`.
  have hpt : ∀ x, matrixBilinearForm (Matrix.of fun i j => β i j x) (∇ (φ : E → ℝ) x) (g x) =
      ∑ i, lineDeriv ℝ (φ : E → ℝ) x (eb i) • ∑ j, β i j x * ⟪g x, eb j⟫_ℝ := fun x => by
    have hφ : ∀ i, (∇ (φ : E → ℝ) x) i = lineDeriv ℝ (φ : E → ℝ) x (eb i) := fun i => by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        ← EuclideanSpace.inner_basisFun_real, gradient, InnerProductSpace.toDual_symm_apply]
    rw [matrixBilinearForm_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφ, EuclideanSpace.inner_basisFun_real, Matrix.of_apply]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => (integrable_lineDeriv_smul_of_locallyIntegrableOn
    (hh i).locallyIntegrableOn φ (eb i)).integrableOn]
  have hS : ∀ x, (∑ i, ∑ j, (β i j x * G j i x +
      lineDeriv ℝ (β i j) x (eb i) * ⟪g x, eb j⟫_ℝ)) * φ x = ∑ i, (∑ j, (β i j x * G j i x +
      lineDeriv ℝ (β i j) x (eb i) * ⟪g x, eb j⟫_ℝ)) * φ x := fun x => Finset.sum_mul _ _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall hS)]
  rw [integral_finsetSum _ fun i _ => ?_, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      (hh i).integral_lineDeriv_smul_eq_neg_integral_smul, ← setIntegral_smul_eq_integral_smul]
    simp only [smul_eq_mul, mul_comm (φ _)]
  · have h := (φ.integrable_smul (hh i).locallyIntegrableOn_deriv).integrableOn (s := V)
    simp only [smul_eq_mul, mul_comm (φ _)] at h
    exact h

omit [mu.IsAddHaarMeasure] in
/-- **The derivative of the lower-order forcing in `L²`.** On an open set `V`, let `b` and `c` be
Lipschitz and bounded by `β₀` and `γ`, let `Df`, `g` and `w` be square integrable, and let
`G j ∈ L²(V)` have norm at most `S ‖e‖`. Then the function

`Df - ∑ⱼ (⟪b, eⱼ⟫ Gⱼ + ∂ₑ⟪b, eⱼ⟫ ⟪g, eⱼ⟫) - (c ⟪g, e⟫ + (∂ₑc) w)`

lies in `L²(V)`, with norm at most `‖Df‖ + ‖e‖ (n β₀ S + (n β' + γ) ‖g‖ + γ' ‖w‖)` in
dimension `n`. -/
private theorem exists_lp_sub_sum_sub_le {V : Opens E} {e : E} {b g : E → E}
    {c Df w : E → ℝ} {β₀ γ S : ℝ} {β' γ' : ℝ≥0} (hβ₀ : 0 ≤ β₀) (hγ : 0 ≤ γ)
    (hb : ∀ x ∈ V, ‖b x‖ ≤ β₀) (hb' : LipschitzOnWith β' b V)
    (hc : ∀ x ∈ V, |c x| ≤ γ) (hc' : LipschitzOnWith γ' c V)
    (hDf : MemLp Df 2 (mu.restrict V)) (hg : MemLp g 2 (mu.restrict V))
    (hw : MemLp w 2 (mu.restrict V)) {G : ι → Lp ℝ 2 (mu.restrict V)}
    (hG : ∀ j, ‖G j‖ ≤ S * ‖e‖) :
    ∃ P : Lp ℝ 2 (mu.restrict V), ⇑P =ᵐ[mu.restrict V] (fun x =>
        Df x - ∑ j, (⟪b x, eb j⟫_ℝ * G j x +
          lineDeriv ℝ (fun y => ⟪b y, eb j⟫_ℝ) x e * ⟪g x, eb j⟫_ℝ) -
          (c x * ⟪g x, e⟫_ℝ + lineDeriv ℝ c x e * w x)) ∧
      ‖P‖ ≤ (eLpNorm Df 2 (mu.restrict V)).toReal + ‖e‖ * (Fintype.card ι * β₀ * S +
        (Fintype.card ι * β' + γ) * (eLpNorm g 2 (mu.restrict V)).toReal +
          γ' * (eLpNorm w 2 (mu.restrict V)).toReal) := by
  have hV := V.isOpen
  have hVm := hV.measurableSet
  have hgy := memLp_inner_const_and_toReal_eLpNorm_le hg
  have hebn : ∀ i, ‖eb i‖ = 1 := fun i => (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
  -- The four kinds of products, each a bounded factor times a square integrable one.
  choose P₁ hP₁ hP₁n using fun j => exists_lp_eq_mul_le hVm hβ₀
    ((lipschitzOnWith_inner_basisFun hb' j).continuousOn.aestronglyMeasurable hVm)
    (fun x hx => (abs_real_inner_le_norm _ _).trans (by rw [hebn, mul_one]; exact hb x hx))
    (Lp.memLp (G j))
  choose P₂ hP₂ hP₂n using fun j => exists_lp_eq_mul_le hVm (by positivity)
    (aestronglyMeasurable_lineDeriv_of_lipschitzOnWith hV (lipschitzOnWith_inner_basisFun hb' j) e)
    (fun x hx => (Real.norm_eq_abs _).symm.le.trans
      (norm_lineDeriv_le_of_lipschitzOn ℝ (hV.mem_nhds hx) (lipschitzOnWith_inner_basisFun hb' j)))
    (hgy (eb j)).1
  obtain ⟨P₃, hP₃, hP₃n⟩ := exists_lp_eq_mul_le hVm hγ
    (hc'.continuousOn.aestronglyMeasurable hVm) hc (hgy e).1
  obtain ⟨P₄, hP₄, hP₄n⟩ := exists_lp_eq_mul_le hVm (by positivity)
    (aestronglyMeasurable_lineDeriv_of_lipschitzOnWith hV hc' e)
    (fun x hx => (Real.norm_eq_abs _).symm.le.trans
      (norm_lineDeriv_le_of_lipschitzOn ℝ (hV.mem_nhds hx) hc')) hw
  refine ⟨hDf.toLp Df - ∑ j, (P₁ j + P₂ j) - (P₃ + P₄), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (hDf.toLp Df - ∑ j, (P₁ j + P₂ j)) (P₃ + P₄),
      Lp.coeFn_sub (hDf.toLp Df) (∑ j, (P₁ j + P₂ j)), hDf.coeFn_toLp,
      coeFn_sum_ae_eq fun j => (Lp.coeFn_add (P₁ j) (P₂ j)).trans ((hP₁ j).add (hP₂ j)),
      (Lp.coeFn_add P₃ P₄).trans (hP₃.add hP₄)] with x hx₁ hx₂ hx₃ hx₄ hx₅
    simp only [hx₁, hx₂, hx₃, hx₄, hx₅, Pi.add_apply, Pi.sub_apply]
  · have h₁ : ∀ j, ‖P₁ j + P₂ j‖ ≤ β₀ * (S * ‖e‖) + β' * ‖e‖ *
        (eLpNorm g 2 (mu.restrict V)).toReal := fun j => by
      refine (norm_add_le _ _).trans (add_le_add ((hP₁n j).trans ?_) ((hP₂n j).trans ?_))
      · rw [← Lp.norm_def]; exact mul_le_mul_of_nonneg_left (hG j) hβ₀
      · refine (mul_le_mul_of_nonneg_left (hgy (eb j)).2 (by positivity)).trans_eq ?_
        rw [hebn, one_mul]
    have h₂ : ‖∑ j, (P₁ j + P₂ j)‖ ≤ Fintype.card ι * (β₀ * (S * ‖e‖) + β' * ‖e‖ *
        (eLpNorm g 2 (mu.restrict V)).toReal) := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h₁ j)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h₃ := (norm_add_le P₃ P₄).trans (add_le_add (hP₃n.trans
      (mul_le_mul_of_nonneg_left (hgy e).2 hγ)) hP₄n)
    rw [← Lp.norm_toLp Df hDf]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) h₃)).trans ?_
    linear_combination h₂

omit [mu.IsAddHaarMeasure] in
/-- **The divergence term in `L²`.** On an open set `V`, let `β` be a matrix of
`K' ‖e‖`-Lipschitz functions bounded by `K ‖e‖`, let `g` be square integrable, and let
`G j i ∈ L²(V)` have norm at most `S`. Then the function `∑ᵢⱼ (βᵢⱼ Gⱼᵢ + ∂ᵢβᵢⱼ ⟪g, eⱼ⟫)` lies in
`L²(V)`, with norm at most `‖e‖ n² (K S + K' ‖g‖)` in dimension `n`. -/
private theorem exists_lp_sum_sum_le {V : Opens E} {e : E} {g : E → E} {β : ι → ι → E → ℝ}
    {K S : ℝ} {K' : ℝ≥0} (hK : 0 ≤ K) (hβ : ∀ i j, ∀ x ∈ V, |β i j x| ≤ K * ‖e‖)
    (hβ' : ∀ i j, LipschitzOnWith (K' * ‖e‖₊) (β i j) V) (hg : MemLp g 2 (mu.restrict V))
    {G : ι → ι → Lp ℝ 2 (mu.restrict V)} (hG : ∀ j i, ‖G j i‖ ≤ S) :
    ∃ Q : Lp ℝ 2 (mu.restrict V), ⇑Q =ᵐ[mu.restrict V] (fun x =>
        ∑ i, ∑ j, (β i j x * G j i x + lineDeriv ℝ (β i j) x (eb i) * ⟪g x, eb j⟫_ℝ)) ∧
      ‖Q‖ ≤ ‖e‖ * (Fintype.card ι ^ 2 * K * S +
        Fintype.card ι ^ 2 * K' * (eLpNorm g 2 (mu.restrict V)).toReal) := by
  have hV := V.isOpen
  have hVm := hV.measurableSet
  have hgy := memLp_inner_const_and_toReal_eLpNorm_le hg
  have hebn : ∀ i, ‖eb i‖ = 1 := fun i => (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
  choose P₅ hP₅ hP₅n using fun i j => exists_lp_eq_mul_le hVm (by positivity)
    ((hβ' i j).continuousOn.aestronglyMeasurable hVm) (hβ i j) (Lp.memLp (G j i))
  choose P₆ hP₆ hP₆n using fun i j => exists_lp_eq_mul_le hVm (by positivity)
    (aestronglyMeasurable_lineDeriv_of_lipschitzOnWith hV (hβ' i j) (eb i))
    (fun x hx => (Real.norm_eq_abs _).symm.le.trans
      (norm_lineDeriv_le_of_lipschitzOn ℝ (hV.mem_nhds hx) (hβ' i j))) (hgy (eb j)).1
  refine ⟨∑ i, ∑ j, (P₅ i j + P₆ i j), coeFn_sum_ae_eq fun i => coeFn_sum_ae_eq fun j =>
    (Lp.coeFn_add (P₅ i j) (P₆ i j)).trans ((hP₅ i j).add (hP₆ i j)), ?_⟩
  have h : ∀ i j, ‖P₅ i j + P₆ i j‖ ≤ ‖e‖ * (K * S + K' * (eLpNorm g 2 (mu.restrict V)).toReal) :=
    fun i j => by
      have h₅ : ‖P₅ i j‖ ≤ K * ‖e‖ * S := (hP₅n i j).trans (by
        rw [← Lp.norm_def]; exact mul_le_mul_of_nonneg_left (hG j i) (by positivity))
      have h₆ : ‖P₆ i j‖ ≤ K' * ‖e‖ * (eLpNorm g 2 (mu.restrict V)).toReal := by
        refine ((hP₆n i j).trans (mul_le_mul_of_nonneg_left (hgy (eb j)).2
          (by positivity))).trans_eq ?_
        simp only [hebn, NNReal.coe_mul, coe_nnNorm, mul_one, one_mul]
      refine (norm_add_le _ _).trans ((add_le_add h₅ h₆).trans_eq ?_)
      ring
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => h i j))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The forcing of the differentiated equation.** On an open set `V`, in the setting of
`TauCeti.PDE.exists_lp_forcing_lineDeriv_le`, let moreover `f` have the weak derivative `Df` along
`e`, `w` the weak derivative `⟪g, e⟫` along `e`, and each `⟪g, eⱼ⟫` the weak derivative `G j y`
along every `y`. Then the right-hand side of the differentiated equation,

`φ ↦ -∫_V (f - ⟪b, g⟫ - c w) ∂ₑφ - ∫_V ∇φᵀ β g`,

is integration against some `h ∈ L²(V)` with
`‖h‖ ≤ ‖Df‖ + ‖e‖ ((n β₀ + n² K) S + (n β' + γ + n² K') ‖g‖ + γ' ‖w‖)` in dimension `n`. -/
private theorem exists_lp_forcing_lineDeriv {V : Opens E} {e : E} {b g : E → E}
    {c f Df w : E → ℝ} {β : ι → ι → E → ℝ} {β₀ γ K S : ℝ} {β' γ' K' : ℝ≥0} (hβ₀ : 0 ≤ β₀)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hb : ∀ x ∈ V, ‖b x‖ ≤ β₀) (hb' : LipschitzOnWith β' b V)
    (hc : ∀ x ∈ V, |c x| ≤ γ) (hc' : LipschitzOnWith γ' c V)
    (hβ : ∀ i j, ∀ x ∈ V, |β i j x| ≤ K * ‖e‖)
    (hβ' : ∀ i j, LipschitzOnWith (K' * ‖e‖₊) (β i j) V)
    (hf : HasWeakLineDerivOn mu V f Df e) (hDf : MemLp Df 2 (mu.restrict V))
    (hg : MemLp g 2 (mu.restrict V)) (hw : MemLp w 2 (mu.restrict V))
    (hwd : HasWeakLineDerivOn mu V w (fun x => ⟪g x, e⟫_ℝ) e)
    {G : ι → E → Lp ℝ 2 (mu.restrict V)} (hG : ∀ j y, ‖G j y‖ ≤ S * ‖y‖)
    (hGd : ∀ j y, HasWeakLineDerivOn mu V (fun x => ⟪g x, eb j⟫_ℝ) (G j y) y) :
    ∃ h : Lp ℝ 2 (mu.restrict V), (∀ φ : 𝓓(V, ℝ),
        -(∫ x in V, (f x - ⟪b x, g x⟫_ℝ - c x * w x) * lineDeriv ℝ (φ : E → ℝ) x e ∂mu) -
          ∫ x in V, matrixBilinearForm (Matrix.of fun i j => β i j x) (∇ (φ : E → ℝ) x) (g x) ∂mu =
        ∫ x in V, h x * φ x ∂mu) ∧
      ‖h‖ ≤ (eLpNorm Df 2 (mu.restrict V)).toReal + ‖e‖ * ((Fintype.card ι * β₀ +
        Fintype.card ι ^ 2 * K) * S + (Fintype.card ι * β' + γ + Fintype.card ι ^ 2 * K') *
          (eLpNorm g 2 (mu.restrict V)).toReal + γ' * (eLpNorm w 2 (mu.restrict V)).toReal) := by
  have hebn : ∀ i, ‖eb i‖ = 1 := fun i => (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
  obtain ⟨P, hP, hPn⟩ := exists_lp_sub_sum_sub_le (e := e) (G := fun j => G j e) hβ₀ hγ hb hb'
    hc hc' hDf hg hw fun j => hG j e
  obtain ⟨Q, hQ, hQn⟩ := exists_lp_sum_sum_le (G := fun j i => G j (eb i)) hK hβ hβ' hg
    fun j i => (hG j (eb i)).trans_eq (by rw [hebn, mul_one])
  have hh := (Lp.coeFn_add P Q).trans (hP.add hQ)
  refine ⟨P + Q, fun φ => ?_, (norm_add_le P Q).trans ((add_le_add hPn hQn).trans_eq (by ring))⟩
  have hβl : ∀ i j, LocallyLipschitzOn (V : Set E) (β i j) := fun i j _ _ =>
    ⟨_, _, self_mem_nhdsWithin, hβ' i j⟩
  have hGd' : ∀ i j, HasWeakLineDerivOn mu V (fun x => ⟪g x, eb j⟫_ℝ) (G j (eb i)) (eb i) :=
    fun i j => hGd j (eb i)
  -- The derivative of the lower-order forcing, and the divergence of the coefficient term.
  have hF := hasWeakLineDerivOn_sub_inner_sub_mul hb' hc' hf hwd fun j => hGd j e
  have hrow := hasWeakLineDerivOn_sum_mul_inner hβl hGd'
  rw [setIntegral_matrixBilinearForm_gradient_eq_neg hβl hGd' φ]
  have h₁ : ∫ x in V, (f x - ⟪b x, g x⟫_ℝ - c x * w x) * lineDeriv ℝ (φ : E → ℝ) x e ∂mu =
      -∫ x in V, (φ : E → ℝ) x • (Df x - ∑ j, (⟪b x, eb j⟫_ℝ * G j e x +
          lineDeriv ℝ (fun y => ⟪b y, eb j⟫_ℝ) x e * ⟪g x, eb j⟫_ℝ) -
          (c x * ⟪g x, e⟫_ℝ + lineDeriv ℝ c x e * w x)) ∂mu := by
    have hc : ∀ x, (f x - ⟪b x, g x⟫_ℝ - c x * w x) * lineDeriv ℝ (φ : E → ℝ) x e =
        lineDeriv ℝ (φ : E → ℝ) x e • (f x - ⟪b x, g x⟫_ℝ - c x * w x) := fun x => by
      rw [smul_eq_mul, mul_comm]
    simp only [hc]
    rw [setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      hF.integral_lineDeriv_smul_eq_neg_integral_smul, setIntegral_smul_eq_integral_smul]
  have hi₁ := (φ.integrable_smul hF.locallyIntegrableOn_deriv).integrableOn (s := V)
  have hi₂ : IntegrableOn (fun x => (∑ i, ∑ j, (β i j x * G j (eb i) x +
      lineDeriv ℝ (β i j) x (eb i) * ⟪g x, eb j⟫_ℝ)) * φ x) V mu := by
    simp only [Finset.sum_mul]
    refine integrable_finsetSum _ fun i _ => ?_
    have h := (φ.integrable_smul (hrow i).locallyIntegrableOn_deriv).integrableOn (s := V)
    simp only [smul_eq_mul, mul_comm (φ _), Finset.sum_mul] at h
    exact h
  rw [h₁, neg_neg, sub_neg_eq_add, ← integral_add hi₁ hi₂]
  refine integral_congr_ae ?_
  filter_upwards [hh] with x hx
  rw [hx, Pi.add_apply, smul_eq_mul]
  ring

/-- **The differentiated equation against test functions.** Let `B ⊆ Ω` be open, let `a` be
uniformly elliptic on `B` with entries of class `C¹` there, let `b` and `c` be essentially bounded,
and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = f` in `Ω`. Let `V` have
compact closure in `B`. Then in every direction `e` the weak derivative `d = ∂ₑu` lies in `H¹(V)`
and satisfies, for every test function `φ` on `V`,

`∫_V ∇φᵀ a ∇d = -∫_V (f - ⟪b, ∇u⟫ - c u) ∂ₑφ - ∫_V ∇φᵀ (∂ₑa) ∇u`. -/
private theorem exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub [DecidableEq ι]
    {Omega B V : Opens E} {a : E → Matrix ι ι ℝ} {b : E → E} {c : E → ℝ} {lam Lam : ℝ}
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2} (hBΩ : B ≤ Omega)
    (hV : IsCompact (closure (V : Set E))) (hVB : closure (V : Set E) ⊆ B)
    (ha : UniformlyEllipticOn (B : Set E) a lam Lam)
    (ha₁ : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) B)
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) (e : E) :
    ∃ d : W1p mu V 2, HasWeakLineDerivOn mu V (W1p.value u) (W1p.value d) e ∧
      ∀ φ : 𝓓(V, ℝ), energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ mu V 2 φ) =
        -(∫ x in V, (f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) *
          lineDeriv ℝ (φ : E → ℝ) x e ∂mu) -
        ∫ x in V, matrixBilinearForm (Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x e)
          (∇ (φ : E → ℝ) x) (W1p.gradient u x) ∂mu := by
  have hrV : mu.restrict (V : Set E) ≤ mu.restrict B :=
    Measure.restrict_mono (subset_closure.trans hVB) le_rfl
  have hrB : mu.restrict (B : Set E) ≤ mu.restrict Omega :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hBΩ) le_rfl
  -- On `B`, `u` solves the principal equation with forcing `f - ⟪b, ∇u⟫ - c u`.
  set u₁ := W1p.restrictL hBΩ u
  obtain ⟨f', hf', -, hu₁⟩ := exists_forcing_restrictL_and_norm_le_of_eqOn hBΩ
    (fun _ _ => rfl : EqOn a a B) hu
  have ham : AEStronglyMeasurable a (mu.restrict B) :=
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (ha₁ i j).continuousOn).aestronglyMeasurable B.isOpen.measurableSet
  have hbB : MemLp b ⊤ (mu.restrict B) := hb.mono_measure hrB
  have hcB : MemLp c ⊤ (mu.restrict B) := hc.mono_measure hrB
  have hprin := energyFormH1_principal_eq_setIntegral_sub
    (ha.memLp_energyIntegrand_zero_zero (mu := mu) ham) hbB hcB hu₁
  have hF₁ : MemLp (fun x => f' x - ⟪b x, W1p.gradient u₁ x⟫_ℝ - c x * W1p.value u₁ x) 2
      (mu.restrict B) :=
    ((Lp.memLp f').sub (memLp_lowerOrder hbB hcB u₁)).ae_eq
      (.of_forall fun _ => sub_add_eq_sub_sub _ _ _)
  -- The derivative `d = ∂ₑu` and the differentiated equation, with `u₁` replaced by `u`.
  obtain ⟨d, hd, hdeq⟩ := ha.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub_of_contDiffOn
    ha₁ hF₁ hprin hV hVB e
  have hvu : W1p.value u₁ =ᵐ[mu.restrict V] W1p.value u :=
    ae_mono hrV (W1p.value_restrictL_ae hBΩ u)
  have hgu : W1p.gradient u₁ =ᵐ[mu.restrict V] W1p.gradient u :=
    ae_mono hrV (W1p.gradient_restrictL_ae hBΩ u)
  refine ⟨d, hd.congr_ae hvu, fun φ => ?_⟩
  rw [hdeq φ]
  congr 1
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mono hrV hf', hvu, hgu] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  · refine integral_congr_ae ?_
    filter_upwards [hgu] with x h₁
    rw [h₁]

/-- **The differentiated equation as a weak solution.** Let `B ⊆ Ω` be open, let `a` be uniformly
elliptic on `B` with entries of class `C¹` there, `x ↦ a(x)` `K`-Lipschitz and each `∂ᵥa`
`K' ‖v‖`-Lipschitz on `B`, let `b` and `c` be Lipschitz and bounded by `β` and `γ` on `B`, let `f`
agree on `B` with some `f₁ ∈ H¹(B)`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = f` in `Ω`. Let `V` have compact closure in `B`, and let each
`⟪∇u, eⱼ⟫` have a weak derivative `G j y ∈ L²(V)` along every `y`, of norm at most `S ‖y‖`. Then in
every direction `e` the weak derivative `∂ₑu` lies in `H¹(V)` and solves
`-∂ᵢ(aⁱʲ ∂ⱼ(∂ₑu)) = h` in `V` for some `h ∈ L²(V)` with

`‖h‖ ≤ ‖e‖ ‖∇f₁‖ + ‖e‖ ((n β + n² K) S + (n β' + γ + n² K') ‖∇u‖ + γ' ‖u‖)`,

the norms of `u` and `∇u` being those of `L²(V)`. -/
private theorem exists_hasWeakLineDerivOn_and_energyFormH1_eq_and_norm_le [DecidableEq ι]
    {Omega B V : Opens E} {a : E → Matrix ι ι ℝ} {b : E → E} {c : E → ℝ}
    {lam Lam β γ S : ℝ} {K K' β' γ' : ℝ≥0} {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p mu Omega 2} (f₁ : W1p mu B 2) (hBΩ : B ≤ Omega)
    (hV : IsCompact (closure (V : Set E))) (hVB : closure (V : Set E) ⊆ B)
    (ha : UniformlyEllipticOn (B : Set E) a lam Lam)
    (ha₁ : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) B)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) B)
    (hK' : ∀ v, LipschitzOnWith (K' * ‖v‖₊)
      (fun x => matrixBilinearForm (Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x v)) B)
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ) (hβ : ∀ x ∈ B, ‖b x‖ ≤ β) (hγ : ∀ x ∈ B, |c x| ≤ γ)
    (hb' : LipschitzOnWith β' b B) (hc' : LipschitzOnWith γ' c B)
    (hf₁ : W1p.value f₁ =ᵐ[mu.restrict B] f)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {G : ι → E → Lp ℝ 2 (mu.restrict V)} (hG : ∀ j y, ‖G j y‖ ≤ S * ‖y‖)
    (hGd : ∀ j y, HasWeakLineDerivOn mu V (fun x => ⟪W1p.gradient u x, eb j⟫_ℝ) (G j y) y)
    (e : E) :
    ∃ (d : W1p mu V 2) (h : Lp ℝ 2 (mu.restrict V)),
      HasWeakLineDerivOn mu V (W1p.value u) (W1p.value d) e ∧
      (∀ v : W1p0 mu V 2, energyFormH1 a 0 0 d (v : W1p mu V 2) =
        ∫ x in V, h x * W1p.value (v : W1p mu V 2) x ∂mu) ∧
      ‖h‖ ≤ ‖e‖ * ‖W1p.gradient f₁‖ + ‖e‖ * ((Fintype.card ι * β +
        Fintype.card ι ^ 2 * K) * S + (Fintype.card ι * β' + γ + Fintype.card ι ^ 2 * K') *
          (eLpNorm (W1p.gradient u) 2 (mu.restrict V)).toReal +
          γ' * (eLpNorm (W1p.value u) 2 (mu.restrict V)).toReal) := by
  have hVB' : V ≤ B := SetLike.coe_subset_coe.mp (subset_closure.trans hVB)
  have hVBs : (V : Set E) ⊆ B := subset_closure.trans hVB
  have hrV : mu.restrict (V : Set E) ≤ mu.restrict B := Measure.restrict_mono hVBs le_rfl
  have hrΩ : mu.restrict (V : Set E) ≤ mu.restrict Omega :=
    Measure.restrict_mono (hVBs.trans (SetLike.coe_subset_coe.mpr hBΩ)) le_rfl
  obtain ⟨d, hd, hdeq⟩ := exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub hBΩ hV hVB ha ha₁
    hb hc hu e
  -- The weak derivatives of the data, and the bounds on the entries of `∂ₑa`.
  have hf₁d : HasWeakLineDerivOn mu V f (fun x => ⟪W1p.gradient f₁ x, e⟫_ℝ) e := by
    have h := ((W1p.hasWeakFDerivOn f₁).hasWeakLineDerivOn e).mono hVB'
    simp only [innerSL_apply_apply] at h
    exact h.congr_ae (ae_mono hrV hf₁)
  have hDf := memLp_inner_const_and_toReal_eLpNorm_le
    ((Lp.memLp (W1p.gradient f₁)).mono_measure hrV) e
  have hwd : HasWeakLineDerivOn mu V (W1p.value u) (fun x => ⟪W1p.gradient u x, e⟫_ℝ) e := by
    have h := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn e).mono (hVB'.trans hBΩ)
    simpa only [innerSL_apply_apply] using h
  have hent : ∀ i j, ∀ x ∈ V, |fderiv ℝ (fun y => a y i j) x e| ≤ K * ‖e‖ := fun i j x hx => by
    have h := norm_fderiv_le_of_lipschitzOn ℝ (B.isOpen.mem_nhds (hVBs hx))
      (lipschitzOnWith_apply_apply_of_matrixBilinearForm hK i j)
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (fun y => a y i j) x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg e))
  have hent' : ∀ i j, LipschitzOnWith (K' * ‖e‖₊) (fun x => fderiv ℝ (fun y => a y i j) x e) V :=
    fun i j => by
      simpa only [Matrix.of_apply] using
        (lipschitzOnWith_apply_apply_of_matrixBilinearForm (hK' e) i j).mono hVBs
  -- The forcing of the differentiated equation.
  obtain ⟨h, hid, hn⟩ := exists_lp_forcing_lineDeriv (V := V) (e := e)
    (β := fun i j x => fderiv ℝ (fun y => a y i j) x e) (β₀ := β) (γ := γ) (K := K)
    hβ0 hγ0 K.coe_nonneg (fun x hx => hβ x (hVBs hx)) (hb'.mono hVBs)
    (fun x hx => hγ x (hVBs hx)) (hc'.mono hVBs) hent hent' hf₁d hDf.1
    ((Lp.memLp (W1p.gradient u)).mono_measure hrΩ) ((Lp.memLp (W1p.value u)).mono_measure hrΩ)
    hwd hG hGd
  refine ⟨d, h, hd, ?_, ?_⟩
  · -- The differentiated equation holds against test functions, hence against `H¹₀(V)`.
    have ham : AEStronglyMeasurable a (mu.restrict V) :=
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        ((ha₁ i j).mono hVBs).continuousOn).aestronglyMeasurable V.isOpen.measurableSet
    have hcoeffV : MemLp (fun x => energyIntegrand (a x) ((0 : E → E) x) ((0 : E → ℝ) x)) ⊤
        (mu.restrict V) := (ha.mono_set hVBs).memLp_energyIntegrand_zero_zero (mu := mu) ham
    refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeffV h d).2 fun φ => ?_
    rw [hdeq φ, hid φ]
  · refine hn.trans (add_le_add (hDf.2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg e))) le_rfl)
    rw [Lp.norm_def]
    exact Lp.toReal_eLpNorm_restrict_mono _ hVBs le_rfl

/-! ### The interior `H³` estimate on balls -/

/-- The arithmetic of the interior `H³` estimate: the bound on the third derivatives by the
forcing of the differentiated equation, with the second derivatives bounded by `S` and the gradient
by `Γ`, and the dimensionless coefficient parameters at most `M`, is a bound by
`‖∇f₁‖ / λ + ‖f‖ / (λ r) + ‖u‖ / r³` alone. -/
private theorem le_mul_add_div_add_div_of_le {n M C₀ C₁ C₂ lam r A F U U₆ Γ S β γ K β' γ' K' N : ℝ}
    (hn : 0 ≤ n) (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hlam : 0 < lam)
    (hr : 0 < r) (hA : 0 ≤ A) (hF : 0 ≤ F) (hU : 0 ≤ U) (hU₆ : 0 ≤ U₆) (hU₆U : U₆ ≤ U)
    (hΓ0 : 0 ≤ Γ) (hS : S = C₁ * (F / lam + U / (2 * r) ^ 2))
    (hΓ : Γ ≤ C₂ * (2 * r * F / lam + U / (2 * r)))
    (hMβ : r * β ≤ M * lam) (hMK : r * K ≤ M * lam) (hMγ : r ^ 2 * γ ≤ M * lam)
    (hMK' : r ^ 2 * K' ≤ M * lam) (hMβ' : r ^ 2 * β' ≤ M * lam) (hMγ' : r ^ 3 * γ' ≤ M * lam)
    (hN : N ≤ n ^ 3 * (C₀ * ((A + ((n * β + n ^ 2 * K) * S + (n * β' + γ + n ^ 2 * K') * Γ +
      γ' * U₆)) / lam + Γ / r ^ 2))) :
    N ≤ n ^ 3 * C₀ * (1 + (n + n ^ 2) * M * C₁ + 2 * ((n + 1 + n ^ 2) * M + 1) * C₂ + M) *
      (A / lam + F / (lam * r) + U / r ^ 3) := by
  set Y := F / (lam * r)
  set Z := U / r ^ 3
  have hY : 0 ≤ Y := by positivity
  have hZ : 0 ≤ Z := by positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  -- Each coefficient is at most `M λ` divided by the matching power of `r`.
  have h₁ : (n * β + n ^ 2 * K) * S / lam ≤ (n + n ^ 2) * M * C₁ * (Y + Z / 4) := by
    have hc : n * β + n ^ 2 * K ≤ (n + n ^ 2) * (M * lam / r) := by
      have h₁ := (le_div_iff₀ hr).2 (by linarith : β * r ≤ M * lam)
      have h₂ := (le_div_iff₀ hr).2 (by linarith : K * r ≤ M * lam)
      nlinarith [mul_le_mul_of_nonneg_left h₁ hn, mul_le_mul_of_nonneg_left h₂ (sq_nonneg n)]
    calc (n * β + n ^ 2 * K) * S / lam ≤ (n + n ^ 2) * (M * lam / r) * S / lam := by gcongr
      _ = (n + n ^ 2) * M * C₁ * (Y + Z / 4) := by rw [hS]; simp only [Y, Z]; field_simp; ring
  have hΓ' : Γ / r ^ 2 ≤ C₂ * (2 * Y + Z / 2) := by
    calc Γ / r ^ 2 ≤ C₂ * (2 * r * F / lam + U / (2 * r)) / r ^ 2 := by gcongr
      _ = C₂ * (2 * Y + Z / 2) := by simp only [Y, Z]; field_simp
  have h₂ : (n * β' + γ + n ^ 2 * K') * Γ / lam ≤ (n + 1 + n ^ 2) * M * C₂ * (2 * Y + Z / 2) := by
    have hc : n * β' + γ + n ^ 2 * K' ≤ (n + 1 + n ^ 2) * (M * lam / r ^ 2) := by
      have h₁ := (le_div_iff₀ (by positivity : 0 < r ^ 2)).2 (by linarith : β' * r ^ 2 ≤ M * lam)
      have h₂ := (le_div_iff₀ (by positivity : 0 < r ^ 2)).2 (by linarith : γ * r ^ 2 ≤ M * lam)
      have h₃ := (le_div_iff₀ (by positivity : 0 < r ^ 2)).2 (by linarith : K' * r ^ 2 ≤ M * lam)
      nlinarith [mul_le_mul_of_nonneg_left h₁ hn, mul_le_mul_of_nonneg_left h₃ (sq_nonneg n)]
    calc (n * β' + γ + n ^ 2 * K') * Γ / lam ≤ (n + 1 + n ^ 2) * (M * lam / r ^ 2) * Γ / lam := by
          gcongr
      _ = (n + 1 + n ^ 2) * M * (Γ / r ^ 2) := by field_simp
      _ ≤ (n + 1 + n ^ 2) * M * (C₂ * (2 * Y + Z / 2)) := by gcongr
      _ = _ := by ring
  have h₃ : γ' * U₆ / lam ≤ M * Z := by
    have hc := (le_div_iff₀ (by positivity : 0 < r ^ 3)).2 (by linarith : γ' * r ^ 3 ≤ M * lam)
    calc γ' * U₆ / lam ≤ M * lam / r ^ 3 * U / lam := by gcongr
      _ = M * Z := by simp only [Z]; field_simp
  -- Collect the terms.
  set C' := 1 + (n + n ^ 2) * M * C₁ + 2 * ((n + 1 + n ^ 2) * M + 1) * C₂ + M
  have hinner : (A + ((n * β + n ^ 2 * K) * S + (n * β' + γ + n ^ 2 * K') * Γ + γ' * U₆)) / lam +
      Γ / r ^ 2 ≤ C' * (A / lam + Y + Z) := by
    have e : (A + ((n * β + n ^ 2 * K) * S + (n * β' + γ + n ^ 2 * K') * Γ + γ' * U₆)) / lam =
        A / lam + (n * β + n ^ 2 * K) * S / lam + (n * β' + γ + n ^ 2 * K') * Γ / lam +
          γ' * U₆ / lam := by ring
    have hX : 0 ≤ A / lam := by positivity
    have hm₁ : 0 ≤ (n + n ^ 2) * M * C₁ := by positivity
    have hm₂ : 0 ≤ (n + 1 + n ^ 2) * M * C₂ := by positivity
    rw [e]
    nlinarith
  calc N ≤ n ^ 3 * (C₀ * ((A + ((n * β + n ^ 2 * K) * S + (n * β' + γ + n ^ 2 * K') * Γ +
        γ' * U₆)) / lam + Γ / r ^ 2)) := hN
    _ ≤ n ^ 3 * (C₀ * (C' * (A / lam + Y + Z))) := by gcongr
    _ = _ := by ring

/-- If `d ∈ H¹(V)` is the weak derivative along a unit vector `y` of `u ∈ H¹(Ω)` on `V ⊆ Ω`, then
`‖d‖_{L²(V)} ≤ ‖∇u‖_{L²(V)}`. -/
private theorem toReal_eLpNorm_value_le_of_hasWeakLineDerivOn {Omega V : Opens E}
    {u : W1p mu Omega 2} {d : W1p mu V 2} (hVΩ : (V : Set E) ⊆ Omega) {y : E} (hy : ‖y‖ = 1)
    (hd : HasWeakLineDerivOn mu V (W1p.value u) (W1p.value d) y) :
    (eLpNorm (W1p.value d) 2 (mu.restrict V)).toReal ≤
      (eLpNorm (W1p.gradient u) 2 (mu.restrict V)).toReal := by
  have hwd : HasWeakLineDerivOn mu V (W1p.value u) (fun x => ⟪W1p.gradient u x, y⟫_ℝ) y := by
    simpa only [innerSL_apply_apply] using ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn y).mono
      (SetLike.coe_subset_coe.mp hVΩ)
  rw [eLpNorm_congr_ae (hd.ae_eq hwd)]
  simpa only [hy, one_mul] using (memLp_inner_const_and_toReal_eLpNorm_le
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hVΩ le_rfl)) y).2

/-- **Assembling `H³` from second derivatives of first derivatives.** Let `W ⊆ V ⊆ Ω` be open,
let `u ∈ H¹(Ω)` have, along each `eₗ`, a weak derivative `d l ∈ H¹(V)` on `V`, and let each
coordinate `⟪∇(d l), eⱼ⟫` have on `W` a weak derivative of `L²` norm at most `A` along each `eᵢ`.
Then `u` agrees on `W` with some `U ∈ W^{3,2}(W)` with `‖D³U‖ ≤ n³ A` in dimension `n`. -/
private theorem exists_wkp_three_value_ae_eq_and_norm_le {Omega V W : Opens E} (hWV : W ≤ V)
    (hVΩ : V ≤ Omega) (u : W1p mu Omega 2) (d : ι → W1p mu V 2)
    (hd : ∀ l, HasWeakLineDerivOn mu V (W1p.value u) (W1p.value (d l)) (eb l)) {A : ℝ}
    (hG : ∀ l i j, ∃ G : Lp ℝ 2 (mu.restrict W), ‖G‖ ≤ A ∧
      HasWeakLineDerivOn mu W (fun x => ⟪W1p.gradient (W1p.restrictL hWV (d l)) x, eb j⟫_ℝ) G
        (eb i)) :
    ∃ U : Wkp mu W 2 3, Wkp.value 3 U =ᵐ[mu.restrict W] W1p.value u ∧
      ‖Wkp.iteratedGradient 2 U‖ ≤ (Fintype.card ι : ℝ) ^ 3 * A := by
  choose G hGn hGd using hG
  -- Each `∂ₗu = d l` is, on `W`, the first-order part of some `Z l ∈ W^{2,2}(W)`.
  choose Z hZ using fun l => W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn
    (W1p.restrictL hWV (d l)) (EuclideanSpace.basisFun ι ℝ) fun i j => ⟨G l i j, hGd l i j⟩
  have hZn : ∀ l, ‖Wkp.iteratedGradient 1 (Z l)‖ ≤ (Fintype.card ι : ℝ) * (Fintype.card ι * A) :=
    fun l => by
      refine (Wkp.norm_iteratedGradient_one_le_sum (Z l) _ (by rw [hZ l]; exact hGd l)).trans
        ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hGn l i j).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hderiv : ∀ l, HasWeakLineDerivOn mu W (W1p.value (W1p.restrictL (hWV.trans hVΩ) u))
      (Wkp.value 2 (Z l)) (eb l) := fun l => by
    rw [Wkp.value_succ, Wkp.value_one, hZ l]
    exact (((hd l).mono hWV).congr_ae (W1p.value_restrictL_ae _ u).symm).congr_ae_deriv
      (W1p.value_restrictL_ae hWV (d l)).symm
  obtain ⟨U, hUv, hUl⟩ := Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn
    (EuclideanSpace.basisFun ι ℝ) _ 2 Z hderiv
  have hl : ∀ l, ‖Wkp.iteratedGradient 1 (Wkp.lineDerivL (eb l) (1 + 1) U)‖ ≤
      (Fintype.card ι : ℝ) * (Fintype.card ι * A) := fun l => by
    rw [hUl l]; exact hZn l
  refine ⟨U, by rw [hUv]; exact W1p.value_restrictL_ae _ u,
    (Wkp.norm_iteratedGradient_succ_le_sum_norm_iteratedGradient_lineDerivL
      (EuclideanSpace.basisFun ι ℝ) 1 U).trans
      ((Finset.sum_le_sum fun l _ => hl l).trans_eq ?_)⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The interior `H²` data on `B(x₀, 6 r)`.** Fix `M`. There are constants `C₁` and `C₂`,
depending only on the dimension and on `M`, with the following property. Under the hypotheses of
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_ball`
on `B(x₀, 8 r)`, each coordinate `⟪∇u, eⱼ⟫` has on `B(x₀, 6 r)` a weak derivative along every `y`
of `L²` norm at most `C₁ (‖f‖ / λ + ‖u‖ / (2 r)²) ‖y‖`, and
`‖∇u‖_{L²(B(x₀, 6 r))} ≤ C₂ (2 r ‖f‖ / λ + ‖u‖ / (2 r))`, the norms on the right being those of
`L²(B(x₀, 8 r))`. -/
private theorem exists_hasWeakLineDerivOn_inner_gradient_and_toReal_eLpNorm_gradient_le
    [DecidableEq ι] (M : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (mu : Measure E) [mu.IsAddHaarMeasure] ⦃Omega : Opens E⦄
      ⦃a : E → Matrix ι ι ℝ⦄ ⦃b : E → E⦄ ⦃c : E → ℝ⦄ ⦃x₀ : E⦄ ⦃r lam Lam β γ : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄,
      0 < r → Metric.ball x₀ (8 * r) ⊆ Omega →
      UniformlyEllipticOn (Metric.ball x₀ (8 * r)) a lam Lam →
      (∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) (Metric.ball x₀ (8 * r))) →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Metric.ball x₀ (8 * r)) →
      MemLp b ⊤ (mu.restrict Omega) → MemLp c ⊤ (mu.restrict Omega) →
      (∀ x ∈ Metric.ball x₀ (8 * r), ‖b x‖ ≤ β) → (∀ x ∈ Metric.ball x₀ (8 * r), |c x| ≤ γ) →
      Lam ≤ M * lam → r * β ≤ M * lam → r * K ≤ M * lam → r ^ 2 * γ ≤ M * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      (∃ G : ι → E → Lp ℝ 2 (mu.restrict (Metric.ball x₀ (6 * r))),
        (∀ j y, ‖G j y‖ ≤ C₁ * ((eLpNorm f 2 (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / lam +
          (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (8 * r)))).toReal /
            (2 * r) ^ 2) * ‖y‖) ∧
        ∀ j y, HasWeakLineDerivOn mu ⟨Metric.ball x₀ (6 * r), Metric.isOpen_ball⟩
          (fun x => ⟪W1p.gradient u x, eb j⟫_ℝ) (G j y) y) ∧
      (eLpNorm (W1p.gradient u) 2 (mu.restrict (Metric.ball x₀ (6 * r)))).toReal ≤
        C₂ * (2 * r * (eLpNorm f 2 (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / lam +
          (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / (2 * r)) := by
  obtain ⟨C₁, hC₁, hsecond⟩ :=
    UniformlyEllipticOn.exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_of_thickening
      (ι := ι) (4 * M)
  obtain ⟨C₂, hC₂, hgrad⟩ := exists_toReal_eLpNorm_gradient_le_of_thickening (ι := ι) (4 * M)
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro mu _ Omega a b c x₀ r lam Lam β γ K f u hr hΩ ha ha₁ hK hb hc hβ hγ hMΛ hMβ hMK hMγ hu
  have hM : 0 ≤ M * lam := ha.upper_nonneg.trans hMΛ
  set V : Opens E := ⟨Metric.ball x₀ (6 * r), Metric.isOpen_ball⟩
  -- The `2 r`-thickening of `V` is `B(x₀, 8 r)`, and the dimensionless parameters are at most
  -- `4 M` there.
  have hT : Metric.thickening (2 * r) (V : Set E) = Metric.ball x₀ (8 * r) := by
    simp only [V, Opens.coe_mk]
    rw [thickening_ball (by positivity) (by positivity)]
    ring_nf
  have hβae : ∀ᵐ x ∂mu.restrict (Metric.thickening (2 * r) (V : Set E)), ‖b x‖ ≤ β := by
    rw [hT]; exact ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hβ
  have hγae : ∀ᵐ x ∂mu.restrict (Metric.thickening (2 * r) (V : Set E)), |c x| ≤ γ := by
    rw [hT]; exact ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hγ
  have hΛ' : Lam ≤ 4 * M * lam := by nlinarith
  have hβ' : 2 * r * β ≤ 4 * M * lam := by nlinarith
  have hK₂ : 2 * r * K ≤ 4 * M * lam := by nlinarith
  have hγ' : (2 * r) ^ 2 * γ ≤ 4 * M * lam := by nlinarith
  have ham : AEStronglyMeasurable a (mu.restrict (Metric.thickening (2 * r) (V : Set E))) := by
    rw [hT]
    exact (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (ha₁ i j).continuousOn).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hsec := hsecond mu (V := V) (δ := 2 * r) (by positivity) (hT ▸ hΩ) (hT ▸ ha) (hT ▸ hK) hb
    hc hβae hγae hΛ' hβ' hK₂ hγ' hu
  have hebn : ∀ i, ‖eb i‖ = 1 := fun i => (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
  choose G hGn hGd using fun j y => hsec (eb j) y
  refine ⟨⟨G, fun j y => (hGn j y).trans_eq ?_, hGd⟩, ?_⟩
  · simp only [hT, hebn, mul_one]
    ring
  · have h := hgrad mu (V := V) (δ := 2 * r) (by positivity) (hT ▸ hΩ) (hT ▸ ha) ham
      ((hb.aestronglyMeasurable).mono_measure (Measure.restrict_mono (hT ▸ hΩ) le_rfl))
      ((hc.aestronglyMeasurable).mono_measure (Measure.restrict_mono (hT ▸ hΩ) le_rfl))
      hβae hγae hΛ' hβ' hγ' hu
    rw [hT] at h
    exact h

/-- **The second derivatives of a solution of the principal equation on `B(x₀, r)`.** Fix `M`.
There is a constant `C₀`, depending only on the dimension and on `M`, with the following property.
Let `B(x₀, 4 r) ⊆ V`, let `a` be uniformly elliptic on `B(x₀, 4 r)` with constants `λ ≤ Λ` and
`x ↦ a(x)` `K`-Lipschitz there, with `Λ ≤ M λ` and `r K ≤ M λ`, and let `d ∈ H¹(V)` solve
`-∂ᵢ(aⁱʲ ∂ⱼd) = h` in `V`, with `‖h‖ ≤ H` and `‖d‖ ≤ Γ` in `L²(B(x₀, 4 r))`. Then each coordinate
`⟪∇d, eⱼ⟫` has on `B(x₀, r)` a weak derivative along each `eᵢ` of `L²` norm at most
`C₀ (H / λ + Γ / r²)`. -/
private theorem exists_hasWeakLineDerivOn_inner_gradient_restrictL_le [DecidableEq ι] (M : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (mu : Measure E) [mu.IsAddHaarMeasure] ⦃V : Opens E⦄
      ⦃a : E → Matrix ι ι ℝ⦄ ⦃x₀ : E⦄ ⦃r lam Lam H Γ : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃h : Lp ℝ 2 (mu.restrict V)⦄ ⦃d : W1p mu V 2⦄
      (hrV : (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens E) ≤ V),
      0 < r → Metric.ball x₀ (4 * r) ⊆ V →
      UniformlyEllipticOn (Metric.ball x₀ (4 * r)) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Metric.ball x₀ (4 * r)) →
      Lam ≤ M * lam → r * K ≤ M * lam →
      (∀ v : W1p0 mu V 2, energyFormH1 a 0 0 d (v : W1p mu V 2) =
        ∫ x in V, h x * W1p.value (v : W1p mu V 2) x ∂mu) →
      (eLpNorm h 2 (mu.restrict (Metric.ball x₀ (4 * r)))).toReal ≤ H →
      (eLpNorm (W1p.value d) 2 (mu.restrict (Metric.ball x₀ (4 * r)))).toReal ≤ Γ →
      ∀ i j, ∃ G : Lp ℝ 2 (mu.restrict (Metric.ball x₀ r)), ‖G‖ ≤ C₀ * (H / lam + Γ / r ^ 2) ∧
        HasWeakLineDerivOn mu ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
          (fun x => ⟪W1p.gradient (W1p.restrictL hrV d) x, eb j⟫_ℝ) G (eb i) := by
  obtain ⟨C₀, hC₀, hball⟩ :=
    UniformlyEllipticOn.exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_ball (ι := ι) M
  refine ⟨C₀, hC₀, ?_⟩
  intro mu _ V a x₀ r lam Lam H Γ K h d hrV hr h4V ha hK hMΛ hMK hd hH hΓ i j
  have hM : 0 ≤ M * lam := ha.upper_nonneg.trans hMΛ
  have hebn : ∀ i, ‖eb i‖ = 1 := fun i => (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
  obtain ⟨G, hGn, hGd⟩ := hball mu (Omega := V) (b := 0) (c := 0) (β := 0) (γ := 0) (f := h)
    (u := d) hr h4V ha hK MemLp.zero MemLp.zero (ae_of_all _ fun x => by simp)
    (ae_of_all _ fun x => by simp) hMΛ (by simpa using hM) hMK (by simpa using hM) hd (eb j) (eb i)
  refine ⟨G, hGn.trans ?_, hGd.congr_ae ((W1p.gradient_restrictL_ae hrV d).mono fun x hx => by
    simp only [hx])⟩
  rw [hebn, hebn, mul_one, mul_one]
  have hlam := ha.pos
  gcongr

/-- **The interior `H³` estimate on balls** (Evans, §6.3.1, Theorem 2, and Gilbarg–Trudinger,
Theorem 8.10, at `k = 1`). Fix `M`. There is a constant `C`, depending only on the dimension `n` and
on `M`, with the following property. On `B = B(x₀, 8 r) ⊆ Ω` let `a` be uniformly elliptic with
constants `λ ≤ Λ`, with entries of class `C¹`, `x ↦ a(x)` `K`-Lipschitz and every directional
derivative `∂ᵥa` `K' ‖v‖`-Lipschitz, all in the operator norm of the bilinear forms; let the drift
`b` and the mass `c` be `β'`- and `γ'`-Lipschitz on `B`, with `‖b‖ ≤ β` and `|c| ≤ γ` there; and
suppose that the dimensionless coefficient parameters are bounded:

`Λ ≤ M λ`, `r β ≤ M λ`, `r K ≤ M λ`, `r² γ ≤ M λ`, `r² K' ≤ M λ`, `r² β' ≤ M λ`, `r³ γ' ≤ M λ`.

Let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)`

and no boundary condition, and let `f` agree on `B` with some `f₁ ∈ H¹(B)`. Then `u ∈ H³(B(x₀, r))`,
with

`‖D³u‖_{L²(B(x₀, r))} ≤ C (‖∇f₁‖ / λ + ‖f‖ / (λ r) + ‖u‖ / r³)`,

the norms on the right being those of `L²(B)`. The estimate is invariant under the dilations
`x ↦ x₀ + r x` and under `(a, b, c, f) ↦ (a, b, c, f) / λ`. No sign of `c`, smallness of `b` or
regularity of `∂Ω` is assumed. -/
theorem UniformlyEllipticOn.exists_value_ae_eq_and_norm_iteratedGradient_two_le_ball
    [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure E) [mu.IsAddHaarMeasure] ⦃Omega : Opens E⦄
      ⦃a : E → Matrix ι ι ℝ⦄ ⦃b : E → E⦄ ⦃c : E → ℝ⦄ ⦃x₀ : E⦄ ⦃r lam Lam β γ : ℝ⦄
      ⦃K K' β' γ' : ℝ≥0⦄ ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄
      (f₁ : W1p mu ⟨Metric.ball x₀ (8 * r), Metric.isOpen_ball⟩ 2),
      0 < r → Metric.ball x₀ (8 * r) ⊆ Omega →
      UniformlyEllipticOn (Metric.ball x₀ (8 * r)) a lam Lam →
      (∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) (Metric.ball x₀ (8 * r))) →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Metric.ball x₀ (8 * r)) →
      (∀ v, LipschitzOnWith (K' * ‖v‖₊)
        (fun x => matrixBilinearForm (Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x v))
        (Metric.ball x₀ (8 * r))) →
      MemLp b ⊤ (mu.restrict Omega) → MemLp c ⊤ (mu.restrict Omega) →
      (∀ x ∈ Metric.ball x₀ (8 * r), ‖b x‖ ≤ β) → (∀ x ∈ Metric.ball x₀ (8 * r), |c x| ≤ γ) →
      LipschitzOnWith β' b (Metric.ball x₀ (8 * r)) →
      LipschitzOnWith γ' c (Metric.ball x₀ (8 * r)) →
      W1p.value f₁ =ᵐ[mu.restrict (Metric.ball x₀ (8 * r))] f →
      Lam ≤ M * lam → r * β ≤ M * lam → r * K ≤ M * lam → r ^ 2 * γ ≤ M * lam →
      r ^ 2 * K' ≤ M * lam → r ^ 2 * β' ≤ M * lam → r ^ 3 * γ' ≤ M * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∃ U : Wkp mu ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2 3,
        Wkp.value 3 U =ᵐ[mu.restrict (Metric.ball x₀ r)] W1p.value u ∧
        ‖Wkp.iteratedGradient 2 U‖ ≤ C * (‖W1p.gradient f₁‖ / lam +
          (eLpNorm f 2 (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / (lam * r) +
          (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / r ^ 3) := by
  set M₀ := max M 0
  obtain ⟨C₁, C₂, hC₁, hC₂, hsetup⟩ :=
    exists_hasWeakLineDerivOn_inner_gradient_and_toReal_eLpNorm_gradient_le (ι := ι) M₀
  obtain ⟨C₀, hC₀, hball⟩ := exists_hasWeakLineDerivOn_inner_gradient_restrictL_le (ι := ι) M₀
  set n : ℝ := (Fintype.card ι : ℝ)
  refine ⟨n ^ 3 * C₀ * (1 + (n + n ^ 2) * M₀ * C₁ + 2 * ((n + 1 + n ^ 2) * M₀ + 1) * C₂ + M₀),
    by positivity, ?_⟩
  intro mu _ Omega a b c x₀ r lam Lam β γ K K' β' γ' f u f₁ hr hΩ ha ha₁ hK hK' hb hc hβ hγ hb'
    hc' hf₁ hMΛ hMβ hMK hMγ hMK' hMβ' hMγ' hu
  have hMl : M * lam ≤ M₀ * lam := mul_le_mul_of_nonneg_right (le_max_left _ _) ha.pos.le
  set V : Opens E := ⟨Metric.ball x₀ (6 * r), Metric.isOpen_ball⟩
  have hVB : closure (V : Set E) ⊆ Metric.ball x₀ (8 * r) := by
    simp only [V, Opens.coe_mk, closure_ball _ (by positivity : 6 * r ≠ 0)]
    exact Metric.closedBall_subset_ball (by linarith)
  have hVΩ : (V : Set E) ⊆ Omega := (subset_closure.trans hVB).trans hΩ
  have h4V : Metric.ball x₀ (4 * r) ⊆ (V : Set E) := Metric.ball_subset_ball (by linarith)
  have hB₁V : (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens E) ≤ V :=
    SetLike.coe_subset_coe.mp (Metric.ball_subset_ball (by linarith))
  -- The second derivatives and the gradient of `u` on `V = B(x₀, 6 r)`.
  obtain ⟨⟨G, hG, hGd⟩, hΓ⟩ := hsetup mu hr hΩ ha ha₁ hK hb hc hβ hγ (hMΛ.trans hMl)
    (hMβ.trans hMl) (hMK.trans hMl) (hMγ.trans hMl) hu
  -- For each direction `eₗ`, the derivative `dₗ = ∂ₗu` solves an equation on `V` with forcing `hₗ`.
  choose d h hd heq hn using fun l => exists_hasWeakLineDerivOn_and_energyFormH1_eq_and_norm_le
    f₁ (V := V) (SetLike.coe_subset_coe.mp hΩ) (by
      simpa only [V, Opens.coe_mk, closure_ball _ (by positivity : 6 * r ≠ 0)] using
        isCompact_closedBall x₀ (6 * r)) hVB ha ha₁ hK hK' hb hc
    ((norm_nonneg _).trans (hβ x₀ (Metric.mem_ball_self (by positivity))))
    ((abs_nonneg _).trans (hγ x₀ (Metric.mem_ball_self (by positivity)))) hβ hγ hb' hc' hf₁ hu
    hG hGd (eb l)
  set Γ := (eLpNorm (W1p.gradient u) 2 (mu.restrict V)).toReal
  replace hΓ : Γ ≤ C₂ * (2 * r * (eLpNorm f 2 (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / lam +
      (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / (2 * r)) := hΓ
  set H := ‖W1p.gradient f₁‖ + ((n * β + n ^ 2 * K) * (C₁ * ((eLpNorm f 2
    (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / lam + (eLpNorm (W1p.value u) 2
      (mu.restrict (Metric.ball x₀ (8 * r)))).toReal / (2 * r) ^ 2)) +
    (n * β' + γ + n ^ 2 * K') * Γ + γ' * (eLpNorm (W1p.value u) 2 (mu.restrict V)).toReal)
  -- The interior `H²` estimate for `dₗ` on `B(x₀, r)`, from `B(x₀, 4 r) ⊆ V`, then assemble.
  have hsecd := fun l => hball mu (H := H) (Γ := Γ) hB₁V hr h4V
    (ha.mono_set (h4V.trans (subset_closure.trans hVB)))
    (hK.mono (h4V.trans (subset_closure.trans hVB)))
    (hMΛ.trans hMl) (hMK.trans hMl) (heq l)
    ((Lp.toReal_eLpNorm_restrict_mono (h l) h4V le_rfl).trans
      (by rw [← Lp.norm_def]; simpa only [OrthonormalBasis.norm_eq_one, one_mul, H, n] using hn l))
    ((Lp.toReal_eLpNorm_restrict_mono _ h4V le_rfl).trans
      (toReal_eLpNorm_value_le_of_hasWeakLineDerivOn hVΩ (OrthonormalBasis.norm_eq_one _ l) (hd l)))
  obtain ⟨U, hUv, hUn⟩ := exists_wkp_three_value_ae_eq_and_norm_le hB₁V
    (SetLike.coe_subset_coe.mp hVΩ) u d hd (A := C₀ * (H / lam + Γ / r ^ 2)) hsecd
  refine ⟨U, hUv, ?_⟩
  exact le_mul_add_div_add_div_of_le (by positivity) (le_max_right _ _) hC₀ hC₁ hC₂ ha.pos hr
    (by positivity) ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (Lp.toReal_eLpNorm_restrict_mono (W1p.value u) (subset_closure.trans hVB) hΩ)
    ENNReal.toReal_nonneg rfl hΓ (hMβ.trans hMl) (hMK.trans hMl) (hMγ.trans hMl)
    (hMK'.trans hMl) (hMβ'.trans hMl) (hMγ'.trans hMl) (hUn.trans_eq (by simp only [n, H]; ring))

end PDE

end TauCeti
