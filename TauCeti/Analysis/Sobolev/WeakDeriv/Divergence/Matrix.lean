/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The divergence of a `C¹` matrix field

Let `E` be a finite-dimensional real inner product space and `G : E → E →L[ℝ] F` a `C¹` field of
linear maps, a matrix field when `F = E`. Its divergence in the second index is the field

`(div G)(x) = ∑ᵢ ∂ᵢG(x) eᵢ`, that is `(div G)ⱼ = ∂ₖGⱼₖ`,

for an orthonormal basis `eᵢ` of `E`; it does not depend on the basis. This is the convention of
the incompressible Navier–Stokes equations, where `(u · ∇) v = div (v ⊗ u)` for a divergence-free
field `u`. This file proves the two forms of the identity `div G = ∑ᵢ ∂ᵢG eᵢ` against weakly
differentiable fields that the weak theory of matrix fields uses.

* `ContDiffOn.hasWeakDivergenceOn_adjoint_apply`: for every vector `a`, the field `x ↦ G(x)† a`, the
  row of `G` in the direction `a`, has weak divergence `⟪a, div G⟫`. This is the form of the
  divergence of a matrix field in, for instance,
  `TauCeti.coeFn_lerayProjection_heatSemigroup_eq_oseenKernel_convolution`.
* `ContDiff.memLp_sum_fderiv_apply_of_hasCompactSupport`: the divergence `∑ᵢ ∂ᵢG eᵢ` of a `C¹`
  compactly supported field lies in every `Lᵖ`.
* `MeasureTheory.MemLp.exists_contDiff_sum_fderiv_eLpNorm_sub_le`: a field `F ∈ Lᵖ(μ; Lᵠ)` of
  matrix fields, for a finite measure `μ`, is the limit of fields that are simple in `μ` with `C¹`
  compactly supported values, whose divergences then form a simple, hence integrable, field.
* `TauCeti.HasWeakFDerivOn.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv`:
  integration by parts, `∫ ⟪G, Dψ⟫_HS = -∫ ⟪div G, ψ⟫` when `G` also has compact support and `ψ`
  has weak derivative `Dψ`, with matrices paired by the Hilbert–Schmidt inner product. So `div G`
  represents the functional `ψ ↦ -∫ ⟪G, Dψ⟫_HS`, which is how a matrix field enters the weak
  formulation of the Stokes system.
  Against a test field `φ` it reads `∫ ⟪Dψ, Dφ⟫_HS = -∫ ⟪ψ, Δφ⟫`
  (`HasWeakFDerivOn.integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacianCLM`).
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace

/-- **The divergence of a `C¹` compactly supported field lies in every `Lᵖ`.** For a `C¹` field
`G : E → E →L[ℝ] F` with compact support and vectors `vᵢ`, the field `x ↦ ∑ᵢ DG(x) vᵢ vᵢ` lies in
`Lᵖ(μ)` for every `p` and every measure `μ` that is finite on compact sets. -/
theorem _root_.ContDiff.memLp_sum_fderiv_apply_of_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → E →L[ℝ] F} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) {ι : Type*} [Fintype ι] (v : ι → E) {p : ℝ≥0∞} {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] :
    MemLp (fun x ↦ ∑ i, fderiv ℝ G x (v i) (v i)) p μ :=
  (continuous_finsetSum _ fun i _ ↦ ((hG.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((hGc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] E →L[ℝ] F ↦ ∑ i, A (v i) (v i)) (by simp))

/-- **Approximation by simple fields of `C¹` compactly supported fields.** Let `μ` be a finite
measure, `1 ≤ p < ∞` and `1 ≤ q < ∞`. A field `F ∈ Lᵖ(μ; Lᵠ(ρ; E →L[ℝ] F))` is the `Lᵖ(μ)` limit of
fields `F'` that are simple with values `C¹` and compactly supported in space. The divergences
`g = ∑ᵢ ∂ᵢF' vᵢ vᵢ` then form a simple, in particular `μ`-integrable, field with values in
`Lᵠ(ρ; F)`. For an interval measure this is a field `L²(a, b; L²)` approximated by fields whose
divergence is integrable in time. -/
theorem _root_.MeasureTheory.MemLp.exists_contDiff_sum_fderiv_eLpNorm_sub_le {α E F : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : Measure E} [IsFiniteMeasureOnCompacts ρ]
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] {H : α → Lp (E →L[ℝ] F) q ρ} (hH : MemLp H p μ) (hp : p ≠ ∞)
    (hp₁ : 1 ≤ p) (hq : q ≠ ∞) {ι : Type*} [Fintype ι] (v : ι → E) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (H' : α → Lp (E →L[ℝ] F) q ρ) (g : α → Lp F q ρ),
      MemLp H' p μ ∧ Integrable g μ ∧ eLpNorm (H - H') p μ ≤ δ ∧
      ∀ s, ∃ G : E → E →L[ℝ] F, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ H' s =ᵐ[ρ] G ∧
        g s =ᵐ[ρ] fun x ↦ ∑ i, fderiv ℝ G x (v i) (v i) := by
  obtain ⟨sf, hsf, -⟩ := hH.exists_simpleFunc_eLpNorm_sub_lt hp (ENNReal.half_pos hδ).ne'
  obtain ⟨η, hη, hηδ⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (measure_ne_top μ Set.univ) : μ Set.univ ^ p.toReal⁻¹ ≠ ⊤) (ENNReal.half_pos hδ).ne'
  -- Approximate every value of `sf` uniformly by a smooth compactly supported field.
  have happrox (c : Lp (E →L[ℝ] F) q ρ) : ∃ G : E → E →L[ℝ] F,
      ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ eLpNorm (⇑c - G) q ρ ≤ ENNReal.ofReal η := by
    obtain ⟨G, hGc, hG, hGη⟩ := (Lp.memLp c).exist_eLpNorm_sub_le hq Fact.out
      (NNReal.coe_pos.2 hη)
    exact ⟨G, hG.of_le (by simp), hGc, hGη⟩
  choose G hG hGc hGη using happrox
  have hGm (c) : MemLp (G c) q ρ := (hG c).continuous.memLp_of_hasCompactSupport (hGc c)
  have hdm (c) : MemLp (fun x ↦ ∑ i, fderiv ℝ (G c) x (v i) (v i)) q ρ :=
    (hG c).memLp_sum_fderiv_apply_of_hasCompactSupport (hGc c) v
  set H'ₛ := sf.map fun c ↦ (hGm c).toLp (G c)
  set gₛ := sf.map fun c ↦ (hdm c).toLp _
  refine ⟨H'ₛ, gₛ, H'ₛ.memLp_of_isFiniteMeasure p μ, gₛ.integrable_of_isFiniteMeasure, ?_,
    fun s ↦ ⟨G (sf s), hG _, hGc _, by simpa [H'ₛ] using (hGm _).coeFn_toLp,
      by simpa [gₛ] using (hdm _).coeFn_toLp⟩⟩
  -- The error is that of `sf` plus the uniform error `η` of the smooth values.
  have hbound : eLpNorm (⇑sf - ⇑H'ₛ) p μ ≤ δ / 2 := by
    refine (eLpNorm_le_of_ae_bound (C := η)
      (sf.aestronglyMeasurable.sub H'ₛ.aestronglyMeasurable) (.of_forall fun s ↦ ?_)).trans ?_
    · rw [Pi.sub_apply, ← dist_eq_norm, Lp.dist_def]
      refine ENNReal.toReal_le_of_le_ofReal η.coe_nonneg ?_
      rw [eLpNorm_congr_ae ((MemLp.coeFn_toLp (hGm (sf s))).mono fun x hx ↦ by
        simp only [Pi.sub_apply, H'ₛ, SimpleFunc.map_apply]
        exact congrArg (sf s x - ·) hx)]
      exact hGη _
    · rw [ENNReal.ofReal_coe_nnreal, mul_comm]
      exact hηδ.le
  calc eLpNorm (H - ⇑H'ₛ) p μ = eLpNorm ((H - ⇑sf) + (⇑sf - ⇑H'ₛ)) p μ := by
        rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (H - ⇑sf) p μ + eLpNorm (⇑sf - ⇑H'ₛ) p μ := eLpNorm_add_le hp₁
    _ ≤ δ / 2 + δ / 2 := add_le_add hsf.le hbound
    _ = δ := ENNReal.add_halves δ

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {ι : Type*} [Fintype ι]

/-- **The rows of a `C¹` matrix field have weak divergence `⟪a, div G⟫`.** For a field
`G : E → E →L[ℝ] E` that is `C¹` on an open set `Ω`, an orthonormal basis `eᵢ` and a vector `a`,
the field `x ↦ G(x)† a` has weak divergence `x ↦ ⟪a, ∑ᵢ ∂ᵢG(x) eᵢ⟫` on `Ω`, for an additive Haar
measure. -/
theorem _root_.ContDiffOn.hasWeakDivergenceOn_adjoint_apply [μ.IsAddHaarMeasure]
    {G : E → E →L[ℝ] E} {Ω : Opens E} (hG : ContDiffOn ℝ 1 G Ω) (b : OrthonormalBasis ι ℝ E)
    (a : E) :
    HasWeakDivergenceOn μ Ω (fun x ↦ adjoint (G x) a)
      fun x ↦ ⟪a, ∑ i, fderiv ℝ G x (b i) (b i)⟫_ℝ := by
  set L : (E →L[ℝ] E) →L[ℝ] E := (apply ℝ E a).comp (starL' ℝ).toContinuousLinearMap
  have hL : (fun x ↦ adjoint (G x) a) = fun x ↦ L (G x) :=
    funext fun x ↦ by simp [L, star_eq_adjoint]
  rw [hL]
  refine (L.contDiff.comp_contDiffOn hG).hasWeakDivergenceOn.congr_ae (.rfl)
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (.of_forall fun x hx ↦ ?_))
  have hd : HasFDerivAt (L ∘ G) (L.comp (fderiv ℝ G x)) x :=
    L.hasFDerivAt.comp x (((hG.differentiableOn one_ne_zero) x hx).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt
  dsimp only
  rw [hd.fderiv, LinearMap.trace_eq_sum_inner _ b, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [L, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe, starL'_apply,
    apply_apply, star_eq_adjoint, adjoint_inner_right, coe_coe]
  exact real_inner_comm _ _

open scoped SchwartzMap in
/-- Every Schwartz matrix field has a square-integrable weak row divergence. -/
theorem _root_.SchwartzMap.exists_hasWeakDivergenceOn_adjoint_apply (F : 𝓢(E, E →L[ℝ] E)) :
    ∃ f : Lp E 2 (volume : Measure E),
      ∀ a, HasWeakDivergenceOn volume ⊤ (fun x ↦ adjoint (F x) a) fun x ↦ ⟪a, f x⟫_ℝ := by
  let e := stdOrthonormalBasis ℝ E
  let D := SchwartzMap.fderivCLM ℝ E (E →L[ℝ] E) F
  let d : 𝓢(E, E) := ∑ i, SchwartzMap.evalCLM ℝ E E (e i)
    (SchwartzMap.evalCLM ℝ E (E →L[ℝ] E) (e i) D)
  refine ⟨d.toLp 2 volume, fun a ↦ ?_⟩
  refine ((F.smooth 1).contDiffOn.hasWeakDivergenceOn_adjoint_apply e a).congr_ae .rfl ?_
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  filter_upwards [d.coeFn_toLp (p := 2) (by norm_num) (volume : Measure E)] with x hx
  simp [hx, d, D, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Integration by parts against a `C¹` matrix field.** Let `G : E → E →L[ℝ] F` be `C¹` with
compact support in an open set `Ω`, and let `ψ : E → F` have weak derivative `Dψ` on `Ω`. Then,
for every orthonormal basis `eᵢ` of `E`,

`∫ ⟪G, Dψ⟫_HS = -∫ ⟪∑ᵢ ∂ᵢG eᵢ, ψ⟫`,

where `⟪·, ·⟫_HS` is the Hilbert–Schmidt inner product: the divergence of `G` in its second index
represents the functional `ψ ↦ -∫ ⟪G, Dψ⟫_HS`. -/
theorem HasWeakFDerivOn.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv
    {Ω : Opens E} {ψ : E → F} {D : E → E →L[ℝ] F} (hψ : HasWeakFDerivOn μ Ω ψ D)
    {G : E → E →L[ℝ] F} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (hGΩ : tsupport G ⊆ Ω) (b : OrthonormalBasis ι ℝ E) :
    ∫ x, (G x).hilbertSchmidtInner (D x) ∂μ =
      -∫ x, ⟪∑ i, fderiv ℝ G x (b i) (b i), ψ x⟫_ℝ ∂μ := by
  set H := hilbertSchmidtInnerSL (W := E) (V := F)
  have hH (A B : E →L[ℝ] F) : H A B = A.hilbertSchmidtInner B := by
    simp [H]
  have hΦ : ContDiff ℝ 1 fun x ↦ H (G x) := by
    -- `H.contDiff` does not unify with the instances on the operator space, so expand `H`.
    have hHG : (fun x ↦ H (G x)) = fun x ↦ ∑ j, (innerSL ℝ (G x (b j))).comp (apply ℝ F (b j)) :=
      funext fun x ↦ ext fun B ↦ by simp [hH, hilbertSchmidtInner_eq_sum _ _ b]
    rw [hHG]
    exact ContDiff.sum fun j _ ↦
      ((innerSL ℝ (E := F)).contDiff.comp (hG.clm_apply contDiff_const)).clm_comp contDiff_const
  have key := hψ.integral_clm_apply_eq_neg_sum_fderiv b.toBasis hΦ (hGc.comp_left H.map_zero)
    ((tsupport_comp_subset H.map_zero G).trans hGΩ)
  -- Each term of the sum is `∫ ⟪∂ᵢG eᵢ, ψ⟫`.
  have hterm (i : ι) (x : E) :
      fderiv ℝ (fun x ↦ H (G x)) x (b.toBasis i)
          ((LinearMap.toContinuousLinearMap (b.toBasis.coord i)).smulRight (ψ x)) =
        ⟪fderiv ℝ G x (b i) (b i), ψ x⟫_ℝ := by
    have hd : HasFDerivAt (fun x ↦ H (G x)) (H.comp (fderiv ℝ G x)) x :=
      H.hasFDerivAt.comp x ((hG.differentiable one_ne_zero) x).hasFDerivAt
    rw [hd.fderiv]
    classical
    simp [hH, hilbertSchmidtInner_eq_sum _ _ b, b.inner_eq_ite, apply_ite, eq_comm (a := i)]
  have hint (i : ι) : Integrable (fun x ↦ ⟪fderiv ℝ G x (b i) (b i), ψ x⟫_ℝ) μ := by
    have hc : Continuous fun x ↦ innerSL ℝ (fderiv ℝ G x (b i) (b i)) :=
      (innerSL ℝ).continuous.comp
        (((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)
    set g : (E →L[ℝ] E →L[ℝ] F) → F →L[ℝ] ℝ := fun A ↦ innerSL ℝ (A (b i) (b i))
    have hg : g 0 = 0 := by simp [g]
    exact hψ.locallyIntegrableOn.integrable_clm_apply_of_hasCompactSupport (A := g ∘ fderiv ℝ G)
      hc.continuousOn ((hGc.fderiv ℝ).comp_left hg)
      ((tsupport_comp_subset hg _).trans ((tsupport_fderiv_subset ℝ).trans hGΩ))
  simp only [hH, hterm] at key
  simp_rw [key, sum_inner]
  rw [integral_finsetSum _ fun i _ ↦ hint i]

open scoped Distributions LineDeriv in
/-- **Integration by parts against a test field.** Let `ψ : E → F` have weak derivative `Dψ` on an
open set `Ω`. Then, for every test field `φ` on `Ω`,

`∫ ⟪Dψ, Dφ⟫_HS = -∫ ⟪ψ, Δφ⟫`,

where `⟪·, ·⟫_HS` is the Hilbert–Schmidt inner product and `Δ` is the Laplacian
`LineDeriv.laplacianCLM` of test fields: the weak form of the vector Laplacian. -/
theorem HasWeakFDerivOn.integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacianCLM
    {Ω : Opens E} {ψ : E → F} {D : E → E →L[ℝ] F} (hψ : HasWeakFDerivOn μ Ω ψ D) (φ : 𝓓(Ω, F)) :
    ∫ x, (D x).hilbertSchmidtInner (fderiv ℝ (φ : E → F) x) ∂μ =
      -∫ x, ⟪ψ x, LineDeriv.laplacianCLM ℝ E 𝓓(Ω, F) φ x⟫_ℝ ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ : E → F)) := φ.contDiff.fderiv_right (m := 1) (by simp)
  simp_rw [hilbertSchmidtInner_comm (D _)]
  rw [hψ.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv hD
    (φ.hasCompactSupport.fderiv ℝ) ((tsupport_fderiv_subset ℝ).trans φ.tsupport_subset) b]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  -- The divergence of `Dφ` is the vector Laplacian `∑ᵢ ∂ᵢ∂ᵢφ`.
  dsimp only
  rw [real_inner_comm]
  congr 1
  simp only [LineDeriv.laplacianCLM_eq_sum b, _root_.sum_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.coe_lineDerivOp_eq_fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_clm_apply (hD.differentiable one_ne_zero x) (differentiableAt_const _),
    fderiv_fun_const]
  simp

end TauCeti
